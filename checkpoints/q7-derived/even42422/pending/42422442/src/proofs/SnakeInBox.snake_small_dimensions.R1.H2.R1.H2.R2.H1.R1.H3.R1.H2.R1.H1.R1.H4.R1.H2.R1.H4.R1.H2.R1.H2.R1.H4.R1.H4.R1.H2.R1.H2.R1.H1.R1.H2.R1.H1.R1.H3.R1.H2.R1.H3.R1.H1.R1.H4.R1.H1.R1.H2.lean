import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32352 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 810737553727979550) (lf 140753999036520) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 7527082316872943042590) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097464460) (lf 137997836746760) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657386792527921232) (lf 108861583835156) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 11476787339) (lf 1008905283517022260) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 7527136367765052981292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 15838961772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224653533) (lf 17181212708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013723795) (lf 1135019269370642508) (lf 12013723795) (lf 12013723795)) (node (lf 16980091061) (lf 8855392014166615818286) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 8707529810309797806088) (lf 16980353237) (lf 16980353237)) (node (lf 3522869) (lf 16510402630) (lf 3522869) (lf 3522869))) (node (node (lf 794641) (lf 7527082309176361648144) (lf 794641) (lf 794641)) (node (lf 57729259987013) (lf 1135030259721961526) (lf 57729259987013) (lf 57729259987013)) (node (lf 925801) (lf 101164465455116) (lf 925801) (lf 925801)) (node (lf 3309923) (lf 8560262135479863541828) (lf 3309923) (lf 3309923)))) (node (node (node (lf 872488965) (lf 1008895937332641822) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 864777995108745246) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 891797947900542990) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 1062930883168305172) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835717) (lf 131952334995510) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655861) (lf 1008900880974069804) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 972885282054144068) (lf 5973385289) (lf 5973385289)) (node (lf 141304157569216) (lf 1108016361223602212) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14295670933) (lf 1135023667417153620) (lf 14295670933) (lf 14295670933)) (node (lf 12819226783) (lf 8265006135112823734324) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 118756383326216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 130857453863016) (lf 3522881) (lf 3522881))) (node (node (lf 810742502000967812) (lf 864770298527350800) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874249) (lf 8265096213702441074752) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 7969885229540465754124) (lf 68726792478765) (lf 68726792478765)) (node (lf 3187075) (lf 1098987168514834502) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 918841537910636588) (lf 1543577607) (lf 1543577607)) (node (lf 7717953587) (lf 954849988058923038) (lf 7717953587) (lf 7717953587)) (node (lf 53331750363153) (lf 972862741730230294) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664330421) (lf 17181098006) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87420906365063) (lf 954870336271843392) (lf 87420906365063) (lf 87420906365063)) (node (lf 417835) (lf 9297969756748374245422) (lf 417835) (lf 417835)) (node (lf 680011) (lf 135253219041350) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 9002839861568947552294) (lf 3211529) (lf 3211529))) (node (node (lf 14563844233) (lf 7084261372214724771856) (lf 14563844233) (lf 14563844233)) (node (lf 1614019) (lf 1135006070466002996) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1107993269600026632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490125) (lf 8560181064089500958776) (lf 3490125) (lf 3490125))) (node (node (lf 3825524773) (lf 1080943082922950672) (lf 3825524773) (lf 3825524773)) (node (lf 1044953874296258696) (lf 9298113886230101524552) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590605) (lf 7969660050658608447502) (lf 139104127590605) (lf 139104127590605)) (node (lf 123158389325859) (lf 1153052359779008582) (lf 123158389325859) (lf 123158389325859)))) (node (node (node (lf 1122313) (lf 954858789453594670) (lf 1122313) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 8855220876281263800364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 1130522264866586662) (lf 64327403610181) (lf 64327403610181)) (node (lf 206715971502168) (lf 91270471270436) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 44531361882121) (lf 1008916274136809539) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056347) (lf 7527172397661583638574) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1130537662458789992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424553) (lf 129754720993336) (lf 3424553) (lf 3424553))) (node (node (lf 1279072875734794252) (lf 8264916043329066860560) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 7822338331541218279556) (lf 1008916274136809526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 8707908112678497615880) (lf 7449927751) (lf 7449927751)) (node (lf 3539287) (lf 1108016362565779512) (lf 3539287) (lf 3539287))) (node (node (lf 3154485291) (lf 8264916051025648255006) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1135023662652096590) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 1044913185855504398) (lf 7449731119) (lf 7449731119)) (node (lf 107212048023568) (lf 135255903027280) (lf 107212048023568) (lf 107212048023568))))) (node (node (node (node (lf 1335429) (lf 107212987351070) (lf 140753999085678) (lf 1335429)) (node (lf 130303739125901) (lf 8855247890182446678046) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806791) (lf 138005219180552) (lf 61028331806791) (lf 61028331806791)) (node (lf 141303419347177) (lf 130851816718356) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3020005387) (lf 1080962874132160564) (lf 3020005387) (lf 3020005387)) (node (lf 9002857884217955877012) (lf 8855301941074556616748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 16375832692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513899808129212) (lf 8707691955289546227748) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220629) (lf 123151745400899) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 864790088797044788) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7969732104954111623176) (lf 1843297) (lf 1843297)) (node (lf 3473719) (lf 15838576720) (lf 3473719) (lf 3473719))) (node (node (lf 319523) (lf 8855247882485865283600) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 8265042170506912530496) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388489) (lf 118756651761676) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408241) (lf 8707908145663846449220) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 1080953531370700830) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 9298023791147809767454) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434569) (lf 1071941932995690510) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679253) (lf 8560262109091584475156) (lf 7852679253) (lf 7852679253))) (node (node (lf 918828891648401546) (lf 900825489529700416) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 466999) (lf 8855392013067104190508) (lf 466999) (lf 466999)) (node (lf 729161) (lf 1130534361507938372) (lf 729161) (lf 729161)) (node (lf 1157563658807279808) (lf 107763280150566) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 3691241495) (lf 1080987068958376032) (lf 3691241495) (lf 3691241495)) (node (lf 141300197744825) (lf 900818886755680308) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 16509894664) (lf 1876163) (lf 1876163)) (node (lf 3260741) (lf 130857722298476) (lf 3260741) (lf 3260741))) (node (node (lf 8412526040113556504708) (lf 9298023783451228373008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 9298167925027583557696) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 1062926485121794060) (lf 62129722466349) (lf 62129722466349)) (node (lf 3416479) (lf 8707836089169320017990) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 1008913530458210348) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 8265096195010743402526) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 11007123492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1135041812513849524) (lf 7969885235038023893014) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96217938911367) (lf 1008913531800387648) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548459) (lf 95662746550318) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 127553751547984) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 1044926379995037734) (lf 3375389) (lf 3375389))) (node (node (lf 118757323341960) (lf 7822131135164449013776) (lf 118757323341960) (lf 118757323341960)) (node (lf 1613893) (lf 9298167918430513791028) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8560181037701221892104) (lf 6778560549) (lf 6778560549)) (node (lf 3539279) (lf 972878680488017976) (lf 3539279) (lf 3539279))) (node (node (lf 7046897703) (lf 9298113855443775946768) (lf 7046897703) (lf 7046897703)) (node (lf 5167996939) (lf 954875276826361932) (lf 5167996939) (lf 5167996939)) (node (lf 9298240007368016167084) (lf 9530114062) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 774708755769425936) (lf 1062968266563715152) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 9731907719) (lf 1080971124630487086) (lf 9731907719) (lf 9731907719)) (node (lf 101716973740197) (lf 810742496161595436) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 12349300792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206715166064696) (lf 8707610890496253411364) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 79724123619464) (lf 1135017070347386952) (lf 79724123619464) (lf 79724123619464)) (node (lf 532541) (lf 8855337970971087274030) (lf 532541) (lf 532541)) (node (lf 8389402717) (lf 138005220065396) (lf 8389402717) (lf 8389402717)) (node (lf 3440941) (lf 17181376568) (lf 3440941) (lf 3440941))) (node (node (lf 105014031999119) (lf 783705503623921680) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 954875276826345526) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1108016359344553992) (lf 15638257863) (lf 15638257863)) (node (lf 3473755) (lf 7969885260326791331908) (lf 3473755) (lf 3473755))) (node (node (lf 7181033515) (lf 783713200205316126) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947084) (lf 8855446078252865290324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080995317913796782) (lf 1108004265119121422) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1008885487811190800) (lf 8781695132953935151192) (lf 1008885487811190800) (lf 1008885487811190800))))) (node (node (node (node (lf 1335431) (lf 900806791725080606) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 918821190502891550) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556239) (lf 1130511268005314572) (lf 61028197556239) (lf 61028197556239)) (node (lf 140753663541484) (lf 828743700665794580) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3020005381) (lf 105557613084726) (lf 3020005381) (lf 3020005381)) (node (lf 93694038668630720082395158) (lf 8265042159511796252716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5570617367) (lf 2097307) (lf 5570617367) (lf 5570617367)) (node (lf 3129406) (lf 7969885242734605287460) (lf 3129406) (lf 3129406))) (node (node (lf 5704425477) (lf 138546787237955) (lf 5704425477) (lf 5704425477)) (node (lf 4228309039) (lf 954862082686631988) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474265) (lf 6789149491433807593480) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391803) (lf 2097232) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 918813493921497104) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 7822338327135587500096) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 134149814779916) (lf 128108541542600) (lf 128108541542600)) (node (lf 3252619) (lf 1153049061109858372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 1135014319085289502) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 8265042151815214858270) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434513) (lf 10403086356) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564533) (lf 140753998348308) (lf 7852564533) (lf 7852564533))) (node (node (lf 25840603766799) (lf 918839882200670272) (lf 25840603766799) (lf 25840603766799)) (node (lf 532537) (lf 810743594062610478) (lf 532537) (lf 532537)) (node (lf 6510288969) (lf 108862053679174) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 130853024677926) (lf 3260675) (lf 3260675))) (node (node (lf 86871553228934) (lf 1135030264486920288) (lf 86871553228934) (lf 86871553228934)) (node (lf 140750441922748) (lf 9298059832039456702516) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 8560117987306438590472) (lf 1892547) (lf 1892547)) (node (lf 3342663) (lf 16510730350) (lf 3342663) (lf 3342663))) (node (node (lf 3691307015) (lf 8855337954478412857360) (lf 3691307015) (lf 3691307015)) (node (lf 128107668906181) (lf 8265060189303468556360) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 9002983962463372509196) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539325) (lf 1153040265150922822) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13355786375) (lf 810743601377476654) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579221) (lf 9298167906335885885470) (lf 31339638579221) (lf 31339638579221)) (node (lf 7718215763) (lf 1044925283906158628) (lf 7718215763) (lf 7718215763)) (node (lf 16577872102) (lf 1044917583902015510) (lf 16577872102) (lf 16577872102))) (node (node (lf 783713206245908618) (lf 1135012670153392192) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564843) (lf 1135002771930923054) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1044953871208480856) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 9003056034351061729318) (lf 3490077) (lf 3490077))) (node (node (lf 118759605043336) (lf 6420241635954756255760) (lf 118759605043336) (lf 118759605043336)) (node (lf 97926681079912863791333380) (lf 105558351282230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 972852292208951304) (lf 15638241445) (lf 15638241445)) (node (lf 3375445) (lf 135252278902840) (lf 3375445) (lf 3375445))) (node (node (lf 7046733833) (lf 6420241643651337650206) (lf 7046733833) (lf 7046733833)) (node (lf 13758980235) (lf 8265096220299510841420) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 17181032462) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 878300893047848976) (lf 140751984590928) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 110510650499205) (lf 98966985687092) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702322573461) (lf 9297969755648862617644) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 13288824902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 108862657576996) (lf 2056427) (lf 2056427))) (node (node (lf 9731948680) (lf 954875276826345539) (lf 9731948680) (lf 9731948680)) (node (lf 8389107765) (lf 8265060175009817395246) (lf 8389107765) (lf 8389107765)) (node (lf 761941) (lf 17181925622) (lf 761941) (lf 761941)) (node (lf 3457327) (lf 127556503011396) (lf 3457327) (lf 3457327))) (node (node (lf 999903581552459918) (lf 783705505234534416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126457260597442) (lf 116553870327862) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 1107994373138202692) (lf 3375457) (lf 3375457))) (node (node (lf 11745452171) (lf 783713201815928862) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 738675560167014408) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 1108019658282139662) (lf 1974385) (lf 1974385)) (node (lf 1134996725959720976) (lf 1153052360986968152) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 1597579) (lf 86866653634590) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 1080950779504148510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551566) (lf 738675560569667598) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577896691) (lf 8560181044298291658772) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 123151745204259) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437260579666835849238) (lf 7822338316140471222316) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 188022394503190) (lf 891820488761327684) (lf 188022394503190) (lf 188022394503190)) (node (lf 141304224686273) (lf 1108004266595516452) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 14295408787) (lf 1008922877850550356) (lf 14295408787) (lf 14295408787)) (node (lf 516143) (lf 7379562419573154644020) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 101164197019656) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375425) (lf 134154915053656) (lf 3375425) (lf 3375425))) (node (node (lf 6778363941) (lf 1080943082922754064) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 954868679756595264) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 1107986672798597132) (lf 15906726091) (lf 15906726091)) (node (lf 3449251) (lf 972886377069412422) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 864785697394393132) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 7822338308443889827870) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 747682760361295894) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664576181) (lf 6789149499130388987926) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25840603750407) (lf 105558351306816) (lf 25840603750407) (lf 25840603750407)) (node (lf 499763) (lf 810743595673223214) (lf 499763) (lf 499763)) (node (lf 15101272265) (lf 1044943975603830854) (lf 15101272265) (lf 15101272265)) (node (lf 3482023) (lf 7305739406784581795878) (lf 3482023) (lf 3482023))) (node (node (lf 12416376969) (lf 6346391609265000529936) (lf 12416376969) (lf 12416376969)) (node (lf 565315) (lf 8855355988668131672116) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 882780299124572168) (lf 1925283) (lf 1925283)) (node (lf 3375437) (lf 8560172056890246201400) (lf 3375437) (lf 3375437))) (node (node (lf 95668720124038) (lf 8265060158517142978576) (lf 95668720124038) (lf 95668720124038)) (node (lf 1044953874296258756) (lf 1080973869248528456) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823917) (lf 1153051256375050252) (lf 132507057823917) (lf 132507057823917)) (node (lf 3441023) (lf 1108013064970371142) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11208417415) (lf 878307492130979886) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 7084333445201925619756) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089987672217763986) (lf 891803996086911014) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 7852597337) (lf 1108013061749145622) (lf 7852597337) (lf 7852597337))) (node (node (lf 1140973581) (lf 918844288233209928) (lf 1140973581) (lf 1140973581)) (node (lf 1466523) (lf 7822284274044454305838) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 138005219835992) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 108863999754296) (lf 3490079) (lf 3490079))) (node (node (lf 172045) (lf 7379472327789397770256) (lf 172045) (lf 172045)) (node (lf 125908377215173) (lf 1135012667535654966) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 140746615816200) (lf 16443547845) (lf 16443547845)) (node (lf 3359063) (lf 8781695115361749106744) (lf 3359063) (lf 3359063))) (node (node (lf 10920940896786177097736) (lf 7379472335485979164702) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535388921869) (lf 9298167931624653324364) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 7969885230639977381902) (lf 7584210991) (lf 7584210991)) (node (lf 864770297789153296) (lf 135255500324944) (lf 864770297789153296) (lf 864770297789153296)))) (node (node (node (lf 1138699) (lf 918833290969448500) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 94563234922540) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 14496784472) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436585662906428) (lf 129753378816036) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 3422740499) (lf 1008918479804039244) (lf 3422740499) (lf 3422740499)) (node (lf 12953559221) (lf 1008901980485697582) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1107962483273990152) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 118760544075846) (lf 3391797) (lf 3391797))) (node (node (lf 794655) (lf 9297942718657935556624) (lf 794655) (lf 794655)) (node (lf 126457193447558) (lf 1008922871206674486) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 675616915288408076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 1062957271447371844) (lf 3490145) (lf 3490145))) (node (node (lf 59926403915789) (lf 9297942726354516951070) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 882790748243132424) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722695761) (lf 9002686729286012026900) (lf 62129722695761) (lf 62129722695761)) (node (lf 774706001822973982) (lf 1108016365787005032) (lf 774706001822973982) (lf 774706001822973982)))))) (node (node (node (node (node (lf 1106053) (lf 810734798842003486) (lf 1153052362329145452) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 810734799580200990) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1044920334828765192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107241) (lf 9932767252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624270987) (lf 1008905279020490804) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 864785691690139692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 16846258284) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445872513900345131228) (lf 7305739405685070168100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161207443) (lf 116553870327875) (lf 14161207443) (lf 14161207443)) (node (lf 16980091053) (lf 9298113871936450363438) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 6125057697579801018376) (lf 16980353229) (lf 16980353229)) (node (lf 3359031) (lf 17181491270) (lf 3359031) (lf 3359031))) (node (node (lf 794689) (lf 810727102998806544) (lf 794689) (lf 794689)) (node (lf 40136939708425) (lf 7527172407557188288576) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 107761535320076) (lf 7584161865) (lf 7584161865)) (node (lf 3342691) (lf 8707836088069808390212) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630585349) (lf 1008893184392585246) (lf 4630585349) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 7822284265248361283614) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434573) (lf 1130512367651176462) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 1071938082557263892) (lf 16309182643) (lf 16309182643))) (node (node (lf 774698310208405636) (lf 131948912074806) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825655861) (lf 1080958476085739564) (lf 3825655861) (lf 3825655861)) (node (lf 729173) (lf 1130522266879852612) (lf 729173) (lf 729173)) (node (lf 141304157438144) (lf 1153055656032239652) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 954862087049461892) (lf 1080987063388209187) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565935485086) (lf 8855301945472603127860) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 7822284257551779889168) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745161) (lf 8855392024062220468288) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722662957) (lf 8707754992490189996044) (lf 62129722662957) (lf 62129722662957)) (node (lf 3219847) (lf 135253218426950) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 94568939372588) (lf 2617319431) (lf 2617319431)) (node (lf 3691405331) (lf 1008893184392675358) (lf 3691405331) (lf 3691405331)) (node (lf 62127843385361) (lf 1044920335768289302) (lf 62127843385361) (lf 62127843385361)) (node (lf 134705544077493) (lf 8560117995003019984918) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96216999387271) (lf 1008911876090232867) (lf 96216999387271) (lf 96216999387271)) (node (lf 1414164371881738282) (lf 864786790262161454) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 190221686292554) (lf 138005219688518) (lf 190221686292554) (lf 190221686292554)) (node (lf 3326217) (lf 1107986674543427622) (lf 3326217) (lf 3326217))) (node (node (lf 14564139157) (lf 7379409277394614468624) (lf 14564139157) (lf 14564139157)) (node (lf 1630403) (lf 8265096207105371308084) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1153029265873731592) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 9002902921859335503928) (lf 3359055) (lf 3359055))) (node (node (lf 2617548809) (lf 1134986279256702992) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874296242312) (lf 8855446071655795523656) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127590573) (lf 90169483231246) (lf 139104127590573) (lf 139104127590573)) (node (lf 734173610343907344) (lf 1108019662040236102) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 1140924423) (lf 1008901984982138926) (lf 1140924423) (lf 1140924423)) (node (lf 93091568025198314593337380) (lf 7084360466799689891884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1044926383417786406) (lf 48933972254741) (lf 48933972254741)) (node (lf 206715971502136) (lf 6789149506826970382372) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 5435957261) (lf 1008916280780783688) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150015983770) (lf 900815588220796974) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1130537662727225452) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 130854232637496) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 8855211853688846254096) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1080973869248479286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1108013060809621512) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 1108019661100711992) (lf 3359067) (lf 3359067))) (node (node (lf 3020251147) (lf 8855211861385427648542) (lf 3020251147) (lf 3020251147)) (node (lf 59928551661581) (lf 1080987063388209230) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 135249460330510) (lf 132507192090799) (lf 132507192090799)) (node (lf 954842291477438480) (lf 140753461166160) (lf 954842291477438480) (lf 954842291477438480))))) (node (node (node (node (lf 1597573) (lf 864780749256523806) (lf 140753999134836) (lf 1597573)) (node (lf 130304812884133) (lf 9297969747952281223198) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 140747891343368) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731837160) (lf 134150351650836) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3020038157) (lf 1135006073083625524) (lf 3020038157) (lf 3020038157)) (node (lf 9002857885867424645268) (lf 7527172396562072010796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 16846323828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9335178535360133824700) (lf 9002839860469435924516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3556941843) (lf 123158389325902) (lf 3556941843) (lf 3556941843)) (node (lf 4362592303) (lf 900818886352879668) (lf 4362592303) (lf 4362592303)) (node (lf 6510288977) (lf 8560027915313891016712) (lf 6510288977) (lf 6510288977)) (node (lf 3506487) (lf 15972810832) (lf 3506487) (lf 3506487))) (node (node (lf 417827) (lf 9297969740255699828752) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 8855337980866691924032) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 127552744914956) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457393) (lf 8781695121958818873412) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9463472261) (lf 1080950779504255006) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594819598) (lf 7527172388865490616350) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523123217) (lf 1130534357884059662) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679221) (lf 9002983966861419020308) (lf 7852679221) (lf 7852679221))) (node (node (lf 918828891447050372) (lf 900825483422752832) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543157) (lf 9298113870836938735660) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 1130537660042870852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 11140726822) (lf 3195139) (lf 3195139))) (node (node (lf 3691175943) (lf 1135030259721961507) (lf 3691175943) (lf 3691175943)) (node (lf 141300197728441) (lf 7822320306140008218676) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 17180983304) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 134156257230956) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 7527172381168909221904) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 9298239982621621616704) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792429613) (lf 135249326112780) (lf 68726792429613) (lf 68726792429613)) (node (lf 3441021) (lf 8781623065464292442182) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9597689991) (lf 1080971124496269356) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 8855392005370522796062) (lf 16308936883) (lf 16308936883)) (node (lf 101553901350691461164236816) (lf 16845668388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1103514964915290292) (lf 8560181045397803286550) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6420178585566483398790) (lf 1080969474624847936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548443) (lf 954858784151748654) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 138004279394384) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 135251070943270) (lf 3391773) (lf 3391773))) (node (node (lf 118759605059732) (lf 8264852992934283558928) (lf 118759605059732) (lf 118759605059732)) (node (lf 46734412161093) (lf 9298239976024551850036) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 8707754990291166740488) (lf 15906709733) (lf 15906709733)) (node (lf 3178833) (lf 1044936275599687736) (lf 3178833) (lf 3178833))) (node (node (lf 7046750217) (lf 8855446040869469945872) (lf 7046750217) (lf 7046750217)) (node (lf 5302214667) (lf 1008918473160114252) (lf 5302214667) (lf 5302214667)) (node (lf 8855504637150434525356) (lf 130851414065166) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 878296495001272336) (lf 1071975465952673872) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 110510650499207) (lf 1135002774548742190) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702591025331) (lf 7822230229749414133804) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 16845832248) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693417238545760312) (lf 9002758795676143108132) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 79724123619464) (lf 112161125417036) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389140541) (lf 9298059828740921819182) (lf 8389140541) (lf 8389140541)) (node (lf 794717) (lf 140753864188020) (lf 794717) (lf 794717)) (node (lf 3457325) (lf 108864805060676) (lf 3457325) (lf 3457325))) (node (node (lf 855771350710796430) (lf 7084333429808762830864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5302198343) (lf 1008918473160097846) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 140753998249992) (lf 15638257831) (lf 15638257831)) (node (lf 3490139) (lf 8560181070686570725444) (lf 3490139) (lf 3490139))) (node (node (lf 11745468587) (lf 7084333437505344225310) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 9298167936022699835476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436268718) (lf 9003083042754686468110) (lf 131957436268718) (lf 131957436268718)) (node (lf 1008913528579162128) (lf 1108013066178330712) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1597575) (lf 918821190502998046) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 86866653528094) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 1130531059214909452) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663541480) (lf 7969876226739257507860) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5167751181) (lf 107215269134390) (lf 5167751181) (lf 5167751181)) (node (lf 11437260579666835947558) (lf 8855337969871575646252) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 188022394601542) (lf 2097403) (lf 188022394601542) (lf 188022394601542)) (node (lf 25636487230) (lf 8560181053094384680996) (lf 25636487230) (lf 25636487230))) (node (node (lf 5704687637) (lf 138551552344142) (lf 5704687637) (lf 5704687637)) (node (lf 4228309023) (lf 1008905279020384308) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 7969741112153366380552) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473723) (lf 127557845188696) (lf 3473723) (lf 3473723))) (node (node (lf 1466531) (lf 79170072133648) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 8265060184905422045248) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957033582792) (lf 16509927436) (lf 131957033582792) (lf 131957033582792)) (node (lf 3375481) (lf 1153051260133146692) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000375941) (lf 783720904101576748) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 8855337962174994251806) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 1130511268542185492) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 6789140491931134230550) (lf 7852433461) (lf 7852433461))) (node (node (lf 43432789811215) (lf 918841539252813888) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953526453) (lf 7084360467899201519662) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493385) (lf 138001997496390) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293443) (lf 134151559610406) (lf 3293443) (lf 3293443))) (node (node (lf 10134659209) (lf 1135039058432458864) (lf 10134659209) (lf 10134659209)) (node (lf 140750441922744) (lf 918833285265195060) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892515) (lf 8707691939896383438856) (lf 1892515) (lf 1892515)) (node (lf 3490121) (lf 17181818990) (lf 3490121) (lf 3490121))) (node (node (lf 6912663591) (lf 9298059812248247402512) (lf 6912663591) (lf 6912663591)) (node (lf 119310502109321) (lf 8855355999663247949896) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 1108004264984903692) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359103) (lf 8707908146763358076998) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10134610055) (lf 95668450803758) (lf 10134610055) (lf 10134610055)) (node (lf 29140480991253) (lf 9298239963929923944478) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 11141341222) (lf 16309199059) (lf 16309199059)) (node (lf 2023666) (lf 135249997201430) (lf 2023666) (lf 2023666))) (node (node (lf 783713206245908614) (lf 1135012667535679552) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564827) (lf 7379562416274619760686) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1130531064315183192) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 1108016361357819942) (lf 3522845) (lf 3522845))) (node (node (lf 1302683) (lf 6641602564839673528336) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 954868679756480566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1044909887320621064) (lf 16443613413) (lf 16443613413)) (node (lf 3391829) (lf 8560262128882793775160) (lf 3391829) (lf 3391829))) (node (node (lf 7046897673) (lf 6641602572536254922782) (lf 7046897673) (lf 7046897673)) (node (lf 1053954476615417994) (lf 8855392030659290234956) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 8781478919489890746382) (lf 1957999) (lf 1957999)) (node (lf 89619861782544) (lf 1062977062656868432) (lf 89619861782544) (lf 89619861782544)))) (node (node (node (lf 13490004101) (lf 864790095440904244) (lf 13490004101) (lf 13490004101)) (node (lf 103916265447589) (lf 864785690750533676) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 16845946950) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 11006509092) (lf 2072701) (lf 2072701))) (node (node (lf 9731932296) (lf 954875284275494988) (lf 9731932296) (lf 9731932296)) (node (lf 499757) (lf 8855355985369596788782) (lf 499757) (lf 499757)) (node (lf 8389369933) (lf 76974940848136) (lf 8389369933) (lf 8389369933)) (node (lf 3522863) (lf 130855037943876) (lf 3522863) (lf 3522863))) (node (node (lf 8191210140077751713934) (lf 7822203192758487072784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 109964519030918) (lf 123151745400886) (lf 109964519030918) (lf 109964519030918)) (node (lf 16577781959) (lf 7969660049559096819724) (lf 16577781959) (lf 16577781959)) (node (lf 3408225) (lf 1153030369411907652) (lf 3408225) (lf 3408225))) (node (node (lf 15772016811) (lf 7822203200455068467230) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 747682759421771784) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 140753998299150) (lf 62129856946281) (lf 62129856946281)) (node (lf 1134986279256612880) (lf 1108019663248195672) (lf 1134986279256612880) (lf 1134986279256612880))))) (node (node (node (node (lf 1597587) (lf 107212987547678) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 1134993975837900830) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920481182758518798) (lf 747682759824424974) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16443662547) (lf 9002902902068126203924) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743109) (lf 123156241842230) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437260579116744491030) (lf 8265060173910305767468) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 188021991850006) (lf 1130512371275055172) (lf 188021991850006) (lf 188021991850006)) (node (lf 141304224555201) (lf 8781695104366632828964) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 117110136283283) (lf 1080980466318344259) (lf 117110136283283) (lf 117110136283283)) (node (lf 516127) (lf 7527136372163099492404) (lf 516127) (lf 516127)) (node (lf 140752589668568) (lf 107761266884616) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408193) (lf 16510550104) (lf 3408193) (lf 3408193))) (node (node (lf 55528894341157) (lf 1134986279256506384) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1008911876090347584) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 7969876222341210996748) (lf 16040943819) (lf 16040943819)) (node (lf 3473785) (lf 1044943972181082182) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221666949) (lf 900814494413422636) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 8265060166213724373022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 10403102742) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706483601589) (lf 1107976777864888342) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 43433863667727) (lf 107215269249088) (lf 43433863667727) (lf 43433863667727)) (node (lf 499755) (lf 7822230230848925761582) (lf 499755) (lf 499755)) (node (lf 123159866671304) (lf 1130531063107223622) (lf 123159866671304) (lf 123159866671304)) (node (lf 3514795) (lf 7969822193439333613606) (lf 3514795) (lf 3514795))) (node (node (lf 14563860617) (lf 6420178585559972954128) (lf 14563860617) (lf 14563860617)) (node (lf 581699) (lf 954862082686828596) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 7969876220142187741192) (lf 1990851) (lf 1990851)) (node (lf 3391821) (lf 8781532985775163473976) (lf 3391821) (lf 3391821))) (node (node (lf 126455515504802) (lf 8855355968876922372112) (lf 126455515504802) (lf 126455515504802)) (node (lf 972888033719779464) (lf 1135017065582280776) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091597) (lf 1108016359612989452) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473791) (lf 1153049061244076102) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13355901063) (lf 900827139535339566) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 7379481350381815316524) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 7852597305) (lf 1153052356557783062) (lf 7852597305) (lf 7852597305))) (node (node (lf 1140973577) (lf 109964249645128) (lf 1140973577) (lf 1140973577)) (node (lf 2056371) (lf 8265006131814288850990) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 140751985139800) (lf 1728667) (lf 1728667)) (node (lf 3211553) (lf 12348686392) (lf 3211553) (lf 3211553))) (node (node (lf 499733) (lf 7527046280379342618640) (lf 499733) (lf 499733)) (node (lf 117111478853765) (lf 918844280247222326) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 8560262102494514708488) (lf 16443547813) (lf 16443547813)) (node (lf 3408215) (lf 9003056044246666379320) (lf 3408215) (lf 3408215))) (node (node (lf 1333122668064718856) (lf 7527046288075924013086) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 59928551710789) (lf 9298239989218691383372) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856700463) (lf 8560181040999756775438) (lf 62129856700463) (lf 62129856700463)) (node (lf 878307490117713936) (lf 140753058463824) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 9597722763) (lf 98966985883700) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 1008900880973873196) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 16846094424) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711436585126035516) (lf 130852890460196) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10134659219) (lf 1080976068271767619) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 1080959575597367342) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 78074452492296) (lf 15101305037) (lf 15101305037)) (node (lf 3424565) (lf 127556637229126) (lf 3424565) (lf 3424565))) (node (node (lf 4362330129) (lf 810727101388193808) (lf 4362330129) (lf 4362330129)) (node (lf 1646665) (lf 1080980466318344246) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 1098986069003206724) (lf 3514795) (lf 3514795))) (node (node (lf 11068316684945203691532) (lf 810734797969588254) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062970472097464516) (lf 1130511267736879112) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171752) (lf 90169885884436) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 783715955963707422) (lf 1153052362060709992) (lf 783715955963707422) (lf 783715955963707422)))))) (node (node (node (node (node (lf 1138821) (lf 878300893987373086) (lf 1153055660864077932) (lf 1138821)) (node (lf 11068532865973856010252) (lf 7822230222052832739358) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097415308) (lf 1130531058946473992) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419363565) (lf 118757188632596) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7453250302387237781643) (lf 1008913530995081268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 7822284272944942678060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 15973179502) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345131196) (lf 7969822192339821985828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161436819) (lf 116561319460942) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898681516) (lf 8855446057362144362542) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321375) (lf 90169080578056) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 14496235600) (lf 3408183) (lf 3408183))) (node (node (lf 6510092305) (lf 7822230214356251344912) (lf 6510092305) (lf 6510092305)) (node (lf 48933703852103) (lf 900825483825446976) (lf 48933703852103) (lf 48933703852103)) (node (lf 860233) (lf 108861046964236) (lf 860233) (lf 860233)) (node (lf 3285391) (lf 9002983993249698086980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 1008913529518686238) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 8265006123018195828766) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523155985) (lf 85221681266702) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 1098959680724140052) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 138549404860470) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362543159) (lf 1135001672419491884) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 1044942876092203076) (lf 6510288969) (lf 6510288969)) (node (lf 1157563658807279808) (lf 140753998479396) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1237015) (lf 1080987066810892384) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 130851011411976) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 16510681192) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 8265006115321614434320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877768) (lf 9298113881832055013440) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930637) (lf 972854491232206860) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375485) (lf 140750776565830) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764803079) (lf 107213927071788) (lf 4764803079) (lf 4764803079)) (node (lf 7717969971) (lf 1080950779504345118) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192721) (lf 135250333319190) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135041812513980628) (lf 1107993270539550742) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 96217938927759) (lf 1008911880586788928) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564861) (lf 900815587817996334) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 140750777180230) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 1107993271613292582) (lf 3195157) (lf 3195157))) (node (node (lf 14564139145) (lf 7526983229984559317008) (lf 14564139145) (lf 14564139145)) (node (lf 1663171) (lf 8855392017465150701620) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 891787498379329544) (lf 7315693637) (lf 7315693637)) (node (lf 3408207) (lf 1107994372332896312) (lf 3408207) (lf 3408207))) (node (node (lf 7046750245) (lf 8265096187314162008080) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 9298167929425630068808) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 91268994875406) (lf 139104127393965) (lf 139104127393965)) (node (lf 711647910458277904) (lf 140753998757958) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 4899086345) (lf 1008913530592428078) (lf 4899086345) (lf 4899086345)) (node (lf 93091568025198314593337364) (lf 7379508371979579588652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 1130537658029604902) (lf 64327672045589) (lf 64327672045589)) (node (lf 206715971371064) (lf 7969741127546529169444) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 5435957257) (lf 1080973874818842696) (lf 5435957257) (lf 5435957257)) (node (lf 4362575925) (lf 7822320302841473335342) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 135255903395950) (lf 6510321749) (lf 6510321749)) (node (lf 3375405) (lf 134152767569976) (lf 3375405) (lf 3375405))) (node (node (lf 2080563215) (lf 9297933711458680799248) (lf 2080563215) (lf 2080563215)) (node (lf 8412670170696942895236) (lf 1135017065582231606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463)) (node (lf 3391835) (lf 140753998643256) (lf 3391835) (lf 3391835))) (node (node (lf 7181017131) (lf 9297933719155262193694) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114947140) (lf 1135030259721961550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 8560262105793049591822) (lf 132507192058031) (lf 132507192058031)) (node (lf 954870333050617872) (lf 135256305729616) (lf 954870333050617872) (lf 954870333050617872))))) (node (node (node (node (lf 1138823) (lf 864777994370547742) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 864777994169139230) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 10403020812) (lf 61028331806735) (lf 61028331806735)) (node (lf 1153054011731837160) (lf 16509992980) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5167521805) (lf 1135014320561684532) (lf 5167521805) (lf 5167521805)) (node (lf 31339772698647) (lf 900814488709169196) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973368903) (lf 2015387) (lf 5973368903) (lf 5973368903)) (node (lf 3129454) (lf 1107986674409209892) (lf 3129454) (lf 3129454))) (node (node (lf 5704425491) (lf 131948912164931) (lf 5704425491) (lf 5704425491)) (node (lf 4362592287) (lf 918833285130797108) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098192) (lf 8707601867903835865096) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522871) (lf 16375513168) (lf 3522871) (lf 3522871))) (node (node (lf 1351843) (lf 864770297587744784) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 9298059838636526469184) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582820) (lf 129751768203276) (lf 131957033582820) (lf 131957033582820)) (node (lf 3482023) (lf 9003056050843736145988) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 1080971123556745246) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943849737030778894) (lf 900806792127774750) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 135250333253646) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566549) (lf 1108016360149860372) (lf 8389566549) (lf 8389566549))) (node (node (lf 918828891648401540) (lf 900827140743299136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362543157) (lf 8855446056262632734764) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 138005219672132) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 118758396592166) (lf 3219847) (lf 3219847))) (node (node (lf 10671546515) (lf 1135030262339436640) (lf 10671546515) (lf 10671546515)) (node (lf 106115624304824) (lf 8265042163909842763828) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 7305739390291907379208) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 16510713964) (lf 3162439) (lf 3162439))) (node (node (lf 3691372583) (lf 900799095546380304) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125705) (lf 918844280381472840) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 8560262104693537964044) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473789) (lf 9002983994349209714758) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10134560903) (lf 1135001675037114412) (lf 10134560903) (lf 10134560903)) (node (lf 1089970077883973778) (lf 9298113863140357341214) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728595) (lf 891802896575283236) (lf 1728595) (lf 1728595)) (node (lf 1135041811574325428) (lf 8707754997987748134934) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 711647915559436422) (lf 1080969471201927232) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2056381) (lf 1008901980485500974) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 130852286480464) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 8560262118987189125158) (lf 3440925) (lf 3440925))) (node (node (lf 972878684649324680) (lf 8855148803294062952464) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 55531042086981) (lf 900825483422728246) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 1107994369111670792) (lf 16443580645) (lf 16443580645)) (node (lf 3211601) (lf 1071957873766563896) (lf 3211601) (lf 3211601))) (node (node (lf 3825508361) (lf 9298167898639304491024) (lf 3825508361) (lf 3825508361)) (node (lf 99740291179273090748661770) (lf 1080976068271784012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9298240007368015970476) (lf 134149948997646) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 783715955024183312) (lf 1098997064119550032) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 13490004103) (lf 1135002771931029550) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 13154607172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072827) (lf 101166076067876) (lf 2072827) (lf 2072827))) (node (node (lf 79724123619464) (lf 112155421147203) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094074925) (lf 918829986730311726) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 140754334679156) (lf 6241820749) (lf 6241820749)) (node (lf 3506477) (lf 13153992772) (lf 3506477) (lf 3506477))) (node (node (lf 999886538786652302) (lf 7379481334988652527632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4899528711) (lf 1080976068271767606) (lf 4899528711) (lf 4899528711)) (node (lf 16577847527) (lf 78074720927756) (lf 16577847527) (lf 16577847527)) (node (lf 3539291) (lf 8707755023276515573828) (lf 3539291) (lf 3539291))) (node (node (lf 11611234443) (lf 7379481342685233922078) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 9298239993616737894484) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436235950) (lf 1108016359747207182) (lf 131957436235950) (lf 131957436235950)) (node (lf 1080943082922598416) (lf 1153049062452035672) (lf 1080943082922598416) (lf 1080943082922598416))))) (node (node (node (node (lf 1204363) (lf 918841536971112478) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 954849988058726430) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920481182758551622) (lf 135250333237260) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140753663525096) (lf 1107993270405333012) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 95117487743115) (lf 10939383862) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437260579666835947542) (lf 9298059827641410191404) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1540279456575832086) (lf 135252279517240) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 25636487230) (lf 1107994370990719012) (lf 25636487230) (lf 25636487230))) (node (node (lf 10182981059645083369476) (lf 1008922875703066708) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516151) (lf 1080962874132054068) (lf 516151) (lf 516151)) (node (lf 123709958095064) (lf 8560036922513145774088) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522875) (lf 129756868477016) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 954842291477331984) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 8855355995265201438784) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033566408) (lf 17181016076) (lf 131957033566408) (lf 131957033566408)) (node (lf 3408249) (lf 1108019661906018372) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 810742501865848876) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 9298059819944828796958) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 1130531059751780372) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727329169461) (lf 7305649325995941199894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863553039) (lf 105558351282211) (lf 43433863553039) (lf 43433863553039)) (node (lf 12886417588) (lf 7379508373079091216430) (lf 12886417588) (lf 12886417588)) (node (lf 15101272277) (lf 972886381565771846) (lf 15101272277) (lf 15101272277)) (node (lf 3326211) (lf 16510140454) (lf 3326211) (lf 3326211))) (node (node (lf 12416376981) (lf 1135039055815114819) (lf 12416376981) (lf 12416376981)) (node (lf 140750441906360) (lf 7822338320538517733428) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990891) (lf 1107986672530161672) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 16510779508) (lf 3244363) (lf 3244363))) (node (node (lf 30239724199943) (lf 918813494055895056) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595131529) (lf 9298077857433082495048) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 1108013061078056972) (lf 130307900154029) (lf 130307900154029)) (node (lf 3383707) (lf 8781695123058330501190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 864786796906020910) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412517) (lf 6641611587432091074604) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 16845684774) (lf 14295916691) (lf 14295916691)) (node (lf 16577872102) (lf 8560262110191096102934) (lf 16577872102) (lf 16577872102))) (node (node (lf 783713206178758790) (lf 1135014321366990912) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 7527136368864564609070) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130533263338471512) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 140753998495782) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 774698304369164304) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 1008911876090232886) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1062924286098538504) (lf 15906676933) (lf 15906676933)) (node (lf 3424597) (lf 1108004267937693752) (lf 3424597) (lf 3424597))) (node (node (lf 1333096278577676296) (lf 774706000950558750) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1679437) (lf 9298113888429124780108) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 1107986672932814862) (lf 7584211051) (lf 7584211051)) (node (lf 107212047826960) (lf 1071984262045827152) (lf 107212047826960) (lf 107212047826960)))) (node (node (node (lf 13490069641) (lf 900818892459933748) (lf 13490069641) (lf 13490069641)) (node (lf 103916265447573) (lf 900814488306368556) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530437) (lf 1269840) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711436585663037532) (lf 118758262374436) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1204243) (lf 1008918477656555596) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 9298077843139431333934) (lf 8389107757) (lf 8389107757)) (node (lf 761933) (lf 8559919828922833928200) (lf 761933) (lf 761933)) (node (lf 3277107) (lf 16510386244) (lf 3277107) (lf 3277107))) (node (node (lf 253969) (lf 8264925050528321617936) (lf 253969) (lf 253969)) (node (lf 1035937878814244998) (lf 131948912164918) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 1107966881589002252) (lf 16577781927) (lf 16577781927)) (node (lf 3440993) (lf 972885277557784644) (lf 3440993) (lf 3440993))) (node (node (lf 1417261) (lf 8264925058224903012382) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 10402988040) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 82473304375316) (lf 62129856946257) (lf 62129856946257)) (node (lf 1135014318145765392) (lf 1153055659521900632) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 7158066364012550996100) (lf 954849988058832926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 7379562407478526738462) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 10403037198) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16443662515) (lf 972858889278717972) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787525) (lf 123151745310774) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 9298077842039919706156) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 107762542051396) (lf 1777753) (lf 1777753)) (node (lf 141303419248833) (lf 9003056033251550101540) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12147925125) (lf 1135023665269669972) (lf 12147925125) (lf 12147925125)) (node (lf 12953575599) (lf 864790089736650804) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652184) (lf 108860778528776) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440961) (lf 17181638744) (lf 3440961) (lf 3440961))) (node (node (lf 99517413499013) (lf 7379562399781945344016) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 1080969471202017344) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 1107993269868462092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506553) (lf 1062958370958999622) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 900827139401121836) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 8855355976573503766558) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 891797948437413910) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104664461525) (lf 108861718052886) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87420906365067) (lf 954868685058244672) (lf 87420906365067) (lf 87420906365067)) (node (lf 516147) (lf 8264952088618760306734) (lf 516147) (lf 516147)) (node (lf 761939) (lf 1071965573368102982) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567))) (node (node (lf 14564139159) (lf 6641539514444890226704) (lf 14564139159) (lf 14564139159)) (node (lf 614467) (lf 1008905279020580916) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8560172030501967134728) (lf 1990819) (lf 1990819)) (node (lf 3440973) (lf 1107993272821252152) (lf 3440973) (lf 3440973))) (node (node (lf 126455045701766) (lf 9298077826646756917264) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044945627757707400) (lf 8265096218100487585864) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091565) (lf 1153052355886694412) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506559) (lf 1153051260267364422) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13356032135) (lf 918829992434565166) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 7822203208151649861676) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 91269867634726) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852466233) (lf 1108019658819010582) (lf 7852466233) (lf 7852466233))) (node (node (lf 5435957263) (lf 954873085252239432) (lf 5435957263) (lf 5435957263)) (node (lf 1400987) (lf 8855301942174068244526) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130533264412213352) (lf 2056395) (lf 2056395)) (node (lf 3375401) (lf 118759604551736) (lf 3375401) (lf 3375401))) (node (node (lf 761877) (lf 774698305979777040) (lf 761877) (lf 761877)) (node (lf 117111747289221) (lf 109956397858870) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8707836055084459556872) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 1108013064030847032) (lf 3424599) (lf 3424599))) (node (node (lf 1333122668064702472) (lf 774706002561171486) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59928820162629) (lf 1008922871206674510) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960495) (lf 8707754993589701623822) (lf 7449960495) (lf 7449960495)) (node (lf 900827137522073616) (lf 140753326932048) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 11476770955) (lf 954862087988478004) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 1080958476085542956) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 15570526312) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020088509751603462204) (lf 134151425392676) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12013707411) (lf 1080976073842098252) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 1135002771931119662) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1107963582785634312) (lf 16980386013) (lf 16980386013)) (node (lf 3473717) (lf 129755660517446) (lf 3473717) (lf 3473717))) (node (node (lf 6510092319) (lf 7084360451406527102992) (lf 6510092319) (lf 6510092319)) (node (lf 44535120453701) (lf 1135023662652096566) (lf 44535120453701) (lf 44535120453701)) (node (lf 860263) (lf 1107975677682155532) (lf 860263) (lf 860263)) (node (lf 3195235) (lf 135253084209220) (lf 3195235) (lf 3195235))) (node (node (lf 11068532865973856059428) (lf 7084360459103108497438) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 990904631520952460) (lf 891797947497889800) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171728) (lf 101165002326036) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 783713201077731358) (lf 1108019664321937512) (lf 783713201077731358) (lf 783713201077731358)))))) (node (node (node (node (node (lf 1204357) (lf 89620801306654) (lf 1108019664724590702) (lf 1204357)) (node (lf 130303739125925) (lf 8264952079822667284510) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139655) (lf 1130533257969762312) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419363561) (lf 127553281785876) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1155085) (lf 1080962877555081268) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 8265006130714777223212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 16846274670) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445872513900345000124) (lf 8560118002699601379364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7748434236364146507923) (lf 123156241842254) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (node (lf 15034212510) (lf 6789140484234552836104) (lf 15034212510) (lf 15034212510)) (node (lf 3424567) (lf 15570108496) (lf 3424567) (lf 3424567))) (node (node (lf 1297089473536049168) (lf 8264952072126085890064) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 57729796874311) (lf 7822320312737077985344) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 9395896332) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375473) (lf 1108004268743000132) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630683653) (lf 1080950779503992862) (lf 4630683653) (lf 4630683653)) (node (lf 11142328842320922066958) (lf 8855301933377975222302) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750412361) (lf 1044920335231418382) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566579) (lf 135249862983700) (lf 8389566579) (lf 8389566579))) (node (node (lf 7527046280383705464964) (lf 138546787147830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362543159) (lf 8265096202707324796972) (lf 4362543159) (lf 4362543159)) (node (lf 794713) (lf 1130531062973005892) (lf 794713) (lf 794713)) (node (lf 141303352131776) (lf 101166210285606) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 3691175955) (lf 1080987063388209219) (lf 3691175955) (lf 3691175955)) (node (lf 1441187619047702584) (lf 7527172400960118521908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 134149546344456) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 17181769832) (lf 3227973) (lf 3227973))) (node (node (lf 1026919682161262724) (lf 8855301925681393827856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 8855446067257749012544) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 1044912086343876620) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391869) (lf 8560262136579375169606) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617434119) (lf 1008900885470511148) (lf 2617434119) (lf 2617434119)) (node (lf 92487031301390908245950482) (lf 1134993975838097438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 101553901350691461298487368) (lf 747687708499165220) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1135041812513980596) (lf 891795194960723990) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96217938911371) (lf 1008911876090257472) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548467) (lf 918829986595913774) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 138003205521488) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 1107994371124936742) (lf 3277077) (lf 3277077))) (node (node (lf 101165137297544) (lf 711647911196475408) (lf 101165137297544) (lf 101165137297544)) (node (lf 1728707) (lf 8855446060660679245876) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 7969885227341442498568) (lf 7852564549) (lf 7852564549)) (node (lf 3457359) (lf 1153030368606601272) (lf 3457359) (lf 3457359))) (node (node (lf 3825524745) (lf 8855391997673941401616) (lf 3825524745) (lf 3825524745)) (node (lf 5302231115) (lf 9298239987019668127816) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368016167116) (lf 101164599672846) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 878288798419763216) (lf 1044953867785797712) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 9740205138888510980100) (lf 1080959575597277230) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025198314593222676) (lf 7527082324569524437036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 135251071557670) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693417238545760312) (lf 8560036937906308562980) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 79724190736521) (lf 1135017065582231619) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362575917) (lf 8265042160611307880494) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 138005220016238) (lf 6510321741) (lf 6510321741)) (node (lf 3391789) (lf 16510287928) (lf 3391789) (lf 3391789))) (node (node (lf 1288063580368977934) (lf 6641611572038928285712) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670172895966150788) (lf 112155421147190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1153051256106614792) (lf 16577798375) (lf 16577798375)) (node (lf 3440987) (lf 891820483728162884) (lf 3440987) (lf 3440987))) (node (node (lf 3154468875) (lf 6641611579735509680158) (lf 3154468875) (lf 3154468875)) (node (lf 100344237589254090412032012) (lf 1135039055815114830) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957436268774) (lf 8781623034677966864398) (lf 131957436268774) (lf 131957436268774)) (node (lf 1008895936393117712) (lf 17181884496) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 1204359) (lf 878307491057238046) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 900806791724974110) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 16845471756) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507124990184) (lf 7305739396888977145876) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 42334217707533) (lf 105564055535670) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 7822320301741961707564) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973270551) (lf 2056438) (lf 5973270551) (lf 5973270551)) (node (lf 25636487230) (lf 8560172045895129923620) (lf 25636487230) (lf 25636487230))) (node (node (lf 3556941829) (lf 131954482479182) (lf 3556941829) (lf 3556941829)) (node (lf 532543) (lf 98961281433652) (lf 532543) (lf 532543)) (node (lf 141302345490649) (lf 91268592222216) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359035) (lf 2015312) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 900799095143579664) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 918839882334961728) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 130851279847436) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506547) (lf 1108013064836153412) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074084997) (lf 1134993975838007326) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 7822320294045380313118) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412305) (lf 1130494775867523092) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566517) (lf 1153052356423565332) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 918839888039215168) (lf 1171471) (lf 1171471)) (node (lf 466997) (lf 9298167914032467279916) (lf 466997) (lf 466997)) (node (lf 5973385289) (lf 140750642962500) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 127554489745446) (lf 3227907) (lf 3227907))) (node (node (lf 10671546503) (lf 1135030259721961539) (lf 10671546503) (lf 10671546503)) (node (lf 1153027620231151800) (lf 8855337974269622157364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 828737103596027912) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 17181802604) (lf 3211591) (lf 3211591))) (node (node (lf 6912598055) (lf 8265042144118633463824) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147913) (lf 7822338331533634011208) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 8707836057283482812428) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506557) (lf 1108004268877217862) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208302727) (lf 1135014320024813612) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 8855446048566051340318) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 1130512369127571492) (lf 696403) (lf 696403)) (node (lf 16577872102) (lf 972859988790345750) (lf 16577872102) (lf 16577872102))) (node (node (lf 783705509597364358) (lf 1080971125838446656) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564851) (lf 1080959575597170734) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 16846340176) (lf 1827027) (lf 1827027)) (node (lf 3473693) (lf 1108004266729734182) (lf 3473693) (lf 3473693))) (node (node (lf 118759605059720) (lf 9297870661063897497616) (lf 118759605059720) (lf 118759605059720)) (node (lf 46734412128261) (lf 918839882200645686) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 1153030365385375752) (lf 15638241477) (lf 15638241477)) (node (lf 3244369) (lf 1098979471933440056) (lf 3244369) (lf 3244369))) (node (node (lf 7046897701) (lf 9298239956233342550032) (lf 7046897701) (lf 7046897701)) (node (lf 15772262603) (lf 1135019264605536332) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 16509943822) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 810737552788455440) (lf 135254426452048) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 9731907717) (lf 1135014320159031342) (lf 9731907717) (lf 9731907717)) (node (lf 134702322573477) (lf 8855247897879028072492) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974708232082422267924) (lf 16845930564) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056435) (lf 107763145932836) (lf 2056435) (lf 2056435))) (node (node (lf 9731948684) (lf 112163272900684) (lf 9731948684) (lf 9731948684)) (node (lf 499765) (lf 7822338317239982850094) (lf 499765) (lf 499765)) (node (lf 8389369941) (lf 17181884571) (lf 8389369941) (lf 8389369941)) (node (lf 3359023) (lf 118760409858116) (lf 3359023) (lf 3359023))) (node (node (lf 999903581552459926) (lf 7527055287578597376016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217785703672605851654) (lf 1135019264605519926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1107963583054069772) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 9002902928456405270596) (lf 3318163) (lf 3318163))) (node (node (lf 15772000427) (lf 7527055295275178770462) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 9298240000213807661152) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1153052356020912142) (lf 131407344877742) (lf 131407344877742)) (node (lf 1080953530431176720) (lf 1108016364713263192) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 1335435) (lf 89620801503262) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 1008893184392478750) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322785372643846045710) (lf 140754333827084) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1666395641519685682) (lf 891794095449096212) (lf 1666395641519685682) (lf 1666395641519685682))) (node (node (lf 112709673787531) (lf 116559171977270) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437233557518980268054) (lf 918828887218683948) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 188022394601494) (lf 138005219573816) (lf 188022394601494) (lf 188022394601494)) (node (lf 141304224686305) (lf 8560262117887677497380) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12147925139) (lf 1008922871206674499) (lf 12147925139) (lf 12147925139)) (node (lf 4228243487) (lf 1135006070465806388) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 8707610875103090622472) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935))) (node (node (lf 3557138469) (lf 1008885487811084304) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745221) (lf 9298077853035035983936) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 8781478918390379118604) (lf 16040960235) (lf 16040960235)) (node (lf 3424633) (lf 140753998741572) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 94568939175980) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 918821190637289502) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388905489) (lf 140747891441684) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664576213) (lf 1107975678353244182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 25840603750411) (lf 105564055650368) (lf 25840603750411) (lf 25840603750411)) (node (lf 516157) (lf 7527082325669036064814) (lf 516157) (lf 516157)) (node (lf 14564368585) (lf 1130522267014070342) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 17181229094) (lf 3449251) (lf 3449251))) (node (node (lf 14563860629) (lf 1135039060579942512) (lf 14563860629) (lf 14563860629)) (node (lf 1597507) (lf 8265060178308352278580) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 7305793433487435923464) (lf 1925315) (lf 1925315)) (node (lf 3293515) (lf 2097398) (lf 3293515) (lf 3293515))) (node (node (lf 56628540203047) (lf 7822338300747308433424) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 1008916274136858696) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823949) (lf 9003074034455920082956) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408255) (lf 9003056051943247773766) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355835527) (lf 864786790463569966) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 783720896786710572) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 882796796832153638) (lf 16309182611) (lf 16309182611)) (node (lf 2023654) (lf 1108004265655992342) (lf 2023654) (lf 2023654))) (node (node (lf 1187857) (lf 918844280247222339) (lf 1187857) (lf 1187857)) (node (lf 1466539) (lf 864786791201767470) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 135254427000920) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 107764488110136) (lf 3440927) (lf 3440927))) (node (node (lf 1269899) (lf 7084324422609508073488) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 1080969471201902646) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 135249057677320) (lf 15906676901) (lf 15906676901)) (node (lf 3539285) (lf 1153040264211398712) (lf 3539285) (lf 3539285))) (node (node (lf 1333122668064718884) (lf 7084324430306089467934) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 44535388921925) (lf 8855446073854818779212) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 891790796914212878) (lf 7584211023) (lf 7584211023)) (node (lf 864780748316999696) (lf 1099005860212703312) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 900799099506311300) (lf 900827139937992756) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702859493557) (lf 918828887084285996) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530389) (lf 2056272) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711436585663037500) (lf 127554355527716) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1543675923) (lf 1008918473160097859) (lf 1543675923) (lf 1543675923)) (node (lf 1024061) (lf 954858784151945262) (lf 1024061) (lf 1024061)) (node (lf 1024093) (lf 8707493781512778776584) (lf 1024093) (lf 1024093)) (node (lf 3375413) (lf 13288210502) (lf 3375413) (lf 3375413))) (node (node (lf 532511) (lf 8855220860888101011472) (lf 532511) (lf 532511)) (node (lf 1035937878814244998) (lf 138546787237942) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 82472767504396) (lf 15503777959) (lf 15503777959)) (node (lf 3473761) (lf 1044942872669454404) (lf 3473761) (lf 3473761))) (node (node (lf 59926403964941) (lf 8855220868584682405918) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 16845438984) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 675621313334919188) (lf 62129856913489) (lf 62129856913489)) (node (lf 774708756708950046) (lf 140753998905432) (lf 774708756708950046) (lf 774708756708950046))))) (node (node (node (node (lf 1089541) (lf 954870333990141982) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 7527136360068471586846) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 16845488142) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 1044916484390387732) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552868493) (lf 123158389325878) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737953558581) (lf 954857684640317484) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288981) (lf 138001863278660) (lf 6510288981) (lf 6510288981)) (node (lf 141304157569248) (lf 1108013062688669732) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14295408773) (lf 1135023662652096579) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 7822284277342989189172) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 9127460872) (lf 843877) (lf 843877)) (node (lf 3473729) (lf 129757942218856) (lf 3473729) (lf 3473729))) (node (node (lf 125906229502117) (lf 7527136352371890192400) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 1135012667535769664) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 891789697402585100) (lf 1941613) (lf 1941613)) (node (lf 3539321) (lf 1071965570347958342) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7231862348606289805445) (lf 918828892922937388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 9298077834343338311710) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 85222218137622) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664461493) (lf 16510009366) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96216999387275) (lf 954868679756505152) (lf 96216999387275) (lf 96216999387275)) (node (lf 516139) (lf 8855247898978539700270) (lf 516139) (lf 516139)) (node (lf 761931) (lf 1130534361642156102) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 8707691956389057855526) (lf 3178761) (lf 3178761))) (node (node (lf 12416360585) (lf 711647909585862672) (lf 12416360585) (lf 12416360585)) (node (lf 680003) (lf 1080962874132250676) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 8707745983091911983112) (lf 1597603) (lf 1597603)) (node (lf 3457357) (lf 891813886658396216) (lf 3457357) (lf 3457357))) (node (node (lf 1035923583015338118) (lf 954842291477528592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262138234951729288) (lf 8855392028460266979400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057627309) (lf 140753998282764) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539327) (lf 1108016363505303622) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7305658333200028598407) (lf 107214061289518) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 8264925065921484406828) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 972868789379727398) (lf 46734814781461) (lf 46734814781461)) (node (lf 7047159865) (lf 140753998364694) (lf 7047159865) (lf 7047159865))) (node (node (lf 1140957193) (lf 1008916274136809507) (lf 1140957193) (lf 1140957193)) (node (lf 2056363) (lf 9298023799943902789678) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1130534363923857512) (lf 1663131) (lf 1663131)) (node (lf 3408169) (lf 127555697705016) (lf 3408169) (lf 3408169))) (node (node (lf 761869) (lf 7822194185559232315408) (lf 761869) (lf 761869)) (node (lf 8412670172896167502018) (lf 954873077803057206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 1153040260990173192) (lf 7047274567) (lf 7047274567)) (node (lf 3490135) (lf 8781713129760258621496) (lf 3490135) (lf 3490135))) (node (node (lf 1400875) (lf 7822194193255813709854) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1080980466318344270) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 972855590743834638) (lf 7449927727) (lf 7449927727)) (node (lf 918841536031588368) (lf 1099009158747635792) (lf 918841536031588368) (lf 918841536031588368)))) (node (node (node (lf 13624254603) (lf 954870335466537012) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 7379562415175108132908) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 16846225512) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719085) (lf 16510124068) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161191059) (lf 1135019264605519939) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 8265096203806836424750) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 81372987424776) (lf 14832804045) (lf 14832804045)) (node (lf 3506485) (lf 130855172161606) (lf 3506485) (lf 3506485))) (node (node (lf 532497) (lf 7379508356586416799760) (lf 532497) (lf 532497)) (node (lf 48933166964805) (lf 1080987063388209206) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 91268860657676) (lf 7584161865) (lf 7584161865)) (node (lf 3260771) (lf 140750642348100) (lf 3260771) (lf 3260771))) (node (node (lf 11068532857727317475340) (lf 7379508364282998194206) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062962225558880396) (lf 1130512367248523272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662138960) (lf 107762072190996) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 878297595452440606) (lf 1153055660595642472) (lf 878297595452440606) (lf 878297595452440606)))))))
set_option maxRecDepth 524288 in
private def p32352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193a3aec4c30eba1e643b3517980ae0de28bbc575037945d62ba864ea29f016c8a7447788ee138281cc343207145ce27f848486ef0d0c1bb5171802a03528a4c54f08fa4522387c7b50e1e0b0a8b1c56722c545be07b8463004e0452844c25d08ce04521bac3430ad20ebc1ba448b831e4222243c487098e122a8b6c2fb042145ae2a6860721c10d961a08364a2d315348b3c5670b1945961648230a2c71644293864ea2c315ac8afc3b522ad0fd61a0803707e945762c9915b8a9e0eea3d1c5310a6600721fac3f706c50fbe1fa83ef09c11df63d1877d0a4145662b483a722af153c2c847258e4a019a8aac603214545261a09148a2a744fc2e3472d83e60b8a392c72d0e4945462b48378a29f15a41a183ab06e9452601d9148a29b17c42c6514b8ad642f28a4c3b106c9451e845872ea28b13441fd51438a6a17a28a0c5350bdd44fe29a8644a1d30d0c1d490e8a27b0174850513b8ab211ec87545eb868217aa89cc57306ef01441bb40a78056039c05351378a9a16421b8c34306e10a2e02b8374850f0a2c1638286a11301748444a63a26e2c9417a8a62a26f0bac17282e714e119360c680350341192627c84b30a29174632685270c9117362e885250b9944d627e86970a3144ce279808f219216b410091318f5a1bae3c686eaa25f18bc3198ba4a25b1a8428d512b83c208a2894c55d0351449e03d80a2a24b186432351238bde183a890c4fd0d4106fe19081bea23f148c88ec5250bd1446e2aa83f70ba11d1639d87a90e8944268848fd71f8e19747a55109a2123f3432d8f48a213197c32c8f4e9adb35b48848dc8a23301ec06740a780f6029a32bd04d05c6188412646538ca614bc32b51179e123c2c2f98f06a22b171434f504182a64104270451d863a426228dc51d098a146a38ac7bf05861c8c38a5113852a44463dc87078f321c1a887c5230bd1443618e85e8a217141428a510981b2361a883c07b014944160ab80a4a20701ec0664d6d81ba038c6b650c1a1823c92880c19103da007287fc31d06593fce00885408ac7158c1b7c33b06dd3d567f9865b0cb23d527f9cf630cbe3fca87ec0e51b5543ee1418143051143e60c785710a8143de08184588f431e844c5862d13091e86317863313911cb63d186c08d7f1cb43d086be8f671ecc3da8750a1eb05d44d850f383d608c2878c40b135943be23487ab0eab1e643aa50ed949605d44e350eb86820ecc874c03106c9439e4d390e582ee253230fc5410cde187c27050e3939605d452750e18aca163286fc30b064d1e5e3d586650d6f1adc3cb50dd89d219d21a8c33906a1436e3d0872ca1b3133426f83fca1af037c0728d868c3719bc30d50d583a22fda869c3390a860e4c1a8461b8c361382868c6410d0d433e0b7832101a502b61e384e707cd02a605480050159433627f835507f9432e31e86370a81432617a85ad0cf505be0a9816e89571394255850ca18f420436b46898a061a22862c42d0bae3f8a19ac18d005e156c13d81a686670cd416283328d5b00ec1b046ab80021ab435550c3a0261dc2860cf1b0cbe3b9a85fc54f06bd42f60c781bca17715342c650b989fe100285bcf511fb2197c7e750b58682063401e801ca16707ac10846c58f461b12614cc2b18521382858c55d007a0d8a857c6190ca942b62b490a8a15703f4171408582ae02121b9c34306e542a61a18374a14f15bc2bb8232a1430d0c85050a5802a04c2812c7870c011d1e8128746a147165c2f350a18aee0dd284fc18f037d427608c811f0039426e29a8646a13307ac11b509789fe120a1bcc34306f142561a1857706f1424e17e83308e871ed43a147298e521b1e3c286c6a1231864322508fa11e2fbc2df8aaea11f16ec2e28aac8e0313ec1fe46bd8d7a1c02846c66d0d11422e3d18724a11315dc0de47598f6a1d62843c6cb0ee51ae635c87468dcf1ea437350858f4e1dca841c7590f6a1e923afc77b0ebd420635b875ca0ff1d7c3bd870aa0fb140c201507b85f6412a83cc6fb0f321b3283bc15302ae033283ac62f05e219e2839c581032e39da838c5970b9141be14e832ca0db41642fe506b8df61e643d5506983d608ca833c5670b15165629186508b27164c2918594a0cb14bc29a85e6a0c7148c29285e6a0c31aec3d7505f8ada194282ec5d7204e416e2ff90598f661ed43c3478b8d721e2a81bc2f3206d415e4d68175145941563489053a0261e92828c7b70f4e4112827c2fb065941161779044a0230acc808504d8322064c171504b83d6085a824c66d0606171434550478b0217fa822c4f70c5e19e2365c7a90d95410e819832682e303240b85041820605ba37cc7a90df140fe1a2834709c140f6251844f08d940ee2278496a02f405c300503980b60dd281bc4f70b4e19ea81ac1eb05fe0b8a819c7a70e35250e4d680bb128540c617f8216a05f08fc14a502d89ee19e2815c12102a117b62a6858a8bd715641b240d38bd614b42f640d181a2003406950298f7e0c9c390c6bd0e411bce35e86f2a04f175c34650258f1a1eea811c693045240863dd86f18f1a1bc280fc5d90d2540762eb86928ddf1ed4377501b81f6007280cc15302e1405e3c487a78f521e9a36ac7b50da940563de86d98ef61b62809c7b50f65404617c832ca01f0bfc10946d18f661ed438c46bb8d761b42806c3cf07f5) (ReplayFast.packedGroup 6 0x1e9c36582fb065a0b3c948928b013e0bdc0ba902d208a13dc0b08625251225fa948c4f30b4a4a3e17b867aa51b0484142528b8f4e1b2c816904505ee13dc0b08625164e4a260848284a50f1604331528580aa0072941c5d90bae2b8a29ac5270a692cae316862f16554a0602580d4a4ff16f4846527d8f5e49ee3a0850ca4f3490c91350dda44e18b43db87a721b949de2df9275813e085a939c4ef20e949c605d8bb6a0db41b4349526f82f205dc5c4526d8b4e40dc89881fc858708fc0d682c30de2089291cc23f247149ae18c831b13d949a65e38b8b24cf0bf491a521d86424872932c57306e1498e05d85e124b149861e392588dff0bc431a811304ca1bfc37d86bb0f56058433e80870b3e085a92fc5e10d25491e9238414a4bb1edc92dc7a720e9496634987470831495e1a492570b3e0f9292bc34921620f9c0438214a4ab021c0b052538c5a494618a924f8d224936829902ca49713bc3168678a49318b481652478e8e1a52922d0530cf1490e33292418d6e1ee291fc44f0d2a48f638987bca4771d5423452398e2a1a5291bcbb90bc22ba291ac31d066148ce2548faea4630c7411b522f86d61262916d2290ded48ae1b584a1089e124a914d013244f0c543485225899e1202911c23f0e1d488617684ed0126487e0898160a43b03143bd52118b5a48423a4c0c5046d1bce3798748a437198c35b87aaa4331d7c3de5211a4224322399c7330f5d485e2ad81a2a42b1eac72ac6b70cd537966f281651ca9484e1e984e0a4231eb439f83e89c530564714520f842207bc2e3520d890a1204905c03b0f21384e0ac8e128a6b14d42e35209855e2cba903c0390341481604989e2a40715440d15201834606842918003213d47fe02d8372a3fb15448fdc02f0349406e029901a8ccf1e4c33351f981fa09328fbc07b01e545c60299171026147d6271910aa28f10c421e9146a317015c8c547378d721cda117c055045d47ce01a81a4a28f0d44024d147009147862ae91e0a3e3000c0d351ef8c3a09328f6c033024547ae02c90bca3d300e42ad827f034d479e3ad8492a3cb00dc1b051e38aba00f41b351e1807a0d92869c03b21a509e613c81a6a3bf016c85645498a920d428eec3cf0b39476e2b4828aa3b3153c1d885908d7f093c15a45618ac20114010840901c20dbc35f8066a3af00bc03b51d58ab6069a8e9c5232151474617f904aa39f027c1ff51cd8aa206928e5c4f92393120c8e3c4cf0a29469e0268404a2df15948d350db8aba069a71bc2fb065a38ce16882168edf15740d240f7805e0682000c027067203dc000916e86eb01441ba440580620ed403b43ff87fe132420246c78b7e183a117c22f0d8d11e671b848f1d3111de23c84768e971dbc739451f891e38ca224c02507be11243a6874b2116436c28f41f383e615028e2c47f06cd3a5629685c69c6b3a5471a5095809e42528e1c31f0661470683190e0a2ab15948aa51bf8a9616328dec55506cd46ee2b78378a37313e424151b789f60fea8dac11b020d1e660128798a36700c48d8c54f06c546be2b38590a35b05e459651ab863e05aa8d4c04f2295469e303858aa34b04a456451a38ace42ba8d0c1291331467e2b3915e8ef31de47364baf88ce2eba8cec4fb07fa45f626885149d2b123c74a51438e9e1c9a899c50502d9434e23f85eaa1a30aa45074c4f989a313c270451f86a2147c1b747b58abe0dba3d4c54b0b151e661ef90d28f2315541b1478f8f02164a3c6c6070b251e163298e7e8f07419482f47818d3a0cca3bfc7b70f4e40da3bdc50520311de673b81c91cc11b1e2b8909e80031b1c000476f81ba370a3b6c15322f91dae2b691428ed30bd489947238cda4342056c42101590d4e19c835282e30c840b8470d8e461c32369c7230da51c4e3bd87128e831dec3bc47338ef61d0238bc77b0e651ad638b86b48d871c5c36146f58ede1bd2359c76f0d651cfe3c6873e8dc71e3437146fb8f321bea370c7990dc11c463d487108d631ea4358473b8f521cea39ac7b50e691c0e3da8702848f1e1412343cd8f220f323a7c7910e9d185e3c786168a431e0c29047678f0214823b2c77f0a41130e3b684c28ec71d9c26147378ed2130a39ac76309851c4e3b584c28e231d9426143cd8e6a0f3237ac73707990b0e38982c28d631c4416142478dea091a000c6b100011abe35780008d671acc00046b58d6a00028cdc5350b9144a62b7837085170d0c14541bf831e06fa87bc18d2251158e1a390f6809301242b146898cda1a22356c3410d59466618e904ea17f0d0485f410782aa041a0ddc18f03750f4e1a283d2835306340d441a7831a069a0d1c18d034506960c681a48373063c0dc436186820d821b3c34106cd1676338859c8d0f19b434346858cda1a12341c66d0d0509360c9824c88b30d1c22c41a1831a06820b6c15302d905ce0a9817282d7054c0b5468b8cda1a2a816c2f720590d8e1a0836286bf0d041af51978ae640e2858c341216141262819048843704b400e4215842a0b2410d51958212052a8c9c05106f146461d6918f80a20dca8c6c051231715bc8545189875a44e61a19138a30f165c2e343f58aaa0fd28c2c04f037b063c2b881bca307013c8bb518187a210028bfc083019d45f60c781bf02d545ee0c78575037545de0c791768ea71ea43a95143a286)) (q (ReplayFast.packedGroup 6 0x98a994c5ad09e619f2993d01320394c6e27990c8a4ff49fc98d53218df61ba2987c3e9078e28b2976c3c707d149fe22e89d905ce49fc27d8a2b0126138c27e8a3521921ebc35d81610b5a0ac4987527fa4fe117497689d8a61f1ec439087ad0dd611744ec82e7064e0afc0ac8200a5db28b49768a330d2e4c3a98bc4a30c5a1992976c30f05ce40743df872105620c9a969c44f0946125a93fca2d0a3649fc24e84b5145e0c3c278844f0d221edc3dc87a70e22420492483c7092628d4515840f080e42347f18fe70b761e0a93fc51b096a28bc187930b09e2113c3db87a7249228d418089ff022618cc96946ff861e175c836445d8dfe117498d845d0dfe4bb493f930f946a4c3c317862d13fe28bc27c9316a61f28d4987902ca5db117437f932125d91e7e35e879ea64328cc14e9320a64b1d542365321861e0ba499053238b263b7a990c3270e32404c7ac53118d661d9a976c6ff08ba4c44519859305624bb2988c45d24fe4c4451a527f8dfe1174181927f2637060c518531188ba1bfc0c18a31262227fc98b84f926354c7e2dc85b10a814c7603780f2a62f4c5c98dca2f26334c3c9245317896a048498585150f6e133c98ac7a7090a4c4e312902ca6231bfc822930f8f4a4c36809930b861e1a427acd01d14591bfe22e8a1d05f61bfc5188a0f062a13ac34887b70f4e3d64519928d05664c344ff89ed208a48d434c8a34a51b0ccc1968699059e28d483a902d24924a327acc45d143a283c2f8930b063a27b42ec930d0b2616047ac530d862a0a7415992a313fd4c2e22e8a1d0dfe28c417d8a0f062a1a443dc86b7065a0a742c0921b894e19a237fc45d143a0bec37f8a350d3649fc27e8a330d0e189495989ed0bb249ac34787b90d6e0ccc14e92868dff117450e84f705f6486c519869d0f020cc414e82b30a36283c16889ff096a08fc37f8a2ea43713dc17d921b23320cb44f6926b059e176434787b70f4e49248169045251b28bc312928d13fd486e14e82b313fe1604317921b20e93d660d682a91d7a4b347ac5305a432125a91bc50d0e821e72300c5810c01117691b817708b94c0e22792d3894611b43d9869088bb49bc22e930317164c145c693090f2613f418184b5170e13c4227849d06361a443db871126161a2c31292d2a61717149808b82a613404c983c31b0d214c1625a92ff170d4c0e25a8b8725ae4bfc5c65301878e2e1297fc31b25fb415492452d7860649fa22ec175133a49bc22e92d71716146c34b831b249e2e3297dc4a302ce11b48cac12523294be627d8514a5af117496b92f8a5ef026c97b52f9971a0bdc27b86790f4a404c92b8b84a5af117427e92f517062e1427a8423078e175c92b87b70f721eec38886b70d72105424692d38b02198222ec45d171a189431792d30c5a4b5c58c52578636407222ec625060613f493f92f50d162e2c5c1859f170a13d421183c70636175c34987b70e761c441f29257089a11742408b8685570aac19352f7812a007297ac09f0b8a4a2a979c4d108014bc63aa83c508d24bbe1a483fca5db160476f52eb8daa059a974c3fd25cf15541b25043a08619e2972c6bd0ead4b8e19390330cf54b8639983e4a5bf444434852dd813e03ca96dc3c707c94b6696986250c5a4b5e5c392d58242471c24252d389f213f45c3862d17194b4624e84b5170e04a481d52a785e24a9a36bc3130252059c14a87070dad49fe27e927ea59f15641b152cd8ae206ea6fcc129022637e2965c6912482198a964c17702ea2672963c455020d4b160e18eaea5870bbc24e84b5028a2e1c0798113089e021c236816125831b4c3ab52bfa0aa411295ec66b064e1c843cf527f8d2e49fa95dc6970a354ae63d29074a56f02ec0b352b58422155c0d352a784ca1bec94fc7ab0cf14a4e0bc8175135d48de94f9237254e4aa42f89292a53f48dc95482b3053a48dc94f52b385f648d294fc31b235a08fc34887b90e0e4a7a953d23706360bec953833106660c7414e82b325634aa48d692a3255b05e457352a7a46e4ac491b92a705664aae95492ad25554ac634c92af82f22f0a953d2ab254e4aa4956d2270f6e1e9c0bc904516594a9e95492a7255705e45e252a982f22d82953c2fb065a0b3c91387b70f4e49240bc8bbd205a4a96090929d8c4a0a12944c1ad052548de944929d246d4a8e11f81ad05261c1c3dc9226a46f48dc19982b324d3146c25a813d0ca617449348b2b201549a65b28b31178204a43198e5ca46f0bec192867309fa42342de92690666146c1598143096a2cbc3298bbf246e034c0898e2ca53b05d4944831b05f61a443db87b90f4e1c1c35b8333053a0acc94e84fd0d0e1894332849d0a354a7617d92a3253a2cc411f82a3246a0a4c0d68aeaa53b0bec94e52a396ca4114585528986361a443db87a70d361a7494482b325320a7417d8175253a2cc45b292a18f721c1c18d823f253f04a414a529d85ee13dc822867b12fe167c2d28b27013e412c10b80ef01e607b494dc06901a94a665e38b63165e41468289226a5131a7434d82fb25122f1c19682cf16c6489c3db87a7205a4114312862d165e0a140908bbea513466418d928925061a4a94bd011252b04841678284a5131a7434d928916ca4a4e2c9858105523b7a944c7b70f4e4a2417b84f70cf6167c71b528ba2fa1002944c0870f6e) (ReplayFast.packedGroup 6 0x2e144ac86970a36423439192d10b762e1c8408b8309e2113c1e3876292b32e140948b8b0b2616042eb8e590dc247fc2058fb88eaf394c09e851b0d2e2e2c2c985811fb10a460d8877f08ba0a440bb8b19259225645c58b1914fe13f414e86bd170e12d428a84cf170a495c2eb87b90d6e164c0cb8581250e18942408485007643dc74d87831d3d1af627881130c66128c227846d0eae1af413349598d2e146c25a8b8709e218cc96146f381761784114429183621dfc1488b19171a0b0e18d92be852305dc3bf41b18efe11740d886f305220bf417c82c30d3a49a43bf845d03620a4416187810de50b0e17c82fd0de62cbc5e3862f05862cbc5e3862f1526065c1578ee5242e39b2161c2f9165e0bf41958b630a3612d40a1813d177e17446fc429188ba1dfc0d886f305220acc1618781146a4042161c45d0efe06c4379829105660b0c3c08b628587087414882b324590a4622e877f03621bcc16182910d3a48d43c083310a360a740a18145027a0c1c25a80f101e602bc043864d21ea256455a9057158943d653a8a6520af08fc36b495983c2194c4ac8b0b025238fa4acc2f3032e37ec0fd81130dca488c5af42918de62a4c9048b2f05e6065c148869b25310a4691a851b16c62ba425a8313035a08fc5df81130252098414887030ded0b0e0d8877f21ea11743bf81b10de61a7491a831b255a415c2f0817512b225fc4c781e105da0b0a956c17512d94aae27e9338a553178481152a18ba606ac941c31d046546b62f08f608de74a0c37982f925551bce94186f3235a0ccc198829d05660c1c18e92b0a35b46b418e832902f22d84573922d855206b4773917b1d4d46b61969011053a46b41768179178a48b45b0529389d241d2941c6f3255e0bf434c8333246a0cc41598307235a4ab4954894385da250a938c22f01e11da60f087689287078499041b18efe06c44a19292a0df10b44d65015805a01da4a1c77f0362250c0ba898e94570c7483749439286175c0d89056928711743bf81b1128628aa7fdc2fd211928ae515879f0f6e1e9c0ba896d063a40dc4d98a8d85fa1a6c19849438efe1b843bf81b10162250a515c17512b11b8618d901483631dfc22e81b10dc228aa52dc2f905660cba515ca2b152a2a3452d85d90f3e1edc3dd87a70f1616042fd85a5151613ec8169045249218945328a8f096a4b52546c31b14562a5499d8a650c5e40b43d29327151928ae2f882fd0d3648d40698593250628aa3bec05503711b86370877d246a4a0c91a85f1265d2cc60f081ad044928ae2c08ffa8efb1b840d88a2b0d361edc3d3903716621df45754b3196ca4cec87f8b31053a4a82515d257244e2d7246fd3250f551e7e18d86928efb0c6c0f085d90d261eec378822901762eea370c6e105f20bf49918b31206e1e94809925716511b8619585f10ef906c62f881b10dc20cac3bec5930b023c9a370c2fd0be2175634f833283631bcc0d8859f0b4e16a42ea829d255205e41898bb1178a140c2c0868b0c4a4b2a2ead0ff02f22b9c18b81e10bb21a4c3dd86f124e208a20d8c1b121fe0bcc95681e1062e176434987b70f761b9c3789334836306c415991ad255208fc0bc8bb1032e0bb42f88593053a17543708bc48dd31e7c33546e1a06e18bc83545d58b023c7c83985c1034506c606b9343053a0acc8d692a9047e0bb40bc809311be23842c081971456081408786e90dce1b8437d878903ba075c13181b1036618c431580670d821df42ea85faa68743fc95682f301264cac372901326830c5c80f426785da065c1578266a67f10e4836533d8aae0692379c1791521106611486f308314cee18e90108f630bcc91086350da61ec499453398d364232996c4f30cf54c8611f87150d214c3e317928d8f2e40b293fc66524821a4280ac1290d2a40540b3526b81761b5a868c70f0dca07f251ac31d15d128c602c81b894570bb411f82a1032e09849908204941f155c0d149ff835a088a3bfd0d10efd094e12981608eff1dfc3d29013261d1dfe3bf8a3324fe287422e89d9145628d49358a31141e13a483a89ff05f24a32507c4e905ea0acc4ff8a0f047e065c317907520d741ac131526b93b20bd43c082b313fe283c916c23f032e18bc91682628eff11744ec8a2b146a49fc50e877f265a0a7433bc5a705ea18bc33b87ab0f5a1bec375819703fa3d6616082628eff28ac51a845d13b249fc50e8f59065a0c743bf926a9eb349fc50e8a2b146a11744ec82f505f227fc81b87a52026065c7ac926ca4d727b4935901ea66f08fc1518262a64717c42c082af26454cd63c5822503fa07142fd4f59857e3d62515c45d13b20bcc5154a2f8d320cca515d27f143a28ac34c8a33145e27fc15985930b02434476f4a2fa4fe2874515845d145d4cce27284ad0a1928be1278699146627642c98581032e28ba998c1a30ab6155c3454a2f9cee068c29385230ca23c92516c2b3066528ae515927f143a0bf434485bb145e28cc4f68a2d265f164c2c080d31ff528be9338a1c945728bc5154a2d8bc228b2517ca2f0f6e4c3e9138a0e945f11744ec809324fe287439d8a2f0d361a645188a3309ce16a421c930ea65707841004a2f8d9611744ec927f143a0bf4199932b0d0e14045179221265b0acc4ff532b88ba276493f8a1d06661be4312829d0566283c4ff823f032e))) (q (q (ReplayFast.packedGroup 6 0x2fe60aa815717f14b2625c8370a587000c06a52b182f2287a947c05501a932f627b928e985303cc0684c2598fa0e3c6384907881a102c65e417d902e22dc0be89069843137c26a84cd09b6309461484091841388e0a98e23030605dc4a54e2382a6388a957cbf5255b314c0e58c7ca5331e8c60140d9805a303406f80d917ea012c60e47ff82f21ffa916c1530f8e05dc3ed4e239c46269265ac1b1194332849168381072e32d2650cc99194a0e2c650522da45a32e2937c5290a560072916c37f19a145361c38393193143c640d817711754366017922ca1370df40d84c9180ea1642644c179119131e6304858c98db05540ab834100620072618c37d19492ff61db859097f30634017801c951715ac2c648eb950e05e44eb485da13617223d1cbfd07022fe2395c3bd03611c9e2b885e68083165c87c402d805a31f402087270cbe31a2393cc0d0e4e04fc9564727805a31f4020872b0f46054c0d8849d02aa055c3a7872700391d3e1a08343077d1c9e016872718f91cae0168c7d0e9e1caa3d1c39d18e91d3e0e281cb189200bc5fa4041805a31f463c80410e9e2fd40178c49039e0514634474f83961cae62991771919010e022804318e2122c6294041805a31f40aa815700820074393c18d031e1c9662481c518a5010663a802d18fa303426f84cd02a60d0463683fd07be20542c087990e4e1d3c1ef839301c605e4225402d981a010426f8155099a055c0168725003a0d041a18c6d18e231d41fe83df06fa23643958c79076e2fd407080f30fbd1cae1a08c6d0a6e152c26684db093a324430485c70cfe3224240846111e51c963928c7905960b740c682110a72063c020854b181a137c16984cd18ea1cac63683fd07be172c3018c85046621742f088ea8e5745249564725805a1514020854b0e4a2fd43d18c71075e1caa4d5c82102ee231241fc54522bd1e8e0aa8153091e04c461d4725831a31240c781c318a515160aa81570f450eae1108c52805b010401680ed8a961c942c6402d81da00b42a28569151631c41dd883e81db00b45fa854518da303402082dd05a631d486c80e107be0e5407683ab18e201144d585650ad62a2c6428c5304663074204822115d926ae2a589ab22aa32124d5c409229a1122076c02d17ea1514636804118ea0e5460683df01c243642a589ab01da1644545c2dd05a6055c0a985650ad608cc06a402d805a30322a2c03d006231242a28bf4907f31d45fa8389181a038460e80ed21e11cae2c787258c1232422a2c1c30a89010641f804118da00c45fa803d189207440e18c7d0a8b452c6294041981a320441f804103f2312401c92ac8083133426f83490806303464083e30a8a20fc00f82cb05ba085c020802f00722fd4392926f18d2074c0e38c7d18a615ac9578a8b06a21cac3618c31075631c463a804501c2019a618cc310692133426d929918f14abe1bd9136a4df1c94904c55b24111c966188349099a136c644848924dd01061a48c0d190220fc00f802d17ea00fc0208bf518920734634404187c615140a1813518f230ec1cc804101be1c941a8402d805a4ab60ac8c30a533120c2318a98a4df119c54c52698ad6427a41fc2cb05ba085c26f84cd190230349348401189207e441f83e118e949a616582dd042e48b60aa8157034a0634294801c907f05540ab883f10820072911c179108d1c8e28083010e45482613d81a28b5f16bc2db8540a2a313ac38850c983e208da82bc341068a0fea74dc4e725d9389e31c863f0a810aee29785230c9508161e19151077507fe10282bb03fd388e0c08df982f225026b2c31f0d4d1e260c087d68eff3ddc6a983831f35117e1ca83931ac911767bf8d4307423e42148c59907a506c60d8877f052249ba1ebc4c107ae11aa11cc421170908d611c82d104690fa6273927d21910a460d8877f08ba0a440bb8a7f07d2138c27d8b8309fa2e3427c8b870b5a024c1798df90f4a1eb43d7873f0d7605845c283c70e6a117c1f543e982ee29fc7118e270f120fa45c5478982ee4aec74d8b8c87d32e141e3809309ea16a421183e90e761e243004e2782ee12d45c3844f09ea0c6c34887b726021c42711c17720ae2e3418d9209257614549838b851716133c26887b70f721eec3de85d70d961be43a990810d721b6471186252446052c2428125170e059c2278e26a44705dc5c18a7f05e604249118161010e10041fe85c100760d940909298a44705dc5c58b850bae0c6c25f84bd09e22e1c0908b191c4e059c20e848f0b2616041578f529c4f059424b849b0cba102c7a687831ea1388e0bb8b8b170a175c18d8a7f2592488c25e84f102ba2e1c916812502ce126c057840b1c4604cc0784e239c461e0c713522382ee29fc17992c924462e1c916812502ce02bc9348151090a120c0378641253343dc5e38b18a4d304240998161010e03aa916c14b021204841338b18a447113c25192fb02ca125a904c17706361a443dc908125a22d3287ac5bb07f5415e0bb8a7f1d3737e498487a49bf313dc17981770cf237e483a92d9163137e60bb84b524922e1a5e3c1970f092a4e2278734946b175c8044959815e059a37fc5a908461bfa3abc75b0f4e4922148c77f03620a443ab8177171a2d3491387b70f721e9c840902d25a24b623abc29103621dfc0bb8b4d0ca604a43ab84fd0602) (ReplayFast.packedGroup 6 0x4d1e0158210a3670aa48d95345846e46141185343809e42f299ccd2b19723ada81ac3212069067e2dc819ea65f1784997533589e60f8433d532f816a08aa996c24901f60a0297dd2fb17014ca61758678843f087c347532582420a1a991c5bf04291a262dd8688a60316fc10952fb835a2c1a97ac03709054bb6025805302914b6609e816ea59704841249284a0ef064c83b52ad898a4bca10dc12f04354a76167929ca557012c03b5285825a4b1a937c38f1e9549b60a8814b009a01da10fc2c1043e0a4a916c7a70cf547be0aa82492069477624e814ea143032485051c5833a04741434c89835a3ac2399d31b0e6632228d9cdc70efa3a9a8c9c2c10445454e3128e9aa29b0674883514ba03201ec66651478c8a0a12658c4ff196144161aa83fe991313cc2d68c88861b0c2c18689f4a1ef0f4466650f1835a0a9475350d985ae0b2416e81f2a143031c00e4929822e0072423c84710921502492c92512521502849c5a7153541de124801ca0770a9444f4ff389fe0d5463a84809eb30d5409084b7212d3a6e0908ca49c4708cc6e1823683e741340f982e29b8b00d48e64dc380aa42f267dc24b05c533961a08343077133462938594993b0bfc64e4ccd82de406402980ce999300dc1b34cc18786464c1dc4cb9809e06e265ac2c1044932c61aa83fa994b0d5425b8486993b084c64cc26905c53226047842525d9319e2d68c66990b07bc8ee459d83de167263cc5a5087a405c6384c7589ae0fea638c5a5265931a6090848698cf023c100419f85fe067c631c1eb0425178e2f185e50a81317e2219146984f0bdc93644bf862a4b2a224c37d08910f5e25f83d697e713f497a48218632407a1b7c36f10411e8e02a8c268deb108474d4677855e19da2b0cbf30f45091e1c485608317062c12343cd867a0f322a4c33d0de900a6014854898bb0bd49944c598aa2069a1f6c31f0ef505c60a9817084e3155c1f640fd84e203f260cc55918311dbe01e876e98af0bf49554c53876a46ca628c03d21ed31367ac81fa988f141425a8516988742c41fa821098770c0409086410509144e27d851298730b44162821298631a648494c2d8a0a1a7428c4c29893e40ea261c3c709da130a612d01903613086119823700f64a1260ec2eb24950fce2e2868887db00d410681a885330fb41f984e0852f0a6415e8296837f06fc0b740fd81fa47ba60dc5570416069260cc03b238930366e18dc5038633ea02fc15502ae017a5fac55322a52fce1c7839b19311cc62eb8ac88d87014c098455f80a603521d5c17717250dbe8a68cb1070232720bec5bf014903b60098ff280bf063401a801c80bb000c83b40439902008602f8043255a0364392802d00ba017c02192ad01b21c94016805518e23074010840b18e9036663e81d11891010e0be8bf48043017c6128c7118fa010c0e8855f18920dbc392873101b23034361802100cd017e02f817d17e61c94016805b00a645546428c1d18e200b402982d300b20b7411880d908260eac074897080bf2fcc392802d02fa0b74169815301da15a42b5856500be08cc6144725806a1c925f9c17d17e62fc2601c54b18f12fce2b580ec97e3314c62481c317e9241e5f8890718052fc65f88c63038631425f8c1cb03a2311a483cbf3038a2fc241fccb907063292410cc31199105f641f8c6902fa01a441f82d3185a012c165832d187630740a981651042037463a482192820a9449f47258aae08340d2417d805a00ac60d854521b20b4c41f82cb065a055426a84cd02ae054c61c801d031e1c9441080770b1e306430486030a3242b40be8c711842241c2098ccc90430edc4104c3985a620fc165832d02a60d0c61c922d00ea06c4638836b21e131060bb881a987f05dc6444c3982a630e2616c15502ae0134016802b21b230fc392818f18da00741a1813b18820ee46164c4182a604ec03a8cb4987f0134016802b18361514169883f05960cb409d88210b212fe64078183104920860aa84d5099a055c0a980750a2a388c5fc8821003a30f60ba8824907f054c0a28c3d107e063c636914b187e428465a4c3f80e6151485e4c3982ea05fc4074bf98302388a41fc83f06ea30f441f834317f21c92410c1530fce05d44104c2d82a601dc0d88031194120fe61e883f184f41dc60cc0e7005920fe61e8c19107e01d403985450a96055c882802c907f152c09c814505ba0b4c0a991af184e01bc2a2883f0f52180c1188c45185a316462f92d918ad309e6138076983330f409c8145187e01d40aa8157077242d43c28c19187207146214c3f828a30f40aa815702a633040d88ca1216a1e146268cd1070a317261ec139028a054c03680510362319c61f8c41070a30f2633c145027201b4025804f00a2319c0348003027e133426d8ca118324b9c19a84849983054c6318c5918be0e2c0d84c6785ba0b4c2a59155235e08ec6228c67185b33046728153185a46961108413234a27c286cc20d21b130c66188cb8989f000c613c02b0059306e0aa815724dd306660c815318ba306c97d8c4d18b1306e61381c51835306626a84df099a136c0a98e73189e306497dc40b02ca03744a34cd199a2071462f4c5d98ba071466451058b1a44142df80a28e4b1c9463e52d986fe06c2626ccb9038a313296ac2dd0596055c05280a9006a084a968c1450509)) (q (ReplayFast.packedGroup 6 0x51de2ab85cea8eb47841ff547388ae451a356d0b106be1ab42ac8286a27f154c89f85cea8e315342a88282a5bf153c1b2429b862a4b7c14d546fa44e2d4aa24c3011c4e1a2a86bd44921ae038c679546d9cea3ab40e18d20a8d7140c1fd535384920b6c12593528c87120c242864306c551a604e801ca36b09248da54678aae47ea13fc76f090609fc240545b830606044ce463b8c761212958c75308d13b360bc880a925300cc4944ebd9f323f1c1c78d509d0f060c9584e678aaa0d7a664c5551991399612482889cc70ac4a2d4d13934618b44d44d0b80a2475a683c0931289326601792aa84e709cc64c4d03830226320e9cd0b03a6341c0e281d11a05074e68581d30392340a683cd070396398a685cd0b1a2607040e68d029a273af40e18d309a173a1c73381c71a1534267668d09038a07446894d099a12072c7324ecd9d2e356c0e18ecc9d5f519c7538eaf03a6343aa33d4671a46072468c54678396071c76f4459a15214bc22c54658492045c0834df98302060c6fc546380a203c2a30c52f0a4619129aec18d03264d72a2fc58906cd4d7629e852b26b951766c481f91ce9516e1548a0ca70b12c42568b86a5130c449444619850a18648a3d385228d516600780030245515e0948166a8ab0c3c8148690a7334e643dd54538bb22cc2a28c1971bf54a8e15092a2a89f1dbc507944d8c9a0ffaa25c1971d014476870856522395106410905318e14a9e31792a6a81308fc9d04b43968650245a44b438c5e2d0a361d4410d85512686b8d1e918b05fc462544782fe23229c5c0052715511609c816ea887001400180cca883005400780caa87f05fc5904683a42e283c3414d8b9afe33cc0e58d8aa2230c5434a91112511487e17784f1243d32d60d682a9196a4a22a1ec1b9197201640a3543ba0261a32a0ac6531e6d4ae6a0a92b8a87305fc5d4543782fe05d45125435a052489aa19c17f174d40ce81990dea8631604a17d2410cd150b68108226a85705d44fa5429a6c240daa13c1290d695096218905ca8470a8418c92a2a843072c75b541f862a1a52a0ec19715594eae90b8a0f0c9a314490393aa968718b45a1541ba42e283c342541984423adaa0bc2eb0cf5505617893f68c3f15cc30f50f789a243da9fac52327e94e860f082ed0d6119f6178867ca28314bc8a042558dce1ac412a81fca30f418c8c35093a1262f6455785a917dd424e9d085a521254e869d08aac87e70c0c1f9541386060b8aa08c13b02dd503e2ab85c6a81b005c00880caa817005400780cea80b167ca0254098c662faa30ec61d0c8d501e18185c527824122a02d3c10d094f7ea0293df1641501615682a316a9500e11f8262a8030c8429985390bce4e6a9ffc5330a72179a9fec015000e02929fdc69f25654fe65b993f7847e087a830d06124e54fd629285eea7e7034c7995079822641e29a5d34b160a4fc62eb8af8a69717649a553ef805602929f6c31f27d70bec19853e98b761a0a9f3c43108294f9616493b28c5718ac318852084cb044c3198264a7c715a42a053e1889e11aa9efc2a716254f1630c82bb0ca1444e18f8c308c4318849e2445388aa114c12646b5862a444c913410b8216043c35a485d8aa621729eec21127b7155c9e953d983d6412c9ebc21327ab00d462c53d3805e069a115c7a52089089e11582bf044d4f462a6858d0a5e191a9e7c55104294f362b58dc2a797148c32353c9a4ba489a86dc03d21b54f1e36686fb04c14f16003824ca78715343235079a0f20992953c4f7254d4f0610b8213277f00d48ea53bd802e002405253bb836e1a9a9dac64102424ed49d653b9863a30c29dbc30f20391c9e2cb8726a76b1c9414353b3846e08cc02a9102a763194c7b253af8032002c05153ad86021904280868aa75713fc20184d709114ea6898802f05014e9e32293a58a5e16329d1c2f921fd4e862d68bd6a73f15442a68286a73b0d5484b473397361ccc5c9539b8322063c11953998f1617ea898c281270a0692101d13104054e5e02591028e5b19c439653958bae10c4836539389fe0d5424053918a5a17229c7d38d00b208c26dacd990cb636d267dc66f19f54e3611b81bd04614e2e00180ce8b2b18642ca8644a713486424948f591ea23e400e51f3a70a47cc14053878f4a492a9c2c2810ab60a1220cc319016a178421283c708314c4617a924a836f140c2dd868a836b06dc0da9310a7070c649bf421f8622404c381821f0e1d00a61ee8028a7030c64114c5d90451319e27f83fa98bb0bd462e913118cd4d669ac81faa6ff497c550537d889e128c0948496a6f71aec3de51b3863e404268ac1ad236534460e78eae9a07344468181cf1a294dc626c84cb09054b169b88e77258a348a9b8d3710396074473053798b0e183a9bbc42524c14d660ca9358a6eb012c0278230a03f0c4480f53739a563adc0e18e80a6e334140e28d0ea6df0d9c8f1803704214db629885370bcd4dae17f819d268d4da618f832ea6cf175c5cd5327862a4c9a9b2c3811a8905f60be8210a6c705bc0299018a6c348a43d2532f86324cba9afcbf718d6074c63f535d8c8a0a0a9adc23d0d614d660848280a6af012c88c5355888615fc2ff535388b213829a8c3190d214d3e2b3934d8caa149c2c6534b8bc22f8a9a4d3490d294cbe2f0932f20421a529a4c5e11735) (ReplayFast.packedGroup 6 0xa1403094c905be0b8416a85650ae2387a012c3ad091600941d693e3039631fa012c02506a24f8c639435186a20eb60128c7286a3111c63f8bf7075a0d0c608866f031a30242ad865919c633a41a885430ae64c7a2adc3430ce2137417084d30996063466a85570c3e33621d6cc0109a60b541d6813b2839111e1a1844718223004338866f099613640c6874d29c225b46538cdf07ba15bc2a0855b19c227b4669848108c2334c26984cb0a2a142c5e849ed89a60b545d7496d9802134c16a896d195227b45d7c3ad231630924f6c18d0cde19c41a1856f0a82156c61a496da12a111c1ee834318223004338866f031a321c2b785410ab625b463289ed0cb231824f6cc65099613641d68141185e12245d7496d8392322c635865929c91d365fb8c01088e30444b6855b0bea174c2cf84cb09b231bc3078c8b07ba2ecc1d6874d18f525b601784470bea174c2cf8c1105aa06342bb81a518de183c83483dd15e617845e6474d890211845e94173805e174c60082df09a60b548eb92ab00ee316c611823b009a0884571896d02e602cc4f64447804a111c65945438ce219b4a3b4447a9ba333a012cc77004a19bc82f8c8e804b321c6088c6f0812009464f8c8306a319c4336940e804b30446378c170be2328c3098c6f0e4a00941ef8c0e804b31bc2048c110aae31fc2a1836918022eb41de8025005e0d440d3908b088d00963928025181d111e2048c0105aa19b43a684470a1240443514ca3982231bc3078c178aa21024338866d182e171c6418c9f87ba17d45e64c178aa23004338866f031a17c464d83dd07be320c3928c1699372f345d688ef0b0e1502619ccdd23463cb260bc609182d103e20787349813156c6044279807209e2604c66f0cda47a46044c138bc217645dc4c09a6e21912600cc09180231cc5fb838918ed304626e84cb07fa1c941fd4bfba9b22ffc1c08bfa981330040178c0918b2436c60894cf1975304660490db005e316460094cf182130266048069180230cca678c1305aa302402584d3009a05cc33782cd0cda0b6c63f814502821544196828529a61912619c37b059a0b6c8f08121193631dc1c28c7b028a30ca64dcc0118e530ce89d8284981300bc6008c09068214a429881a706f60b3416d8c13299e538c89b8cbb1823329c1be8cca98130b3416d8c09193653a486d4c0986f600bc03b8c09002a300416682db031a304c0a0814518224bdc8f981a098233004609814118ee30441be8c72982330440ac8c32981300bc16d84d9031a00746048c9b86f600bc03b8c0105be0b34609876f216249dc2c98c9b193e32cc1c58cca993f0e741c28cba993732dca668cd29827304c64d8cb706fa331a64dc39106fe32ca609cc9b193e0e146514c09827605040834c0186f630046558c09182642dca6a9189195942de1bd8c011956302460993e3068619c426e82e1059a134c26582db09b206342ae90db21d215dc30f812129d2121419a90b7073a539c63054e9a276538aa73c1c918ee31ac1ce94e5828a31ea609cd0b27c6329c3b7855d21b643a48588121013e304a655d4df18020e8465584d306860634265867109ba0b842ae861f199d32ae3378cab195930260c68c0117f615742698343099619c426e82e10c3e3022600d4df07360dec1c9918f1801538e0a092d0a9c3537460454df98fe4f8e0c6855127c515de338866f068615daa6ec66f195715cc3274c35995619646514c13986a056460953e38ce219bc1a193e2a9b7175c57454d9871e0e6c64d54d7859a0b54336832d0d415356a6a8ca30726331aa6ac397073a327aa69c4b529a337e4a1b894b02ee269264bcc9719b1533ea6783870726326aa67ccb30702327aa66c387198d532e2b685eea99319c4337818d068215742a04c978cbe325a602ccbb194e0e0c60254bd85fa52f28ebc04f23ad531ea6389cf0b5a26eaa63c5a90b4e26f2a0ec16f03614efe2828f4f863e05ba75fc27b277d3a260e08eb69cd339cc7a78e1184be3842699c7b70f4e32f268bd41d168d34367348d0d1a66070468b4e699d1207340e38e689d133a240e18ebea98b13fc24054c3809e427aa60c09f042952fe17e8684a97b1a6c34345d585661752994c797265152ee17e86990d1152e62b48370a96f0ab4a2a54b58b8218f434554b38a1252c635383f28e2b078438a882091bf49cc31a88dea95f0c6c0b3548ba9160e6c1c78eeaa3e306ec0dc852323e152b60d081a30006148c85e54578626515a942c1192509497e18c925e988f13e462354ab8a9a2a2aa54c2dd0086167c165821698434e6c6104c4d85da313291cc31524714c8618a9320a4c70c6c93154a7862a2b0aa52cd3b0726356aa51c28321a60a02a50d22714193b360c18ecca93f129424f88dca45b0bac916549d801a000c055549b9a3e070c7555499835a3ad2a4bcd1b1d52071c76b549588fa319aa49c55906cd524607280dd19f9036e6ab80db1bc5523e19182e2a91b003400180a28aef15dc2a04cc987ee3322a45cef107063bea691cd231a360e0468e548986021a2aa43c5ad1b5151ee0c6947aa29b0bfc109914d042d521625b83c09c3f4b141398c7f17ee072e0e58c549b4f387c0ac8da6a907001c124811b226146d622a91b4a9031154098547f87363dd2a3ec5bd275951ee0c88212a8f33b7469081cd1ce9)))) (q (q (q (ReplayFast.packedGroup 6 0xf8c79686810086138260ac66d07ba0f7c7968c150d0240fa657c3d5001600640558caf041a0f747964caf913e0aa47a84cad8cda14c429d83410caa128c66b8f87207e140c34088f91e5a0f747e74c37986e14c429d865509463fda61bc89f0a6214ec09b81430caa3d9472f82a7025223249b4882490ff18b443f4c0b88420fa2490ccad207e24841a08caf02a60d1c3ee848119b6118440f8179123124861a08cad207e32bc1a18cc505960b4c0a98921186e05040a18c0b065e0e0c02484b9036130de1a08caf05960b640a98347050a30dc24482b308ce23040bb881e924332b481f82cb0d0e0d046578347196630dc2448467124221fe317887e99670d046578343198a0b4c00d800b028204dc0918c0b096e0e0ca0e4cad8a6214ec3278cf099570d141a38ceb19da138261eccab030230f2655c7eb02f21f1a653c3e308ce058247ed0c30a191b4e21088ba89871b4c261485b868a0d0487a47dd8fba0d0c1a083bb00ea329c28d869d10b613e447e86970af625b418782b10d221ee435b8669094605fc3f2496d91aa2304929889290b7329c3ee851b0d2e1a741a183410776442c42d896d101e32a61758ca3856251524b6c8fd194e146c88588f30c12300434e8013003225b40668c6b117622cc3ed84250166378a4b6c7dd11bb0d0c1a0896c90b72354418817b00ea1fd23eecc2f194630bc27c88dd09fa23a431682f709c6329c28d869d0cf21f740d887a511b64874809925f10b530fe27e866d068a0d1c61f4ca791fa327e29485310b1930fe0a98c3e91fb23f464f834306820ee489684fd185e328e88581b091fb327c617851b0d2e339445688e90fba06c4885921d09f2236c42d88dd24be414c60e47dd985e1f740bf88ac9083210447e85ad109521062d285a71081327e61785370a520d0c29d83410772146c34d869d11d223940d8910b09f213ec46e864511b2171c31685a51e55325e11f9426991718cc7154c7b9dfa39c40fc8d8498c30c748794c2f98f60dec6178c1f18c131ee6178391072e0dfc1bd85310a520d0c2c88f9a98d705fc0bb87c698cb3bec1cb8eea98c30d0c1a08c5b1ed60e747b34c5b87160e147bb4c3f8a0a1382615c1f9185530d6459834b1181104e209890e986738a46d64c2398463be2617c37b0a6214a41a18c2f186616447d34c33868630bc1a08f6907263e62617c37b0a6214a42c88341184530ae1f188409847308c7ba83811f8d308e1c3837d1f01307e29885290b21305e1b588ba911b2484319888c98230dac4854c0f8a6e14c4294853b124a23e42d2893098130c8480c4c0189f6415a5ffc5310a52162a5fcc39b26c92f46809925e975f13dc9708cbc975b0c840b749eda4be242a4b6c075077523ce298853b0c9d1d36288850f207d19c621788ee8cb318b4479461f8c3e23bc21c890e8c3f108421688fc8053102401440ed81da033a1a9c46706a5165e291852d0b9515dea458d228aeb0bd42d384e90cf515b624192cf0909157621c842d1759156e858809f0edd150e219843f084e2f3226cc4331d0d132e26584d90a860e7472581651bb5150e72481651bb113661c283871bc9132e26581651bc2377c1c58dd689973944723838b1c9d111e843850c875b13e428a435186660cb417e869e85b73c1c0e78eda809330fc5fc402986fa012401442478b2e443c2e341cb8b0216145e1417389fa52f2012cc77004a436c16682db0396091c0b9913b08fa4b420b9c173004a53241a883ad0aea31540e48c6a875b05cc64b8351848e072c012855d0996136419a854285c30ea48c74247804a15740e590eb18f600942ae81730cde19b43228659191505ce0e5802502e60ed463f417382e6009486d876f216247841238121059a0b6c1428c7f0b2616fc6194247804a478485881cb0aba136419a8279028a45ca0e5c1cb048e072c639802521b60d440c6855d0aee15ec1704351839653845ff4247a9be31ca0e5c02503960eb4a6441cb82e60094a6481cb17ee320c63f87250aca303c1238c8683972fdc2bd802505c2436a0b9c1cb17ee0094a6481730ada323a0b9c0250ede167c16f82cd042e0d44223860f02e6187c2ad86711382037460f4671980201d45dc461f804a436c01e834105b613640c6861e82e700943b7859f05be0b3410b867102e632fa338c0250ede0ea4685809f216105ce2cf80250ede0b7c166821702e60ea4639461f8096039c03d9103216a086c494810682e700943b790b1013e342c0b94351804a1dbc2cf82df059a085c0e594c91802134c16a85650ad608cc5fb83b506a2314a2adc40b081230aa1a8c09f01320d420e5c1cb00c2167c01294c90ab6537c33883c10c3d19c62b38c8e8ab7072c030859f0af6156c30fc0250aba137426584d921624784200935f1d7e09e48b9455b8af6072c030802521b615740c683c10aee0b822a1c27909090b8603082df05c20b5470f935e888f17e42fa8cde839700940e583b105be0184a6490db05c20b549af8e1f075b15d464741cb80c2167c01290db0aba0b7c26e82e1059a0b5416d818d21624784a4a847b050a072c9f185771c3d072e01284dd0b3e42c43b784cb0802026404f94c91802072c1d6856b0c1e31cc64384090bea2ee21d6c2df09a60b541198351999a06c20e5c2cd004a478423d90db05b613742cf90b1292a) (ReplayFast.packedGroup 6 0x2022446c8cf02ee20b243fd00b2002196c7b2484f90fe2232420c5370a52172427d8fdd107f210449b884f0b5224020a1c143091115862b0883e921706040c187da91f30094109445f86860d047bf8fa507023f6a22ec45f08b923d68c28c60907f20fc94c48e397f63012464c02505be0b3410948b38a6e14a41a28341275e0ff41ff85030b911f1e0bc87c6913f0bac638474f9a121d3ca4f488582f220b2423cc1711591f1e0c087c68eff0d0c1a088470efe0e041c78d38908f0d0c1a08f6717f23e6a3f5c07501e11b4e286925b0ee51956489842f0fe9119e1a08347077f13fc24441239176109c21788ad0fb62374333849d096e235446082a90c5a4a32022c6d31165008e01180451191008e0118931061e048c9274337a0261a42011c865110a19541878123004613c4981412390ca221419280230a6214ec312833712620c041df864f0d4e1a1c26281231c610efe19b893110ca2214005801b0032004c19294470fd6199c47a84f508ce0ba41df83010c4a008c29b85310a5214ec1a0830f0c9e1a443db86cb02c2021c04988470b7a51f4a4482171e5a246425d84c505a242f4653807525b2525a1dfc32500910cde19283430682227c4718337077e01d46084337896e0cda471c89f11c630bc0118343068215dc0a28141207637f244fc325182214c4294862d1232119c25b859090cb0b94a5b485b89e218cc81e4849860616f434246678a06216a32ac919024230da233cc2f11ba238a19bc62d123106a69ad87b6808b011432a8467066e06a429d85290a6214dc49280230b1a160470341a98a5214c4009800b027e069c84f858d2589011632a8343068206a409f8143008906a60d48337110a008c3338e0b0f8314a429d86470c961404360c6990b7a3fea0d4c467066e06a2333c341068e189431786331262305448c41a98a52002c0d4884910ca22142988013213e065c73081ad113d195632a8931145e14ec29485310a6e24942338865066e17a42ec88851dc60a8c44f4655866e221427b846710ca41d43d2901313d9119e2338337110a008c32a89310c5e41143d586fb2566099c424465588ce499a2eac5bd18c5119e2948337110a008c29b85310a76227c11f82a10ca24a9c4988699124a16342c08f24879707846134337802614c499d909f10ca0acc29d889f035a19441548ec2837f1a7c19840678d321c8a022cc2f0776238a011c343068206fc24e8023053a0514479804511c612dc48c844f066e019c7b8849308ce1d64333433786860d042bd83bc80cf17540df88f90092008c0a288f3121614c400990bd113e03c403380c5080e21940d68eca80cf06fc011814511e6011447184b71232113c14e815d093a0d0477a873508ce199a022c5310a520d0c1a0837b0b0a16446b18f8f07063ee2011c5d511920ac408488f90a6214a41a183410046051c03a88e30b2216147a08f3906fa3d2a011c1bf11f2057406b849d0f8214c41a183370a760d04092813b0caa3d1469a8f3d07060114011806711c61b0425b89191216043422786ab092e0f2c3ae4c3786820d1c3208c158a021222608d4470fd511de316847691f31fac2ea9446904b1a9ca0a45d58baa23e429880130a76227c32890bd05522094761933b035a219247cc9310a6214a429d82b3110a191c31786511e6917562ea8531002614ec9dc8865113e427c32894988bab50542ea869e904b24c4294853b110a191c31782a31ec5175608481bf0a7614a42988537124a17543f588f9113e304448c8113110a05d4808831f104930461a08347096e4eb4280848911c62214312857f054612fa47cd41505fa04241a083470d0219fc2448919022622141598285059e0d422eac5d511f214ec29485310a6e24940df849d0212304448c8113110a0acc99d88650bd2176460a8075028e208422781252609305629d85290a6214dc492834111c6162c1a5857f1f15304629d85290a6214dc49281bf096e238c2c5864f086a15fc7ec45d58baa24c429d85290a6214dc49281bf02120d0c607884905e630544428113123212dc471858b0afe193c6088fb8982b303c42482fd05664cec51688650632078460a859f0cfe0a1c1428195047a434260ac345068251aa607c3450682171404f907c8bab04243398c0f0baa2464089888505660be4339853b18291756294853b06820d1c27f84890baa191a607c6730a7614a42988537124a06fc47c85c7181e30dc48c84b70b16238c2bf84351fa530de339853b0212116c089888505660be460ad011059e451a23bc2eb208506fe61788e308ee23743f581090a5214ec1a09447056606fc4424477821211dc60a41bf8226246424381bf0c8d305661788e3288e054403a87ea88ef30bc47181090a62004c005853b00320f6c44f8655217a0aa47618159035a3664432919901450f6e03a8150837f0d041a385010905048e091866d113e14c41a2853b06820d1c2808481024211dc0a18655110a0a8c64a41238036002c48c8123060230dc00d800b024624646568137028619b444f8531068a14ec1a38655037e0f6c47c850309c2054c6228129104906fe298801306823cf4722828d02523b140df882487b72464227889f0a7614c432a84f1068a305416782d926a605bc34088251e5a4df41ed875c982b0c043368345068e43ec6578c151b56)) (q (ReplayFast.packedGroup 6 0x13fc2cf84130fea1f843f28cbd084e42142554413985e006c01180130032110416a8d6d019e033418e941085ab0d0c1a0877f0c122402169c0a7297623a402485310a520d0c29d81b1063e404446d88770c9e191c3178fc31fca102480340a78036008c0538931014e14c429485910a6e14a4169845d0b950b4e78482d5014e01242cf84130b9e0b4c3bf8c2f0a52002c0d285f393da39ca2e7c6990c15104e16a845d107d0b560538c1e85a720f446c85a911c9029e294800b05a619542e782d31e0e0b4c0248f0b0cb20d0c1a085cf077a0b5416985f3109607e46c38ef7014e104c6e446598a6e14a416a85cb05a63c222e7c2d5193d14fe0fc8f0885ab14fc22e800b003202ac16a88dc8a7f14fc34c82d31e2114fe005801901560b4c29f845d23fa39cc29b85290b9e0d047848d8718563bb229fc2d317f6002c00c80ab21ad0b561db80f285a7006c01182d305aa1f8421d88ee85a7006c011861f05a611741db867101e5117602485370a52184c30786990b9d0b4e1bd801b00460d0c005834100320ee416982fd0c3e117434c80ab01de004c00c923506620c7c06a42d38a6e14a42e7834106860ee41bd801b0046012422e89251e2a0b4c78b84091df1117630f85f10a7e14dc294853b05aa326c21d87e085ab108421787de85a7244c47785ad1089006e29b85290fba006c34e869b0a22143c16985c9180220fc6408c83207d0b4e16982fb00921f7400d850f0a221a74298801908ba167c021903f05aa535c32c93bf199a47ac83446598fba1cac0a286588e5712e43ee46598a6214a41a183410b16238c0d8445d984e300496a8659207d0b4e17d87dd0036143c288869b0d3a14dc2948c27013e171c32c874d02a60b4c22e832c8cb30b7c47c445d80360ca434e869b0a6e14a43ee85110a1e309c04f85c700920d0c1a0845d119241a428e874d15161e8c1b7872a88bb1f74009801901aa196200dc7dd0026006422e801b25664fb406a83330cb30514078401b803613f427c85290a761914024834309f614dc00583410032173c0558611107e21047de8db920063e4c802840907be1964489445d803613ec00c800b014a13f429480490a6e11742e7861110fd117629880130a76006495980cf1ada194422f87e08037006c22e8c3f002604c4298853b0c9e499c40a445d88ba30b449b891310361f7497f84b5120924de298853b0c9e117e02483431fce40242048fc488bb1f7429885290a7612d425c864f0c8a162c22f850508ba06c2490c09f07f921fe298853b0c9e14dc29485c9180220fc796485f8bb2175c42f4815802614c484f801901aa01241a190091f8a397c6f991a51da92016a4d8e728f97414c98d445f924232aa22ec34108b9012602480230fba4db42988529068a14ec1a087cb09f6300433383fd0b7e181430193af186a12d425c86450c9e06c422ec45f08ba051443f44678c8e119a3e5c81526da0124011869d0a6e14c400580190f96201449b80aa900b4db402480230d3a0ccc3ee814501e51f2e40a87cb0fbe006400580a526da0124011869d0fba0ccc0a290d68f974db40248023102a1a7429b8531126e01240118c1109f2201440a85370a52002c00c80ab0b9e2ff49b6804900461a743ee85290a760ccc0a2864521ae1fd43e587e5012616b43168db697fb4db402480230d3a1f74298852901e62ff430a4c11900a4db40248023102a1a743ee849d0a6e14c4294800b003230b42f7923525660ccc17c80ab0b9e0a7430a8c1117fa03ca608c013003203346b687f5261e1f4249bd2b30bdd20169b680490046205434e85370a620bf44024815902a012401187dd0a620d0c29d8341096a12e43278937115a305c7b848159822205461a804900461f7425c81b10a6214a41a183410b220dbc788874d299e332a40acc11186a012401187dd0972205261ac049004614dc298921d0bdd207e1748177103e492c4184c27802600b481f82cd05be009410848158362310420f81771029305675381c51dbd30460248023181305fc6358c3f0fba12743fa84b50fca1f543168c05854e49e25fdc019001602943fa87df0a6e14a43e585cf0126521a024c5310a76193c0248f0e97f306c461785310a52002c0d385911ce61dfc4f6c14505b524de61a88ac8ce3002c00c80aa8093012429b85310ce224dc2f78931018a1faa49bc937084205e440d4937809205e440a4931926223bc21988da9263108421388d8924b127446e4671809219c43ef84210fc119c6024843b0ce12466167901092033dfc7d283831ab1201691a85ee8247065c6bd4049a6da2014303804902460d041ff80490a52002c4808e73034a069c04f87c72366242a480cf070026071475591771e1d20160248f108247048c9b64655834a39ca091c6051e2101269b683450682199c09183fb18ce0ffc32a84c502f2021c28485370a6217bc402804911ab03146044805863a4cec4498831103e2014830921e9127031480c46558caa174c0c087e524922026a1d87a482474db4302859f0cce174c40488d5197a06043d2901302461a4c18a87d482474db43028809030614dc29885ef018a0c840b580f11202048c449490182720cca46ac5370a62004c0c1818111aa1fd418f83310bde0b24062938c90134db42cf8667101205e44184809997a05e43d29013244e) (ReplayFast.packedGroup 6 0x45e241fc83d20de26c241ec441087e109c4e04831a98e256c4b185a512c920b624582d2903f11142178a44846f08dc9cd874e9037003400180a4902b0c7c546480f82520a8c189902e880f003400184068fff0dac91947f589de1c423f2c3210ef5106e215836b08351f867028df5091e38023efc07501e51f7619080c502d51f6e3199302880f141410d80c102d9082e20384090e221edc346404183d608c482580410421081e103820b05c51f56039806d0039002e03d803300151f463b7946707fd1f1e02b837281b7524406d47c187fe314473947a389f614622ccc03719920d9c2ac868a80ff166403f83d28017002c80d477f801651223bcc00b20ed1db600589288437002c10d474f801642820f9c00b03e51d3600590d88e93002c610473d80164c7a2f1c00b0bc51cae005909c8b5f002c2d747158016389a337c00b25ed199e00591008cb3002c87c45418016432a206c00b0a810076005801c881710346f3840b1f551036204840d1bb1195634f94148c3f48740d8460b889e172e27788de8b1700c41b0455797a21e922a1c4b50f4100a60148c728a6f18242e443ab875614dc2a143ab875631fa2a1c0250a77312c0e28c548a6f0eac0128c7f189607445fb9183191d00a662a8c771906321c0148c6e8a6300946254529804a315462581c317ed0eae1d58c8e88bf304ca6d8ae2875719bc2b3864e808b0114475817713c10dbe005809728d10d0e6968d31070e34ba020c00b0aae010202fc00b00be00b21a0c5430aba2eca155c3d5086610842ae8bb88287050c1558da507ba366a155c3e107c63dd20a1cfc91b5e0f7c7c140499d0e0eac51d404582f2060c4eb402385ca0aaa005c00b009201144858022808b0114604804982861f7425a85370a62172c294858b008a002c22f81b1111a31042eb93b708521edc3d3881f0cda1f74024834306823f8c1b7874c88bf14c429d864f0016012490e8c3f0d42402442f845f121d050e0a180448b97172c01185310a76193c022830f0fba12d434887b70f4e182c6208905187e4924489460b8fba12d402280490686117c34b881f02a61d346678ce70812330a2e5c183008914de022872b0287060c01140458a6e050c46e800b0a6e22ec39580230a6214ec24e84b70c9e23041a38045085a117c46786670d4514de00588ad185e127429b8023096a230422785cb101e4c1c3dc9081108e124a2e5c00b0a6e008c298853b0c9e050c0248343243a216445d88470bc23efa29bc00b115a14c41a1853b0c9e22ec42384271f45103e3aa873c868f113c272850d0ee2404c3ac868d081e124a0a1c00b0fb6242c0ba8023101e1f7461f84b512d9029e31684ef2605006e391947d0d4d00661908748802710fc47e88208017172c00d80230286002c442860b0caa0124009801901aa17646e5400b814e002c29b81430036008c9f6869f181e187c1a387710b1d0d1e0a1860b20260d1a32ac01b004605e430580af0286195441685d90cb119c617b81608cb30124298853b0ca23cc232ac0a705f6002c18f91ab065a04e4078460b82860124298852910d2217c479858d0b023fe21a3c821068d17ce3de87410b1f129c2864347a4be243a005c00b014e012429883470a62004c84f400b91e6002a16acdd128323cca169c31d20d1002e00d802305a6050c2988529001640440d3858d1d6a39fc0e28f248287029c00d80230a6214ec2c781430ca20b5418f90110f823cd40c087f50c5e1f422e7ceb504423cc216ac14305a9172e05380490a62004c18e90bd20d1050e05380490a62050c1a3c31d03d6388a0a1c01b004614c429d80a705f619442c785290026002c1a08347213e172c18f832d2022069c3e085cf098a3cd442781430901173e2988529068205bca2292d9026a237424385910e9d172e00d80230a6214ec32880490ffe05e440d85e11e61163e0538699109228b43e04537803613ac01144ab91fa489a233c31f06a111763bc8413982a0704688434586321c5216ac01b18790b4e18f87c6834b41d4253927c814f14a41a1800b0a760d0405382d305aa01d41dd84b7068a52ec32281a508260be448c90fa882714c429d864f0a5214ec322884f1e690d16169834106860b5403a8c9f07790b5605388b30036008c0248341014e4ebc1ff859f068a0ff426282d3219a52ec29880190f8e0c7c666816f05aa388c86b82c902720cb216ac7f50fca43743ea42d385a60b54472801b00460124298853b11b610b42eb864f1fc10b56169841317fe0b543bf441385a630bc2988529001606942c782d50be50b6e16d8e7285ab006c0118427087e243a169c04905a6307c30742d388260b4c617801b0046029ca5d82d5084e119c22e891288cf006c011834506820ff4262817901e6206c09d8f4e88bb167c00d8023197a1ebc35d82d305aa109c043801b004613a41698c2f014e52ec294853b108a0bd40b081790212206c18f901108ce12ea16ac4130b3e0b4c617849d0036008c05394bb05aa117407384ab09d249f465e44ab893a01242988013122613ac28687712026497c4378179046a20c409d876c88bb104c1698c2f093a006c01180a729760d141a083fd098a138c28687710ee6404c3d38cbd1226497c437831d2676224c5fc441385a6006c01180a72976002c1a283410032028c1fe83ff098a))) (q (q (ReplayFast.packedGroup 6 0x8ec0c7818d258a01d43fb88cb1152160c42f47c38a6614ac0c7818d0f8616343e6832908b91f363368021804200a23e1c5330a56063c29e818d0ca216347528ed5038a400211dc01104761f5c3c4c2e90fa617a615394548477004441b87c3047605e43f3423b8d36216400888370f860bf43368533032214f40c9865119de0b8c18e940d0f9a08743f785390a6617642f48dbd1bde05640b28e2f0a3604dc72d41858b7a51ea008c0110476231406b81850f11175618185d48ff7063c0c68d7b1afe07046c044db89e2044c3ed401189fa004434b823b09b6213a11dc8350322063417e8211005100469ff8011002e035c42180cd031e06443fd823b063a213a3fdc843109e315c2cf882902ea1fec40b83192729210e41a80d70cda06440c9815310ee210c17181691ad9210e06b8505002e0b14a008ccc906f054c336887e906b035c004801701462214052483389fa442a403d3990f3d132ea3d8c030995200604588448b9f064c0c685ce8fef0ac43f8c30f0dc31a4418782e92051192e27c85ed896a442a2e7c28102424d7229bc3ad09f24892294c7a7252508861108eaa81db063c0c883210f9100a607682b30a7a14cc328802904530aa47734029845200a21a2c18f031a3a047448ee8845308a429e85330ca20cde0c68e7e845314f429986510452070c0e08f370a6614ac0c7818d0652117468c858d0b220edc34e8edb1dba142c44d42298a7a14cc328818f1d6903b6014831d063e03b43fb8801100e1fec0c7818d035a065c73040ed81da00a418e8307045220cc428885305da08fc0cb82a104c60cdc37b4229845200a418e831f060e0d1429e85330ca214e400880170bde035429488950bc202ec6f64529847e4e8412a8842868b21c443d82558bc202ec37042298f6e00a4183869081db00a418e830701da20d441b92a3106503b6312834502e600a418e831f058a08a4345850101da14a2114c3450a7a00a429986510b3e18940b9831d063e0b1429482290d0e1404076c0ed02f22002076c2ed0c662184076889684530c7418385390a661a64194910d04522284438885310420bb40f082550f6d08a691387bb0de214dc0c78851110e07842e782288a6f0a8c77345299136218c26f8880868b00a418e884b0a520d142cf864b1a66489a1a2c53d0a66194418e853711260d142d38f2c868b222c452886b05da08fc1a24537863e0c7429485370bda05e4446464b8c5e21c22f6c5390a661a742f786108a7711d41f745378c5e2002294c88b114a21ac26fc2ed01db0784990402989be03b4299852b0b2216343368539031e063462585291926457c1d786070a6e00a226fc0ed0997063c0c6853b18fd03b607682fd09960acc19644cb81da002400b80110322064c17e82e3005a02aca5d84cd0086167c34584df0a6614ac29e864b099617b41aa946a899703b40048017002206440c982fd05c600b405580430b3e315c45681530996488c3fb44cb831e06345f8818d00860bf419684cd0b3e1a2c295853d0c96004401684df09aa054c29980e728d60d5489d8c25215204e42658785032e200226dc5050a3103b642680ed06565052076c84d0fe203b42cf852b00120644008853d0326005c17184db099a137c01688ad01560fec159813f0c8e051403a917306c92136196887905f220d442690450f4a404c913883690f31fc419682f901da063c29e818d08ba4f0c43c888b032e0abc7364879831a063c22e853322be14ac2c8859f0012005c2d688b310f20ffc03a80a2916706340c7845d0a6614ac2c88009002e01d4051862f1075211e299852b0b1920ee6c881f91cf91fc641d87f0908b063c0c68d7f19e6070c6bd483b8322064c41d82e3031a063c5f8483b86560be40c7853d031a11749e1818d031e1f3c22e85330a5616442c68781100a22342858845096e20ec4234845831a51e241dc62f108903b6021904d01da1fc419585390a56063c0c6845d0a6e34323f8c18f031a4dca3e7ce7d1d66070c69347c9818a08c2076c043209a03b417c85330a5622cc19587c91922010c82682f901da22cc19587c90f9e1fc4426852b0a7a191c3178075107616147ff4875831a3a023e7c2f9065601d40a288750b0a146c44084b11fd91f263e787c88fe30634a2547cf8f9e14ac29e818d0c8e065c3f88ea2916722cc3e782af066614e4295818f031a117429b8ee09167063c0c6845d0a6614ac64845c99cda34640e18ea681db002400b80d7014603b46c680e31e1103b6004801701ae028c29c852b0b9222cc0718009002e035c0518d6d0a7214ac07685c8916f22dc75540ed8a7214cc295853d002e03b40c78eab031a39cc0c882330c0622de0e28f069167035c29c85330a56063c0c8853d002e35b4459823301d922ce3028d94915b00240088017014600b2010c19103260beca3d802105c5224e443862f12652236440862f12591fc63f8862f0f9d22162e2830328f521fe18f82fd209921f676689aa82fb0bec0048191031a005c0be947a90ef14140088017226605bc19080ce909f035c427817f101521be27d928a90d3049435a482982ea20a242fc8cb116e4ffc2eb84291fa92166004801701460fcc9de451389fa144c2dd92f288f311e471a8e90909f05dc0ba87d6909720d4317884c908f222c319891c908b18b443e48418ad2) (ReplayFast.packedGroup 6 0x20342828649117e487442b833f067a13c43b688d310f2233491e88208edb1cf440685050c921dfc45f47458c5a49243d58755094611a239bc6250cf6167c7f9466f8e7a1d14400866f105e4efc28281250c92247c27887370e7a20bc28288608e6f1d14400866f0e7a21ac47f8935087a1cda337c2f70eda19ba239c4f708e519be42a85050c924efc09284f710c223c4337891b10d71a743e1486186764be424e84990b061d6a42ac4f70e7a0cfc19e8847103a492439a87a4908f1cf419f833d0966146c34e88190e2620ac3de902690731a749f548018e8a234c45c8339067e0cf427b87350e7220e44588425100120e627b873d101a141427d85150c92127423988be8ff30cec19e85d727cd19be19c833d087a19ba3a2c7450ff222e2400c08d07cd1fe63a2833b067a1fe446685d7086210543fec6b90f76409a3fcc73d10f220323a2c73d102a20643a292d729761fe4409840d27721ff23a2c8150e7a20644158431102a1cf44158c570b3e0cec19e85d7082a1d0c3c385fc8e6f0ce419d833d0e6e234c45888b90e8a233239bc33f06760cf4400883911fe23ec2eb841509ee1cda41cc33906760cf441c83ed015e13d404683e70e721d0c20b483986720cec19e882f10561d1627985a50bae0f943a2841490030ce419e891111da19bc486473d8e7a0cec19e87c30d361a5c0bb88cd1172175c92b87b90f76420435c87fb02ca10723fdc33f0676126a3ebc7b70d211cf639e833f067a13dc3eac7110f6e4c1a3cfc76d18e2246a3c4c8f10eff0bdc3b6c33f067a13bc3b1c735270d1cf639e89108e9f04240a8473d8972146c98387bb0d721d3c3f980750e7a02bc078473d8a364c1c3dd86b906760cf420e85d7126a1a7439e474f86760cf4059841702f610c4469869d12691cf60bb88d28e5748f480e471587a205f2337c5a5175d173e19c833f0c5a13bc8778c1c8a83173c2a045e38926173e84087b9260d11ce19c833f067a18b491d876288df11bc25e84728b5f16bc05a80b1148916be57d80b313ed160e19e833f0e21150625e84928a7b17fc82c879e8a7313f434544d989b206c2299c1c11d5514ae1738326899713a49e444198b7e41ea206c1e10831071e6b48f61038e3b4a203c09f2559002e80e843120b50026004800a86df0024203434580121f5219bc00906dd0b36004877e843700243b641938012086a0c8c0090e9d063e004873c831b00242f14185801231b20bec0090e5505a600485ae81db002438a4029801219ba010c0090a810076004840c802f002400e4011933e05dc4a240098fee063c0c6816908ba0d1429c852b0012005c008802910ee51ec04f81850c12171a008c011002e002406b818f031a05a422e83450a6614ac29e819305020a0c08481210c4a19142c686990d2e22f407688752605005e004818f031a05a422e85330a560b1416680210b2201d443082a9111d00464398009031e06340b4845d0a6614ac2c88075055e2182004c18f031a05a422e85330a56002400880170fad00460b48009031e063422e85330a56004400bc17d0b1900460b480090022005c17f85ce802f00444688169031e063422e853d10e64f0c42a82af0b063a2a004c009002e00a441c80a30fae022c3fd4169868a14cc29580090322063400b84cb110e0cdc6018591201e05a40518801076a0ffc3c4886b115e360c6c683dd1b0d1e260b487889003221c0c681910a660d1419b8c03201e05a426587890012005c051883910021f5a0b4c18f031a14cc2958887066e164403a8bf103220d14601900f108e132c004801701e203cc055888d111619b434b8301036e413413e8893029205a443e4893868a0cdc423829d0996221c299852b0b2201d40798c03002e06340c8900f001202ac446888b0d2e15ec24e91d928d60f1444988bd0cd221d422786b70ec5224e299852b110e0cdc2c8849d002e06340c883451806403c0048075108e03cc055829d099622344458301036e189406b80ed0af60ba495e488d824212dc442488b8a56063c29e818d0c8a1f3c3fb88d10c5a22f219bc533031e14f432883371e4a071475a4887856a132e1a2853300520bec265834506520082442ccb109ae4e72440c50327d1160e0c78eb303823b921a2c18f031a4dcc1a285830a6614ac2c883b7075e3c74781848f02723902369c4e90962109c369487f8632408a43dc5ad1e5921563178872901712d41d6478982fe1e22076c30f0fae0c6c18c880b01da215243cc505226921de0c8818d22da00a243ac4eb09e22452438c1e1270121ae41c8093115d11de158847690c749149834861831e06342e440398ede00e4243485f8a061a2a42dc30f2052407242cc19d0ef1214e02d837890a300d4883484f8cfe2fd23cbc4e90c5e1e5c83a484da1b60ffa29fc10902c1144e29f8d86840f009410343418d2e144a155c2ab0681212e089885a908b054c81a4353804e0d4a2aec43f0ab91d3628194b487e30b443a6407f87e201fa421c55127a516d62da8c84836b06240da4837862232d216cc2d926a520d6188945290530c649544273804a09ca40bc181286d1d3616f874c84770c0c2e29274830b061411d47ef8d3a4fb20c2c30303091f9e04f93228aaf155c82247d38cda504a3e6c4b922151f0e25c851a8b07063c43a8eb7038a3c9a11dc8470f86)) (q (ReplayFast.packedGroup 6 0x20cc83290630e5a1962419c31d03d64e3428e800f106519f6835867c919f0e8c1cb8d38919b2d4c5a7834b169906262638c74800306240238000859b140c1664417878e108420b48cb885a2622463c97f084e260a462c5e113d520f6217883d088a2ee2460c0310f2122fe0be8484917b22f42168421137522f64e08439136922ee1e083bb0a9e0d9a45cc9c3084226f2459c439133d22c605880b315ed166e2cd808307a522be56182a3156522b68978b250c5a2c7a455c24d0a5e42f2454c9b7084226fa453c949128230744a748a5895a2522236c62d08d9228e222842f08762f32450c30f0632529a44ed0db23aa120244dd13d231641a244bd22716a122569138b76912716f4825489185a24d8c333488f885e10ec5c7488d895a288a445c2a9251122262168946910f40443129294910b30c42de869910920b44109833304f64f02441c775055e160472a487da44e0a8c9214877855e160490a487588424cca439c4211341219e0d6886690db516c21389a090cf1784a16925e90c3407c42bc7b90f761c1c378883690ab0634308471586aa12cc1dd45a3a20a32c4442948d0e2907fe82485d5060616ec8258035033e47520cdc5a3033607fa423c4b7273920ce832824c905f0c54836482b8a4e466a411c04d0261207625c92f8903306b49974767854e437a2a4c5490ecd1ace359876690271604157866a8c57041c00b415d82ba18aa085c15d021506d60ae81b48d5f0574357476782ba1d9a290c15d0a411d960ae87648d67057435946ab82ba1aaa408c57f0cd11ff628e93cd05a51fe61e28400833f0c840a985bf05fe07ac0cf91d119f62324050818d23de08da3f4c34908d11f9611f92888e6f1cdc33c41bf863a06fa3eac77d037201648d547c5812636fa374c58104ce0abc374419186421f940b7812d03211db6822862f0f561bec13344738bc21084930440fa6c2492a19fc4fb185900e60d0921700710ce61ab820482bb057427584a7081d057e2c4861482bb05740af88c705d20c3c15883390e320c9a19ec32106771f7406281eb025e4e3219cc15d02be4c34463415f8672057419e815f122e13d447b889d062a0cec3e2876d093a049409488e1104601d41aa831f02d60304102433d82ba1fa40ae833909ee24bc27a88f72976249c48487fd0ff10ce60ae84731139057e278815f02ba0cfc19e831f0faa208a0afc15d02be4044441415f89e218cc19c815f0ea12036057841c88e301d41aa83c286730ce419f811308e1200e2678455023e064480c47fb80f60524976802b002d1e76819931a8a8310b4286433b867e0cec2a04761a50a1c340c9816a8e1b030405e80168b9f0c840c8816a8b0701448e990e8857306b414b415d82ba13c43b0870d0b061d6c2e782b910224efc09287fa8ec30ae40b181b102ba13c4386c4a1081d173e0ae85cf05720cfc19d88ab094222442a0c3150efd057e19f833d0e6905762e782b9067e0cec0ae88ab100612a427b849311a642043dc815f101a21e446690271171057e19d85cf057222ac254854082bb057440e833b0f3a12a4207815f0a82204a0afc2b902ba1d84386815e8f3b0ae40ae8761103a235c38688e68ec30cfc19e84f7081e1c4425487b710311c360ae82b9067e0cec34d8173297618940d884a909261d843ac870d0f261e7448d882b11461c8c40788888f3b15fc330415f85720cec473882f09521504207415d903a4efc092879d23ea13dc9df83390ca6057c0ae84b5026e247c4788d751c2a0fdc62b481d89ea200c15c833f067a103c3ce8711095204943db93bf10334c1c40848038b9e0ae445584a9081d1e7619f833d0eba1fea207c33f0676103a38bc7170f391cf634e851a8b9f173c187876c88df18cc23745cf85721cf446b81b10a0a173c97c480182fa005c1ae84828fe7190482447e3a45a1eda3ebc0370bd51e261b883730a46000c1b1476d89521e2239ec4f5067a0cfc38987bd2615145e27e86970a2d103e2c191e687cb0f942078468892b108c20a4473867e0cf491e922685730ae42f88473064a1254350851b0b9f12743eb4495892a13f43e6449588e6125415c873d061e1f5c3e2849d024a01d40a7829d10320ba442d42b98e7a0ae440c82b908e614143b686491222240c25185ce8f8b1a4490c87fa85731f143f984950a0a2354239833b067a0c3c3f1886d24be17843dc87bb0f7e1c1c35c8721083a02bc8998125114e0a9c14a82b9064d1fce3e2873d105e1f8e239830f067e0cf427b866e8f8b1cf43b6882b08e60c3c95d849d0f111db627e84950a0a2354885887910ce127418c8788892b12e424a873d0eda1f123ebc30f0f111f163e288330fe51e2619f833b0eff4e243484495892a1db60bf84728cdf1c443eb44958e7a1dfc3e244738eda11cc40a866f092a1fcc3bfc5050c921dfc3f144958eda11cc40a83ed015e141446a8495093a4be428d869d10020bdc3c44801867a200224ac4730a0a1db432493bf024a205424a480190da244447f89350bc20c643cfc42324b11e263248801067e0cf439a87890f4a1e7a24ac801067e0cec24a480189ee13c448f44958b061d6c24a44738e7a200441784f70eda19bc3e28339067e211c40e862d249211cc3d5849d0eaa11c403a810902260544159880290031db43ecc69b0f851db633787d90e7a) (q (ReplayFast.packedGroup 6 0x3fca4ddc5d927e10f3e1e78c25004123ae6288a0f080520be25b83550409099642592e504c9204625488108b830ffc200835d07a2005a166c5c105991fc69be90c728ad1f8e475860e8da3490c9a842e5a442044c9e3415d82ba19b41728ca314f629b418082a702ee27840a987dd0642031409286b5047a26ec171468585ce5152185c2e727be5152172c24f048f4f7c15a86531dcd006638287070d621ee40ef86950ba600620aec15d043f328c52f415d843e29ec17482a702b9087e10f8247053f0a9c3f8424796260c0404981e105d213d4185829f053a2dcc92f87b70d961b9c12386b0853f246438c901324be2dca123c23d18d9087e1238a7b053e08fc172821f0e32437a290c5e124710d3e0be8148848f0b9415689190e32404c92f93f8848304740a3415da1be1c648099382808301045c98bd702ba28ec120833d15e20ba45b58bcb0da24eda120ca9b05ce17a45b5415d8082058c024410b821614840ae824104c501060208247174e2ea417b8c710f4a404c9138b54848f01043528177048e0d3c5f78a4f09e60cf45bf90930fc6489a1a7c685067a2944279834f196e1e92342c5cd21263cba123c041048e2fbc58282eb197e32ea123c0410d4a1a1427985a5069e1e9480993b715f2307c1238f2e8d0b308458340418fee20bc6628041144a07ac1818ba70d4e16045aa82a9260e12fc3dc86250d6e1a1c34286690a02170c5d0936f08c23e448b38f96998b2b6c5d385d90b0220843dd878b198a17fa417cba7150e16a45cd8b550846175c4174cc7832e39ea662c4231735330e227923d283d32ee65d90de8ecf176443046d18da21d9a651c2e7194532fe1528b7e99771c64809925f17c532de80993b7148532d601480e8844f089c3778787208d32ce154812926fa41fc15c426585de0992657c2ef243e18cc83c4cada43e4b044254cab80d2005a020c7dd06420314096812f0081047608b811d002d30d62c08c34994f024c5434c9f85464ae264ed2d32106492a64ac3c70bc2325264dc62f05e2218a3abc75725a5324664880f2992b13b491f449181760784414441d89221072649c84b25824882648d49d00f60352647c3c7190f0c6c63b446d889e11b23b1c44f0ec51f2e3e58690901b0dac2f0849909260494260880d226532169b0931a9907194c798479f878e175c3cf4c3d8ea6212a3d9c6910f6630f263bc4ed0cdd31ae2ec83c7084631aa147c28f295d31d615481ad0572222c0b2919298e70c846044c6f82124952261d221089e130a636d35902c131ae05d925898cf1e2c8234c63858208b262ac4f90909312e0148214988b16140328cf4984f309c1b8466f889e19ba621d3f70e3131069bd8690987f0bbc9904c3d89464f8261bc69b24cd30d62fd83e1208d30be181868b275a4f0210cd1e3043130b618185c30a9a1a2a615cf771f8e0e646a9428ba1520a2ca314c278f8e15bc89e8234984b0f0c2b483ba9843034c60fc5d91e6523d647a851c982f10b42eb88fc982b2b5492f8b8e981f07c400b49bb83e226ea39ac6c90d9a303c39a4c138a5a388a608c2c104c1303e3aa83d694c71dc43b990130f4e489c4aa931b13351dde531877686770c7c19d4c01a44e3002604c0c5271e1f72600d35113d12ffe2178bce97fb065c0fe4041a13200a4181906500812fee1a483ba97f3404c8134bf7832e39e25fac9e30b5a294a5e8c093127123862f288e093db10844f64baf8956286a5c1c0bf0186005a598c34b25b5298e3c5860093db10e452249bb81de03c401580aa935b485483a46ed85e6024c2d48439135a1bb499549b186222cc24d6c4e724f526ae34f93ec90931a6417e88490b7a085c75f821292ff1084255496d896214324b1c421122d23f647e868c926f0a7414b49358866108421d89ac926710ec45c4931886610845dd492f8302253a496c319281124a61688c30924f28f42168a36924b12ac4f442219e1608846e4491f8b4a16a44f248e18b0e184a447c5d713e121ce4478872917b00ec470485180062142239c31908e520fe0139088907b20f441f48a3914622f2449c3031125160e1d4858286a7151c1a94273a33207ac18e94a905f609ca48ec21d1a290d1e24f83469193232464e4237864208da359c3030b7a1a2a11cc239171e109c5c14239886608e21a7c5a5282d0d361a7834d0d65246e0f681ef07a5246617390de8f3b0bac3ce49178632178447e8692922b27042ec8970922717645ce487390e6267a488c2ef14c523ee0f588fb1c4523ce02188f32951242618a8908921f0744740490d8bae25c245bc8b71ce5242e018836692130c644b44905a162310c10949039c36386432d8e0e8c1b122c2b583bc837706ec966856b0c192406333821091ff096c70848fb834e181410948f9948e132c5094851800e22aa340c1eb05f621422d9c6810b66484a47bc5bf222923ce2cf92d491e318cc526427384e60842477c54b279d23b6262914491d74fd40d348e985ae041c33348e787820eec2a790e091cb0acc9ea48e3842e183c0f794ca91c31e44869868a90a341ec428821291bf39d475681c51e25234605888d091bb4f5c10b48db8062524a46cc1eb05f64ad483d48d78a463a52416d18b1059234e0f5937500ee00bc9a348d181662bf2419c15521551cb690782148cb30c7417d851d18c2) (ReplayFast.packedGroup 6 0x473c01e91d52091091e00c80410606221400c8041048e51f4230833d0a7a2e4c5d08b55144a2e6c27a83c70bd3113c3ae937c8a7b0064230833d0082091ca3e830f02ee290c51d8a49078e31da230c0190082091ca3e87f715b62e4c5d08319192a2e6a1e6c16102120a3e0a5814700ea12ea13ec14f04fa05220c3c215042e067416881ed032605bc0b584cf0182047447440418082061c00c85c5013e08548248e37043f0cd4079418780320104181818727da4acc198833305a20acca028638830f0064020818726760acc80882cf05a20c1c18f8c3b01a6087c80791e3051e0f345278be3160a2f5c1e385e101760aa492c8f5f07ba3cea1e6c9bb0d1e1ee435b82a90b02215c9438f3b0cd2118457f421f8606167c2e1867f26de0a0c10680d3051e087c5278be3160a2f5c1e385e101760aa492c8d9707be3cea10fc21f0bd227d2147cb7f16d6285c56685d90b0214f440383dd1de24474779418780320c0c020818701360f3414781eb063a084c0d385218a46418c711428f879a006404d8095010e0c0c1478d65032605bc262868b2782077c290428f851e1aac2fd831513761a3c3db86cb0b020aa425f86250d16140431f8abd243e2bfa31fc315284618fa355cb6b142e2b345b9831b18d518fe59b8c6b16790f3600c80950cda167c1048043079a0cf418e87d30cb2030c01481050a0e16ca31cc28f0bd2285c2fdca07284627d22f4c9bb0b02201a2e0c501185d061e00c80412952061c1e64521999a2dfc61f8b46843f26ec10f43cd999a0a3e5828b7f28462d1a10fc21f13764d043dd878b198a30d46c7421f90c2285a020c0192962010210dc69903670ccc4948848830f07ac18e88d90fa6001c428824d20ca0b4a00fc193098e13140b7816d059e0304386821b020d006600c81b30602007c0db86250b764eb4a5d821f150e2a9c1878186843f00640d98301003e06dc31c863f0c4a16ec9d694bb043e0a3c5d084f1079a22840ae43cd818a0c843ee818d01e243240378192851f0b9c00c81b3003e16ec9d6828f0bd22de2147c019003e06cc2dd830f060206dc3128186843f0064180801f036606dc31285bb275a52ec10f8a2517420c6c0c3422d863607842f080bb0d620a3c116421f8366007c00c8301036e18942dd93ad061e05dc524818789e20576251844f0d2219bc3db83c50ea61fa4a354115879a1aba00fc01f153600640d9804902ba2a1a00fc1b30032007c024c6991459007e10f801900922d5418a8b9309ea0bcc653816301ae1a443db86cb02c2061c36d8115003e1ac208ac1df03c231cc56d401f8d8a04244618301049e08f412183c91742045432093ad003e4cf414443c9862a1a443dc908109ea4b4c337811102560f24355421f8de60a9c34240498092087c5128b5500321c8c5d0830b86261a443dc908126f9087e024821f15b62d5451283130d221ef436c87b921021c1c0d9801926fa2e849d686050252515c057823501de06ac49b93b4843f01245128b5506264d243dd86f10f721c1c1898c7483cb4ea40a341e3a04226c20ddc2ed03c2148200cc1b3003229b40dd869905fa0ccc6189235053a0c1c52f8a7b035a08fc14987070f724dfa0ddc01914da21945434019836606ec280801903c6444c34c82fd297630c491a8ffb140e2cdc1838abd0b3e17ec58941e3861600660dd850103660064889869905fa0ccc61892350d0e0a74183862503c60bb44a189f5032e500c37b8703101d078e34c85011ff6167c88982ed142e2b340f0819703fa1b9437781e516e500669ef8c4303c62d5411f82ed062a087c56d87dd024a006414a421f862a335a0f1cc4327be06cc0f185bb056a314432981971d19078e379823f0b82078c10f4c43a7be310c5128c9716a9335e49687b726913146628944c99ab5274055817d25e9334e05f90c898870ab434249199e8a3d441c48d34837706cc48c91130d320bf419994bb186248d414e830718862c4c5038b37157a06b42fd859f297e06ec9e28eb48bf7078404982f3040217ec3724ccf8d621c144454cb79d6e45ec79b4c4398862bc45668aff012608fc6574c43988608fc49687052511310e5b58c9316f1246648c830b86162c8248cd3df06162e845aa823f04c9136e18784da895f12bc5c4404982ba012210fc21f15b51bce5aa815d16d517061768c431231070e19b85c083671fdc0e18ba703660acc99d8b0516fe0aa45f180d30ca646b22fdc6ef0e0631d20f2c3190de506ce0e18b47155a345c1578b7f047e137c58281b3149e078e43487dc836708fc18a82af05da248c9839321008f1edc3dc81e503c61be4383826304c20a541498631008e06cc08541c3996e0bf4666933b21fe0a740e18a6d14f608fc18a8aa1204e1ee43838295024a1f74a1389e0838732dc66682fd24ce4cec0e185d7167a065c2fd8ccf24064d3c73f4ccf967a16048398f1f242e16a442f8bca8bf7065c50790731cfe159c60141c3996e333417e933b0bf6333c2c99203238201d46638e7b1e5234942d481c3166e3ac4a55885e999f1604790906520be3c922fdc5810b3e333c2fd8b13167a4c9c3c34ccf941e331c8aa9072999b034c4dd8c82999701d425b81508e9f1d3c0b04cc595e221845b54cbf8b2e46fa65dc92d0f6d32de3fb93670d4e3ccc3c18f3698db12a49174c1f896e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78e18c81e30d2528c60c0894c941f01bc65540098012053a4ffca4513e3109c48b47658bc21764522418b853a051a07cc76501f2062a4f4c1e113fd08b692f87b70f761ef437886d90459279e05d80b1138524ee04f87df1091233e25689de8bdf17bc2b286148c5303bc94080f28c2f1edc92f44518c52114412286169113289c2168a20903f207c444894c8f971cdc093817913cd1cde09387370f9605e415982f913d2404416782f7081e489c4f987b702421e9c98982848e6f049c3e5873702f227e239bc0490e6d20de0bc818112751cde0bc84a713d213ac39b84aa8f97049c0bc818313d5139627484e516051cde4fb842d13e1049e0c181270f9620dc5598ab9094e233c55f9113158213a439b8253156225fc55b4737824e060c3e588371562049c0c187cb106e2acc55c88cf157e129c8898ac114aa302c55b8a0f084e2ad417a84e9244e103c3db8abb0f4e12dc39b4a0f824e060c3e588371566233c55f9113158213a425384ab1561233e0c181270f9620dc2538ab90bae10b427588fc906f46cc41b47318e6210b456488c7a44e0aa4a18473189561cc447e4837958613ac46392270f7a1d04253850d106e2b740c38a30918f13ac561850914b20bcc91387bd0e82194c25388c715be1a8c2078ff715b212dc46748c7958613ac25384ab118e22842848a0f14632b542108ad6941f0c043b18a6715b1233e56b888515a5231e56192270f7a1d043db87a714b2142456e86a7206e2b7c3918ad9266620de2168ad68f97049c0c187cb0302259a3e5d1b30f951fa63f48976906b129c25547cb830225aa10fc52f2795049e3e58127043e20dc2f0925f106a1eec2168c66906f2cfc3b38b0e906b20dc59c444d94de2ce498d8b4a843f1f2c22688c7063e142441a93ed05f6027c10f832c906b049c3e5883501a6233c21684eb1287129c48b48cfa4be1ef43a087b92102178427584a7110a2cbc4b68653168a12dc7f74835967e29a441087bb0de220d4587421f8d3e23dc824821f29811f2e463812703061f2c12988cf09d61f5432983190d22250c2f084a7122e108442b8b0c9287526458748cf96362c7441bc4e70842201e1e3925f0bc2233a3e5c8c7024e113441b911312261f2c53485e1100d1f2e275831903c20bcc3e5925f0f6e1ee43de86b121021d0411e84a7110a245c4b68421166a2c9c9428075096e03c40798205006e1c323e5cb330f962d0241bc44d118e244c889812709d628c492f87b70f7a1b2c3d38741106e29c417b8cbd0cf2492c442859f0c4a29ac4618a64906f049c4639113122628c4179831924be1edc0f086b1047a1ee484084eb12da497c3dd86f10f721c1c2f089430b3e283c41b8b1094630c645348b4103c20bcc9a887b70f4e1ac465e924b047a167c59d8a0f89fe4a140e1491380d20304078444d918e049c0c184eb089a2c6c25393510f7a1d04286842116391136275831912262c7434987b90f7a420435b8741110a2c6403a84a712da245c58f893706aa12dc22683c3298a15ec3128660919f1edc3dd9151122e1ae44674943a4be17843db87bb0f4e1bc433d8a7113622c5a489c5e11639231e0938181030625f4329897b0faa5262311c623049922d608490968f6b4d5c8d54441918e11042178b288e5f06b465b41278306250c8d9812687b32f7c41a8a9e824f142409386a701a6194c1ebd00902b7178448941278ca6049c2f0925f0f721eec38386f102b604841eb8421084e0f6411c8b4f00ea12dc1ed8149053a049415c43d98a1614243b181870d463fdc25b8a7f13622d321ebc4eb094e283a1e4c0af0fd5056e92f87b92102129c2758a0f0842056c4b68b9082b7497c3dd86f10f7242042f0818712da2d4c4d88a84824f194c18c850916a2225c27584a709561edc3dc86cb0ea61e9c84086b7024e04840ad823900ea12dc0a481ad14623b3a0add2cb02421d8c27f86a3173e3fdc65e84b70b3e2e140e18069025e051c6b5829d074219a2093c4eb094e12ac45a85091732113c337924925a6124c5cf8125024e04ac1808a6704722e3c1bd83d707b2056c1e483cd0e5e0a743da866894cf16ec0db862502b9283e48b84ab16a12676410922716ad25b6275844f093e24dc1a34943830646cc0c084eb26a21ee43de90810e82129c28689a110e622144ce8937089a113c7ac89a2926f082c2494929a5621d6a467c48d0829230e27f8cb106aa441426b8c6f09112216213896c90cb034c8624861894e23f2403ca67094e139c403484d8bb216a499f4849813e16fca3a87e6900f108447e4801884214320c3c09f05fe16fc0c347e9885a25c23e0c02b224d1d8e180864127761c8a3aec6a327611bde91386f3a43230a2372c42d13851b6e913899484a7027c2df884d0fcd080e27b82ed0126080c98d87a50f5e1c3c35d8252862f0c5c95b46c589fe2002101c5ad0126080c98d462b80de04fc31546af9ce6283c3e046ab89de1d8a13dc53d04f518fe1de9485237918e60038003026117ee29181a28a7b14f44678c2a8a7b0e441ce839f1a7911866a98ebd0716351213dd4a51aa1091e4f08197140d086600292c280d701c4035801681db4f6c07940419cce086200cc019060601042de824720921f9c93b81ef239e1184a3e80ed04f647842c386c70ae201d475744618082006412387e70b7a) (ReplayFast.packedGroup 6 0x60407581b7138e305c4df43d99196260a0dbc12b01d706dc53f80eb024e0f645548aab09962dc492e925e95572aac5f081bb16f92aa624f8113089e172c55c8aa516ee32ec44a43d994fe03ac093850329762c3c55488210bb20f643dd850b18cd2aa65548bdf03762dea1ecc8210f761ef437887410a1a10b41ec8b70961f12b42278ab908d620849138b7488d7044c3db86cb0ea6454490f846b078a021c9774ab9a4be30f43db4ab38a1a30f43b94a7f81d6049c4448a7f1606132c56548098bae202481b4a7f911203ac093849f0226113c53f85cb15f929fe089844f0352172c568488981d652ec4448b0115962bdc538c4a7085a12aa444c4ad10e206a43988afa90e31cc456741b781d606dc0c1888910e1182e24f860a9113049c0c18889150a2e64534c1bb16a522264448a7303522a0a444c99d24be1edc3d3892d24e62d62438c12715be2b6493987ab0df6044c31a826714b106de0758183036d1fe611f82a304c906de0db85bb024e140c43887f914e62a0c0d48a848ff3267492f87b70d96222490f844f010e1fe48a8499d89be2d42438cac315b206a456b41b7824e06dc4ce87b70f761b2c3788889243e021c07780af10e22a24541842d1632245a438c92d10e22d5a444ca85125a2d4a0dbc2ef1586296456c8ad715ba228411f842d0bae409c3db87bb0d961ac43c5921f03ee17f2033c4eb00cd03ae39487dd018a04bc09681b680e3027403880ea8e6f2e2c8138b84836f0cdc0754067849e019c09381b70d0b031439480f088af060c53f41178866109c51b406782f2019c1278117094e1cdc22b81b113e2063222bc4a708ad12ee0908cca88af019c0bc845702bf057c3de87410a1a1ee484085090ca63fdc0c68421126e3a1c2278a690481115e0bc806702be1ef43a0850d0f72420425b8241089e124c105818c859b060c50642418306288a0c6c1831441057e0c194a0822f057c1208179036e142403380451886003c1248117094e0b3414e8457036216140c6445780ea1f7c55d8ab31b8a51b2166c1512752398c1808b0e831b129c342415f848205e40db850900ce29c409e8889188651948da84d708ae12ec0af86a3059a16ec0c6946b0762183a342c685141a50bc9134a71848205e40db850900ce310c0038249022e194c731913106021a8c7b24889893a13660c18a0d111212aa120c179036e019c120829d14e230140d884d909622ae2602c07501e203cc06180bf157602ac01a8b29a8da142c4024a7194e23a1a55cc5850a1a1dd435b866894e312740c1897f941a25fc510424182f2019c53881b7048213642538e631e912ac60c18a2694e312742848067008a06dc0bc8241097613642868b290c824eb499294671571090603a80f101e6030c05f82410c72527485280aa9437060c51447c5895623f20dbc0670ca614240db87638d463cda0dbc7c5094e0c04033824f1bf2049c190850911fa489c3de87410a1a1bcc2dd896d0ec604940db496d82de29c455846f3830621ca0dbd2270f7242043798c29036e06043128c05134523f60c18d028de723f4286887303021bca47ec7710302404c3ac8c290db51bce45486f3261521fe2538ff68f8b019c32985090d4e3cda222c445139d0a3ea18922680cf0be412782b3051e019a3d9d227132508a60c0895e80cf093c99d873700ce0acc17c817920220b3c3298c35045228549a8905324910d1e0c08938851f43fc0934067a366019a095c12b030226644e081a9a44e48644b6412b83021604095842d11fa264a095c4ab068e264a033c2b305f205e4127933b0e6e019c024901126a20b3c3dc8c35210229344b68a4680cf05e43e2824f2676129c39b806703c6093c99d873703c20acc0bc812b10fe292c179831926a206a461d41e394a617640f18a1a8257093c99d844f08b61cdc06b82b302f2142443f8a1905e6300418c84ab0f6e1ee43659081126e4b4c249812502560a3c1e6810908921eca43fc24f26761cdc1e4c1e10bb2004c43f83c903611f160338179125e314434c94bb0152194c0c087c5128931460bc8a31094e3142635c181129131462c08181127e23f691382a9285d019e8d988fd056605e412789e513be060409080671272332c4f1933b0362129c009873691fb46cc22d8179049e2794467933b00921cdc4f185d911fa10b44ee4c43810a29940618337263a005a61ac121185f079431c9130981f04a437b47778b5210e43bb850c851f0acc1474b3982522d62594c7710ee6404c3d38b272636489c5084b27a44e286a58cc49f15092c5e08e8280962349245114b0f8d463d5a560c08d0116276a14cc47505312aee24590bd0ad60f0255cc121275a19040a382870c724cf241fd17907791ca63ee812f025a0314190806f14d50d4e1a98729107d05a60b48ba28dcb52ec3b14445888a1b92042c1f1017e0f4404b808480d701ac07880f301860cda166c5230a4a0b322f3d00d0bcd2ade8539178956b0e247d34ab387820f0c245876f28d92ac60b5816f224e4ab2538d2ad006e23b2487c321271e05aa470cf27121e34aa42acd2b28423c9a1f8c235046215941f841698bae2e620afc8e102d2057c42a4a6b981e4e32534c7630d4515be245856f0469295652a89c28adf08c483290630ade0fc2533c1291cad299607880ef00d20cda52ac4271365)) (q (ReplayFast.packedGroup 6 0xfa60d4818312ad07ce0d480eb01fa019c0f9831f2976100c1f48229035203ac0338127094e11041aa84b707b213a42db8647224a14bc7fb860919810fa618f898b094e0fa44cd92270546270c3dc84270d6e26cc332862509d1100e03381a901fa13ac0f98403034a52ec25384ab1335100e41a897a87d3266c26f897883e70fa403380eb035203f428481f30a16060c4be89a91342109c351945b0c5e12dc1ec8ff71fea16dc89241f3835213ac03381f312fa06944d443e981fa03ac0d485bb07b20d740c1886c87b312dc2d1435d835213ac25387c483e713ac18785f30d2103f60c080fd0352228c27581f304af129c255899883e706a40f9873512b907ce0d480fd11460fa44da85d710c103f60c084eb01fa06a44c98735133104d64d08735134d03f627580eb09fe06a4033818303020d7418f845506aa12dc1ec82ef03e643dc09a80fd0aba095c42e8403010e452c0b084cf11691576942831f21ee13fc0a9866d05fa0cc4171867f080652348a5807d099e1b1209ac31f01d612dc1aa84ff0a12329424084cf026a05ba0f9c067035213ac0c080eb08aa12dc1aa818306ba0c7c28484e901fa114c0f9869e87b30f6441a44538ca621fa0f9c0eb250a06a422a84b709d6060c0c0835d063e054c33682fd0c6e18f40f982e303e20d1461240fd88a603f484b44e9896e0d5427f8ca51006120222ac4eb107a20d21ebc2a310210d764d38a711341095e91486c8826b04d41a842519ca63f3c2478fa2836f11548b941a984a206dc1ae868504ae13a41eb8a57094e06a21ebd31b0b5a024c3d287ad20261cfc9a886f51591095e1ae81b704a21a140938529158d09460db86850996049a0dbc1b706ba060c342812709d60f5c253825104ae258c5bb911303521bb45ba425795922b4460b9113159d094617788a114e62b0c348809303c21edc35886cb02c2095c12886d087af2d3c46584a7182e2d9a0dbc35d01d6194c0c192270f721adc2758685024e08fc0db831f0546129c35a86650956049431291ab02de030405e84cf098a05f424284b70556157488983d7126226720dbc127036e129c25584210dee2b5a394c2a3047e1ad21aec0eb00ce0d7409b8229024d14a62949350894b0a8488843cf894a27c21aec0eb00ce04dc1ae83cf024e194c27583d716ee129c4f88b651226115e03a882e87af13ac18c823f244e1edc3de93a10e822a9444284a71e3612dc54a43cf824e2b4457e84eb0546489c3dc87bd0d6e1d044428aeb00ea0d5425b83c30af6486a1aec35d01d60f5c2dd911300ce04dc093818306321a443db87bd0d961d0422b8b51094e13ac17789f1169a01d46588355096e0f3c46144578d9613ac177892d1506129c15188850da21ca422b43d78306019c075813701a6049c284865307ae0bf43a681a3284613ac3a78b7514fa1784398474f8bb2129c0098c171fde12dc5ae4731832e3a821ebc6530d4e0f5a1aec06701d604dc093835d222616ec0c18a5915ae22bc56184a7244e0bb427587b70f7212ac36586b7084e199456987298c4a230a1aec0eb00ce04dc0c185090ca60d7417e874d034613ac3948ac90e6a2b3a394c06701d604dc09384eb244e1ef43a087290e62129c53081971d311cc625387308e6b129c60b4729893a12dc28687310fb6109c574435d8ca6034c3538ad7146a2b7209bc4ff11aa1f7439480850e6a1344097812d032604dc19b835d11d600fa39ac8d50fba0214267812f025a1b12272caef15ee108458184e5034914a629487b68db7019c4a989831302302c4c545cb922a17842eb8976893f2f54114c4a7055e1e5a0d4ca7912c629da095c2af250d03ae0d48067025608a40c0898501d61b6c4b940eb835204ac11480eb030226dc04984eb115226fc1e3849f2422272224fc12b01d606a411481810306268c4db84eb2772271c1f4c4a70eed04ae0d480eb09d604ac0c0812703761cd421087f9132506ee3fc8990825706a40c0849f00ce29fc07584eb035206ec24f93b9025506ee24f81830302019c4ab897d133e4884365877310e614320d4c183035203ac27581bb0b96129c342812707d22a7c57b831903c21bb41018bdf22262f821f4c421122e143452e877107d2404c581902722262c022e5c067163e2a140498b99085a12742528b8700ea172c5348ad88b970bbc3ee812516a608fc91386b50f6e0a74365874e885b10842868771202651ba0ddcbc91532019c59a868515de06ec5b441a981d613ac0c1842d0351130e99387a4885b127c22784c30226172c3428735085a10845518c9315492a8e21084392226324c55147db95f6444c57e442d822610b457683190fb510b6089844f093e172c216899d24be2aae3dc9081126d267657a911315e5232e5b7911316d91cd624f8ab289871a1409341b7969e2a0426f8ad4835306dc03381a90226113c24f84c3119626745c78a830e6a48824cec067157206a2465c50d122e1dcc5c78a830d96488237bc99d1505130e56a8a5909862b5a0dbc06703521f7409286f7169e2d442618a7283532c740d48b0881d713ac2538183030203ac0db88cb134652ec55589c88db7265465d86da9557019c4c28aa98c5e0abc94648cb836e06040758067119629fe2278a7f0226172c4e181a9133529fe4bd81a91305232e0c18181297626840d48d02836f) (ReplayFast.packedGroup 6 0x85403781a68a7b4d4456b452595b22e642398b9088df0d2c23744e793f228fc2398a4688ab1fac03a80f3013607ac04f82fb246a11542f286070c0a084c86d883e88ab0c740f582d31c46122c2c38454869f12dc1a7435d8866139c1ae450b8b7a17021aec4b10955061e2df87e706ba24ec04f850b2172061c07780f307a24a6a289c5230a4a448a285c5bf0fce0d7404f91d08a0f4f7410b40478e52011c25544ff83d608ec18e92b3267617042cf80430fa6196408280bf0a0e098a252c23f0949070e27f81c280834794020446d89de11b225fc3d5126509fe13f803888e31b14871446b89ce2002217c31113d1108624e853c86bb094ca27419d833a21421a3c6030ff90af63e58abc820b04143114267a096238a131c66d0b65002e2eb800a834b05e40c181a514522eac5cf803f067a14243528864834b52cc01f40eb834a011619e8126807f00fc07582bd04c6099c0758045096e30142f94045808a03ac0d8803f02f20d7215ec179068d01160bc803f04c603ac4ed89dd0842011427584a710021dc480984a713ba0af448b89e32772274215ed02713b9098e01f80eb02f2099c1a3826313b213ac4ee88850ee2404c91389d484c71fac07ec075096e0d541dd88410785019e2898e72807f05e401f4047824a477201fc03f00ce0bb427580470c5e41d43d287ab20261bec157819704c60af43484047807e011c075892e80cf03ac31b403f80ce099c07e84b700ea1fac01f846b165103f607581b101d613ac03380fd01d6011c27588f903c712c43698427175d03f607e84b1084e12ac4fd41a38b0a0abc90a4047808a182c023403f83421934903803e808f099c022842f01d6011c36286770dae0bf40338501266241cc2c984b7032e078c2858e7280d712c421f923707ad011e075806b008e10bc52984cb143101ae035804700ce142434f8471240603dc900885480d701ac16482c5008e019c284869f08e2068ca569063046511c6a25842e83c7065c73a406b808e10bc02280eb0a1206fc33b81e313f1011e21780eb008e01ac4fb81e1187e28621e4c43f00262492035c04704ce140402282fd085e03ac03393310aba0bf4238806b09d612fc2558439079227ba035c075096e1502023c04505fa10bc07590ff053a011c275806a808f0bb44138a19032e08fc9138c3f062a011a035c0eb04ce10bc02282fd0a02019c99890ff00d6157624e84b1036201d42a080eb20e6470465f8cc717ee175c2d48a368a831d341aa8c250b1a0f0a035c29d00d60a3c25fc777142101ae042847100ea12dc1aa806b001e0812238c59320e510be03380eb14120114133842f141615d43d6878b0b4e13ac300855d0ae910be28084eb0c7e282425f87cb085e176418c87bb109a1e2c5008541093a142c25885ff036215ec2384541885e1ef43a08541141112fe17e90ff053a27ec2c09227097e1ee43dd86250d6e1e2c34586690b3e1806285860084cf099c07586db02f2277a36dc17901d6099c03389d30c66233c075806713a621f44ea44478b462812133c0eb088e099c0bc8c6a8c6b175c4df42678db6019c22380eb0dae18fc93987ab0df618d408982668dd31d9444746db82f2060422386db0dd20114a5d80eb1a0e32b2374c0eb00ce18fa31bc0670c6d1b6e0c08179088e03ac03388a5127a253431981130dd11b5e0bc892e8d8b05e451846bda8ba3c5231fc1790c6f060449e4009801205421edc07500120f6a2f9c07519221faa223c4a7088d15763d787410a831504501446b80aa2aea223c179088e11ac07580670aba18dc3d885f28c6f324c5264447808a111c305c6992829168e4f994231429111e0bc846b01d6019c2d184e701d6111c3bb8a4a888f03ac22392051959111e2738439088d168e27387771411111e223922088d703ac033846b0aba168c0bc85f3955229322d1c633195a212c22780870ea21d4c3ef87590ee61e540d8933309260e1c330455d85e615740bc8a048abb05e4505840f13f511ae02280eb00ce11aca5d855d02f21af451c455d961a28046078b3488d705e423544e98546325a235c4e909d603ac2358a4b182e2902235c04501d618cc17e87f9089e212c50887530a0611ac3ca866514563002274c0eb00ce05e42758a09182e280a26fc1130c15115631f860e86bb019c4e989e50da627720fdcc1103f507ce25b814883530abc131418d858a4f92022c0eb1bf203ac1ae80af030613ac03381a502f207cc7438509008a024c0c681a908e627ac05f80c3088206c403a84b701e602ac01b8204888322143b8874308770dac20b41a983521b2c3b9888d100110be50488210f95100e239818c86bb03ac1ae8df887d308fc15186d686bb07cc075818302f21fac0d88e8709ce0d6e258897e848312c44b141f380ce03ac0d28509008a513c5e341a9a43e09020d2c18302f227f207ec179140500fe1ad8487242e00fa075c1f3034a03ac07e843b085e2a5a07ec1a912b610844ae40eb830206940d481f3015203f4075806706ba0fa40498653094e24d425b8db287d326041f489912772132c4de435d834a06a40f986f2834b06a40f980fd09d606041ae831f080630c40d284a714c614320d2c1a51379100e09393b9094e1b6a1f4c99109be25ba114c181030625f20f9c18101fa06a403381f312a60fa4a5d822912c9))) (q (q (ReplayFast.packedGroup 6 0x60400d84eb084e100c216844510c110b600d8181007e109c22090490c4a10b4a118998885b006c0c08427085a1ee435b84a7102511060c0801b09d6109c20188a310c110fe00d803f0dae20dc10d801b02f21b142ec84eb103e218221dc181003626a401f801b030225ac21d9351094e1edc3a9884b134614043598625055e1b4221dc01b030200fc21d94b3133d10ee00d8181134e13ac21c880713410fce0c0801b134e00fc27585090d4e21841f988b28867129c3cb442d8632100c34944178bc212920b5c32102d605bc06380c9099e131445f415b82b6105a213c7e909d621844868976882f2b742eb8ad68807178448a43db8f7a1a421adc94f06b627e2155c8d105550f360c184cb1a050d76253835c879306044e784cb13310d76949862f10ed0d6e05a80b1148d0b9605d80b113050b364e387f113310aae4f38978851f0a843f24241917212fc5ff423b85da065c11f82a105c908e60d68e6083e70dcc8ff805702d506fe8c7837300ae03a20d2d1710fd5062e260841481d70f1c5498739166102b62e291ce80d703048d5804d01e1011e3d386cb05ee32f40b0859f010e38da022c7650dd227da00dc179003500860bb8b22803700fc0108075008a006c99d8455067a03ac03582fb246a142434f84ff008e27ec5048a05095a0a3a023c4eb106a28545098a11143218cc256888310e9006e01f8045067a060c00d8a29004214243518a0d05ee103c51184b708a5006e01f8045067a011c0c189fd03d613ac284823b143e006c446897e808f060c01f8045067a011c51484cb1419011e0c1803f008a0cf40238a23111a18cc43e82cc808f00fc022833d0306008403a84eb015a289c19e81eb0476287c21c824f141a0ad402340ad83d6142a035c09f0fbd01160bc806b015a00843e58319007e011403a84eb0eca1a4c3de87410b1e03ae4f680f3013e249a035c179094e02b4275806b06320c54438406b807e01ac177802100ea13ac34887b70f721b2c3a986b7109603c40798087013e026c04a80eb02c1057e092834e81d704240438653094e093c01f82fb022e05240a384b7053a057c33284470c4a097c18f816f098a1a2c1068e7e80d705e4035803f008a02b427584a709b102b60bc803f03160114075802100ea03c405780f3012a026c04f8087015a13ac284811709ce035494782f700ae06940df901105660c1c62083cc837f27ec2078a04834b01d407880f3096e52141ed88e51651062e177803f01d6008403a80f1015e03cc04a809b013e021c05684eb022e062c27380d5208a003c3d786bb243e05842d18109096e1fea0c5c03f05f6008403a831f01820cb41a7829d02bf13ac2538cad09ca127c4b1879717c103ae0c180ad004213ac01f806b008a1f2c0758a1b094e4d443db87a7162212dc0af406b807e008403a80f3013e01ac07840ad804200fc03a8509043603c412080af015a01143e584031d0d02b601f802100ea03cc284824101e2086c035c0af007e025404d80870306008403a811700d61b2436786cb20261d0c39f8773182a02b444b41178326157a056c46b082e02b424e836917f501ae17784eb243e0584292810903e50086035803f047201ac0d881a5007e062c17d806b022e13ac284804527da11bc069845f0ca61a7c3ea859301820dcc2bc81bf013e23dc42f823b0b6a08540ef802123c230fc444907d16be0c641e2866e837f0aac2c08fd4834b01ac08b8ae9036200fc5b194230089062e08b806b037e06c401f804500d6045c0c18ad310421edc3d39045034a062a0dfc183171501ae01f806b022e14241ad82fb06ba06fa147c03f23320a74147435d807e07ac11d933b067a13ac28484b102f20d7421f84ab0a1a28444fd87730ea610ec27f8a1486bb28641ae8a3c86b700fc035833d022e13ac258835b087e12ac0c1817914190d6e01f833d02f22ac20f1c501090a22f4240406b822e01ac0bc84b109d60f244ff89f680d712c401f84eb008a01ac4f8801328462dd2035c4b110e212ac035842715f5045e08b803f03c608e619e81b083c7045c0d8803f03c6086c08b804508de061c057823906b6132c5ad847316b90d6e5da8473177508e657584cb1589078e0f181170361078e08b803f008a093c1298183031713ac11c8ad312862e1208bc03f09d6060c0bc81170316061c19e835b267627ec1ae8a00831700fc08b833d031605e40f14117807e10b4219818702f212c43e58117088228dc1ae8a12888313ac48b4433885a062c0bc803f03c713ac1278253022e078c29e442d807e011412782530316060c2f884eb085a11bc057843308822f3c2658b66888312c436989f1133910ce2758433088214f627584b10a1a1dc43b990130f4e411444a446f85f60c7c19691ab025e04b409c8cb4885b13ac11c84a70a1a1dc43b990130f4e411429e891715bd062e284803f048205e40c184eb03160cf49dc835b86b6287a120c93b0dca094a0c5c03f043609040c58044848305e40c184eb144227ac1208a1e8317060c27591130472062c9c2850d0ee21dcc8098753182a10ec2168b988877044c237418b8306444c11c82ef049e00fc2de84eb0a02129c359850d0c4a18f43b887730eea404c3a186cb0d6e305429e843b015e1504043809b012a05840c9810902d60b3c94280290cca01a40c5454181d2) (ReplayFast.packedGroup 6 0x4c51246f78026293a37ac01312951bce0098ba88ddb004c5c946e980262e2236dc013174d1b5e0098a6c8da7004c59b46d18026261a364c01316411b160098b468d67004c5a446818026258233ec01314f519ee0098aae8cdf004c4f0466b80262a82332c013153519660098a868c7f004c556463780262a9a311c01317c9182e0098be28c07004c5ee460180262dca2ffc013139917960098af08b6b004c58245b380262be22d1c01315b516760098bd68b1f004c5f4457580262dfa2aec013148515060098b3c8a7f004c528453d80262f12295c013178514a60098bb68a4b004c5d8451f802626ba285c013165914260098ae688df004c548444d957e095458a400f801e2d140108013168e1a6c97f8b4a801f003c237844d141111be009864b168d003e0098b47096a13e4007910b141100863fb8b22801f004c5a384f9096a2cfc010869b1696145417b84f7099e0c6c43186910c4a003c3db848505f61b2c3d38109162a32f40b082550b3e021c8258abe889b05d44c4400f8c4a2d2c350862d168a003c3d290130eb24c1c2848a08801f004c5a38a6f16960bd422684f7197a167c2378abf010a310c007823688df004c5a384f926a21edc36584b508dd14260098b470a0a4efc3248125167e31b4597423789f212d40be823689ff048432084848317175c1b584a90852062a0e7c4ff0a12142c0e28e43091e3d020e4c1cf039239aa286ced11d3a07047ad450b9d72123c71c45099ea6071475d44ff9d0a147c74144f3a1aa31fa275c4b323c5139e03d80e727dd0f6e514831782be05d44d4415f80262ea41ed8a29243a2b7c18b849d02be2e349a887b90f762e7c84086b91019139618d85d703171a543dc87bb21021ae40c5849288a73fc43c18ff6862f0c5c51483db973e057c5c6836b063612a434887b921022ce424c431780262e7c5d4850525f22e5c18b801308a62ea20afc01317520f6c3e6815f14510f6e0098b9f175213ec27c8b97062f13945d2415f86360f6c0af8ba50ebe2ce4969415f80262ea436c831b0966192428d84d1173e01d4896815f15be0c5c5cb8cb106aa18246128cc082bf01d43f580af018602fc0af8166862f0c6c1e385e10d2a1edc3dd87bd0d721b6418b84f50e2113966478a2900262ea4282880b174a2d6490e8adf062232545cf44df858a38ca26cc01302fe2d52265c013287d12fe00994388963004ca1944af802650aa256d051057912ae00989f5142e281c64f8a50894f2bb490e8a36894b208480e9227159103ae27a83c701d6498c25240eb95d203ac58044a5946603ac525449f89e60f1c92f87b70f761ef438886b90db20c5a239c057237511be43780870a7e08da235c0750b25107627d8920880f101c3d14317862e178405d841c88bf0a9c4084455805203ca229c5050759111e1aa8cb10cfe1202222c5bb110223b43eb92ac82f722b43d0817b08831104502862d1415110631788f0887f10ec7aa8ffc887718947aa8feb0cba3d7221cd01d0f7e1c84295443380262a1c3998ba88843004c2578ba084f709ec210843318560e547c04433874251fa216c013150e065c59042478026091a213c01327bd1066293852f11f5100e6e680dd1e190fce95a8e36879f182446e43cd9b8e037476d43c980262c1c5f292fb265d0d760098adb16aa20645cd401d8b3a007212bc6470b724f02120c6530ec508de8e39172832314140c84229894619aa0c1c31b24fd060617884f30b5a3174160867c82f31aa4a0a416ba6c219e20aec2a327ed02ce009815c8163004c05980b115f105760cb8a7a826b47e4a474127847e0a8c935403f9736004e0c18012803718940b540138a1200fc009812703d604d417d933b25660c740bc890f018e006c47b84190426028486d819311da05ba00dc03f024e07ac09a8179121e060400d815d05ee13ac340859f0cf61e943d790130e82489c4c88993094e11aa0bcc03f024e04d48cc829d2676060400d815d02f210cc49e4135824e006c28494d1007e004c27584a7026a08a40cf88fd10e612aa09ac01b079a0572093c1810036057409a812712124afa09ac135007e0bec0c0801b02ba0bdc0bc8837127e3004294840f0f6e18fc4a487a705664044090929d205904d60098181003600fc0ae82f709d61424a68896b024e137c4d189a124be04d43db85bf0d961e9c816862511860f3ca2d4135803606044d084eb133e21cc4034013807e0574339850900264fec0c0801b09d604d2009c013024e006c0ae867306ba0f22009c01b007e0574339850929a2004c9fd88368027006c362815d0302006c0bc88210f6e1e9c816862505ee51044a284eb24924a4c25389490c7e004c74d81b082bb060401f801b0482057411b92b32676262c9dc825682bb060400d803f02f213ac28481270f96534436b863f06320acc51786c50bb2218421c8945209217143f9862502ba2522120c181003600fc275824f05de100c11b92b304ae1a644cd84a7244e1fe4255887d0f6e27241208a550c4a1b2c2df88c284af00fc0f58181003613ac284869f280e228c12b8181003613ac2538c170956264a11bc03f03d6060400d84eb0a1226a4a6883f3112607fc2ea93fd10e600d443085d3046d0fce00d81811342269c2eb83f28807060400d803f087610fc20193ed0d3225e4a11899a8807)) (q (ReplayFast.packedGroup 6 0x2e545b6823f069a28f415182cc869b1674407870b0ebe4df45e984b50a360b0c34d8bda859b167443493be8043008405b8175236628f2010c59d064a2db41668bd324a62f6c27e869b0042146a166c59d056612d425d902b1766194c8c787ff1799045617b81118c5a05aa086c4a3089e1dfa05cc0190fad02de3ed80b7129a02e44e788150fee269a05cc111021a269c08a89c7183a1e9480980b8822b1f6c05b8c471299044608686730d41043605b894d063e0434808800e821b41444cc40b7821a02dc4e7410d8222043417e8115246a25da08ac87d133102de27b8c9b016d044608680b70fb61a6c16189ce821b058c87340b782c643944cc89a7016e02e43dc90810f6e1e9c3ed8173139e003c329937d138e40b41598121096a10ec0a8814b234e121a05cd227133102de4d386250fb602dc34d9307249a273a05bc6250636003c4cc91a110fe273c32089c7059a4b4c3ad90810ebe1d4c3dc84510d2a128c227800f13321fb452d831d09e225dc81e85e908d2095405b80b90bbe1774088810d069a045243fd251133121f612a89c090ef0c8400c88578d3e296a3cfc6a51e6517662f885d900321a7c3cf47c5885210d43e2479f8396194c2c990008e6f4ea40a845d98be21e7a294c7f70a5203045a6818b0bb217c442b873690e7146c89085148a5321cc2848529067a11ba294c0190a7a202429448758a52130e261903690e7006429e85f110e614a492f87b70f4e40dc4d5846e90e700642f886a50bb208749f948118b261aa479340c18be203043cfd21d01a6062c2ec85f10b261cae2c08f2081830fb405e80c1277e04b40c98a0f097213b610284a7806e03ca252c5050c91117e9699219204d062e90e85f101a6062c1b7850508be20741b984a515922b8c91387b70f721e9c35b924910222bf4153881515ad129632985d7089e13c47f0820b1f7d117e22f8163094e175c90e8ac70316507c3db87b90f4e42049158ae10f9a13f49248af488bf062c90e84ed08be2b241e3844f094a228439544a5a77e2054092875715a1117e90e879f031621cc56b8315094a1edc3dc87a70d6e227c57e84fd0f9a117c5714873a77e2054092875715f91e7e2eb818b078e13b4661418ba43a1e7c439887515ee48743cf887310ea2b2c18a818a90eb12d4329857f0be212a42c98fea90e71e7c90e850510162b923cfd21d0a0a17c440e86490f9a12e45778acb09fa146c18a86a107da02bc3cf8af690db18b4277932890cb039c004482d9f961e0c7e746cf82ea1cca366d4250a8118360ba87308bf705d4337424782ea091a2f3c1750e6915860ba855c8a8b160426641fb8d9e1b3437586fb03f5133680b8cbc85bb32c426886488597148c9c84185a146179a06cc91f13b6169c51f405f97ea28f202ec83118ae1e5c34085a90fb501565f888650006017a016c60d00ba0b740a9831d01b208cc7118055091615142b5802d006e13340d840d981b201740c28593039631f20c2c15300ba183418e82cb066208bc8c581b10566181c266818510d903660a9805d01b206c2266cca1028a158206cc05d059621c42c9815502ae133402a848b002e00b402f8c4f006e036494c44cd8c1a017416588710b260acc2668145120e21b441680570bf642a2438c69d246921b648390db0ac1133626a84cd0a29061602581848c1b0c74165832c80bb0b2c18e832d02aa055c1a2805d1706030c016805f006e2fc430690bc80bb0acc0aa8157068a017400b805510cb2fc462c92ae90c3194c428c81f0ba23cd2426c2fb260120fe426933b107e1952426c1eb05f616fca5d82130a7e0654426933b0e61213617b862f208a1eac37d93370e6520fe82485c505f607ac9e040bb8a821cc405d82bc907b0ac415487708dc31b843e548378dee05dc36d47a991ae1ea215cc01905721d9439982c30eed0ae600c82b90a7e1fa439884ad89ee327a15cc019063604a415c84ad0fcd0ae614e81ad057238ec38581390db225640784835a8c244da417c5a3035a1dc2362c221222e16d2315c1390c551136a39946487cb3f1c7d3909b1f01004e009832f85d64b8a186c069213d03ae1da803106c9008624e83010d0e1894846859f00422e745d18b95089e03ac25c8b8a81d70f1c276834b083e0f92010c49d0602205415984b9065e0c1c18e802114962f7c5bd825516010086010830d147a03ac519430d861a2db464a8ace861b1fc40d880bb15e603ae20f80ea804329145e68bb916ea13b41a5844f12524df2007c6c5001e28240108b4b0fee205459140218042003c50486c50a0a4efc092880b0eae2d12007c6c5001e146c22684b5061a2d2a226c17716461b1461b844d167d0c3697f8b448027004c186482780264d2a410c0131375006600980188397004c0e5481f80262d0a40cc0132125204e00992fa901b004c847480780262262401c0131255200600989968ffb004c4ba47f38026297a3f4c01313e91f9e0098b068fcb004c49147db8026272a3ebc01317dd1f4e0098bd88f97004c4d247c580262f2a3cbc0131371112e009844a8f17004c566477780262c4a3bac01316d51dce0098b608ee3004c5aa476580262e023b1c01317791d6600989c48ea3004c524474f80262de23a1c01317411d060098afe8e7f004c5f54735802628ea399c013142d1cc60098a068e53) (q (ReplayFast.packedGroup 6 0x31244268e7f27fa195a0eac1eb063a0bec0ca8213216621341a393fd103623cc9c684e709e60b8c45592c480c71acc06b81b305de12fc17d8765062a08fc40187e71026222c66787050e12077c0f381e90df21b8c0318195109a084440d81b90217194c75a406385de08fc154940304c2075c0ea86310afa018c08541b582ea14fa0d9c6b30cf6065c3298e7f011619346c94199833206cc3b2829f0de506ce0cc85ff0eca06cc33d81b50d660a8c11f86b5062a325c34881250a7e1eec8d587dd0de2188c05787e70bc244aa0dac1b30cf64cec8d987e70a7e124431141b38c4606cc99d91b30fce095429f41b38d660a8c0d987e7067a325c29f41b3862a188c2f086950f721c1c147419980e2066434c81b30092006434094bb0f2e0bf434c88010da20bb43cc819704761d642808ffb0d0e167c31293370dfa1bac99593b90ff9066600c81378f96200441e83090dc102e604687990cc9024633d8087011a085c40687d280e301c404880b70172003c15984b0817320942ba80910ff2163c177823f016e5054038829d06520c5491386b508e2508c99087b90f7604948d585b503be1c1c35c816f015e031c0648293099e182c0be81ab0466174c20d93770a56211c01040918aea02e4007823f026e16d405c8091001d02e62ba807105661b6c18480b905ee0a74a1a413780e20a742ba86b50aea049409487dd0ded024605c84ad0ae901c60388471016e119c258408985ea06642d581fc80e301c405c80190aea0c5491387b70d961e9c04485b52676466400782f70c7e08fc93984f7197a40b42c786b1103204dc0fb86f702c2097464b408980e215d4044863f209e182c18f82550ded02262ba92270f761bc43db87a70d9601c405c83150fca078417a8c8509ee32f481686b1125a16ac2d08625047a0914121800f05f20a14084812102c2163c0448091089e06d43fa8223044a10442ef854880e301c400c833a80e301c419e883680e300642ba86db26161edc3d380b9197a1a9440c81770dee1f74038860b23fe1fb41b582a51e8d118627b86c905e218bc0b5877087cf18b4251928c87a70f1c21283e6823f07ac18e933b023e09e623e9344823f1f241d5933b063a07ac34e852123320bec074921d01e200b406182e3020a047c13c8149020204c213cc83304f247b4108411f817e07ac287851101e6138404f859b18260f4a074c4b50f9203a40f5869d063a047c3e4869d08c20dec0748593267603fc47a847d80de039c46c446181d207ac3e4869d063a12d4290811f0c3e01d4a4288e703e32a2c169411f956e15ba074c31d01d20b2419681f105ae13e43e4869d243a12d43ed811f08af01a4315411f83e203c407980c319aa115c6138593036203fe230880f0ffe21a46a340e981d213e43e4869d063a2a3499d84b50fb61214241821f0ab2191c8328e2281d30c74074808501fe4dd40be40ff81d203cc3e480ff01e212cc1d580c3066e0c74419832b08fa2adc90e878f1101046e7968f310bea3c3a07fc0e901e2030c079833701fe046c18e84f90f921a7454692f909a620cc195811f22362174240411f8ca623b416e847f0b2610fa074c31d1106047c061937501d1047e18e8119023e2e0c9c64883863a00cca4e80ab017e4e323e4c333063a146c0a280f114b64acc01787c91b8615ac47047c9863a296c3e448818aee06c243fc62f0c662fb243bc4b90fbe01d443280f090af1b5c98d86d290ab3c7c2fa8f20834718bc0d18678904f13f400c47c990aa480c9b9402f8342193401780f283f7087c89b408f818a14fa01cc4cb02fe0f540fa80d7015220f4047842d09ea07ec08987430f9200e407b9203096e311437447c981ae023c0fa842d07aa02a46bd41fb85da07ec0b047998116024c3cb444b87be1e648a1844a8f3f1e7c3e48fd906fa3e3a3e4c38707023df23cfcfa31ee20e4c7dc46ff8a1618bc29e45d99b62038c7e6445f8dda17948788774853717c441240c5853600642f880c50677209c069879e818b0cec37f845f0bb20cf433593b70f6e1e9c44f866500e3021406287dd00e2064a37fc29b08be0cf432c445f8536117c01f877109860cea22fc33b206e1e9480993b7244e180219dc29b003217c4354833b18421f9a19dc01905361bcc3ee86230bb2049422f873f067a04bc22b867b0dfe1f4a14dc01905361d9418a85f1063e215c359823f05de188c81387b70d62077c2eb8c0901a61f9c3ea8c88853722042f88877053607d443f903706761e9499387768677169c17a90370f4a1eb480986eb203a0afc5fe429b863e00642f8885711020cec3ee867d0cd61b5c09285d7047e0bdc91c829b03be06ac3e4487f90fe19aa440c5f10ce61a7c2f880d3104e3cca43fd4290c0121f62c68c250b2521a640783871ab5203e23087ff073a0e146a447ff87420e7c55a446188c23af41d1838d1f351fb6294852a8a7312148de85388fb7131c8e347d7a5ce21ba3e2c38924dd1dfe89d90488ebf123c72c475b9d82071428644eb89d642c2385d15900b60812228c451144111de27784768bd3156429c45dda5ce0d842f5885e8b3b1fdc45644c989f61e8c95684d125d112ee264917c88d3287c56a8b8f04aa2d3a228cb5115ae32cc5cc434d8d52072c7ed8837059b1f140d8402180421fdc5ca4021859a008400742cd8fee) (ReplayFast.packedGroup 6 0x146c282831f25b106660ae8b630a5206c20aec77302ba2d340d88505277e049440a8b6505ee066497c84b5193a2d7a0ccc19916c605745a687730362263c40a8b6516b610f42d28544833305745a68773036220545b2831f0d3a1fbc19f8a5b188e29d45ad8b0b0f622d7a0aec17f131d04ae1b48c2306fe316a08bc44f0f4a1eac9788a92821700942fd40bb85f64f648aa854b03e10096085812b004a045c0cc806d00e602ec18f82fb065a511409c813f099e46ac88c88e90a0d02ee039831f004a045c05d82fb03d6466448780c711b251140ae93ee833300940d1801a82bb23dc10990db11d9042e095810b063e07cc08b850b004a15041b5801b0856194c7d1410b825602ec012801b02161dcc0ae86010b0a1a6421586530b263f62085c01b0542066410e81ad0faa042a0ccc31f05f6066446981a38ca6067669480e51e1d06662d98509095201942c2842b06d619a438b83a482bb1dcc3b282f109ee12a40d1412b804a006c08b860d01760bbc0ba812b00e21a6429f86cf028f048c115412b804a006c0ba81170c1a0bbc1578581025612bc0f5883f0d9e179c11f843d18f20234657853f0ea217042cf8123204904ae012801b0d9e0874012801b035a02c42b084310bb6089a08bc02500ab4cec00d91b3095e1b3c05888670ac1009617d802505664044167830700aa01a408b85f1006a04ac26f8095023a0a14312924e82570154034802520220b3c15982fb025602541068b16825702ec08b8609004a4044168805500ea0bec93b89052366194c0df80ed8f3e06c202ac01901761a7c01282b3267646cc02a81011d5d015601290110be200d427b91b326760acc05d857b0c12137c07880950012157c24e8147021201543c580ed0c01015627b82a900a903b6023861680ab19a40238794804b02ec17d8025209e43fc168805501da045c1e791f11d5d045e00c869f0175040607980f1012a4a3a076c01901761a7c012904f05a20bec109805521fe02ec30480f10efa3aba02ac025209e0c7c16882fb21fe006405d806900de01d40dc83f3013e139c02a821301da0f3c22e40ed8f52117202ac84327b6069c095911f00e20b343624025803202ec34f83ab01760ca407681eb05f6015401282110136084c2dc88fb214e03c405780190832095c302906922ea167c0218749079e0cf42f8803509ee0a7441982e30202052424e811702ba3c940cc8d1f19fe349c68e8d0504be10242a0419983a239fa02ac1eb04f1009601280ed01760ca402a9271004a07ac17d92311c4600b429182e3033a069a02ac0ed03d60cf42f8803509ee02ec194829d05f631841698055015e030c2e982e308aa04044198149093a045c0aec31b0d261edc3de87a70db241d40b381290eed045e39887330c5e49e2076c0ed04a6045c65c813909ce46ac32982b8822f03b404a809b010e17c401a825309ee02ec00c82f706520bec078877d022e04ac0ae859f0b7208240218cbd0f4a1ebc80986bb02c204240a48199096e0eac48282e3020a187424484c5260e05bc255415d81da026c095809501760ca417d821305ae03c43be80190332194c0ae41998ba2207c3e7415d8ec20ae2095c20d18b21f8a076c2fb0256085c07682108257094c48d81ed05be0b5c05d8329025603cc0778069141e115c06a84cf208104ae0f682d7098e115c07940bb8256006c17d8019246a0ccc15980bb026f0af43c590510fcd02ee19982b3003202ec09b876481770bec198830706660acc91a93ed003202eca1186b2817713dc64f92270a8202ec3dc87bb035a178438386f118c6222a09bc7770aae1802095c2fb27da48d4257872f0d9d048e18a82a3047e404c381815d0e1e1a3c14987e903be4a8200dc01b0dea534440081230bfe0bf409587fd063a404419686d1053a325a095c12303321d9c400412385ee13dc400801b29a24f2491386d10f6e0be415987a7249219e44438758803704dc8d986d100360c7c61885ff09ee41d43d29013244e200200dc801062a1a443dc86b700e20c7c3b387fd23660d44368829d07ae1fe411f86b50a3e1d64092812b096e006a031c32102de173c2679464809315040cb866a807321fc007403580c6066403881e70072086c038819900c6079c024842701ae00e42de8035042a224c09190db23e20ad47708ed707c6117a01ac4270b7a0c0c40d80350baa084c0dc81ed27de0ad42e44035884e00d40d385270a46194415a8ee682470ad46c040398092035c0fe8039015202e40ea812301ee480ca568d8a83fb012405c80d701521a6417e941b1af6470c12340398da600e436b41b381661dda024c04901ae205c0fe85bd036607ac8a6890e83fb035c0fbc0a9017207a63298d9283cf01c403194bb0332205c0ebc17f03ce52ec15a84cb09b208fc21381d70ca60d740ff842d27563a320ebc4cb04ca075a0f3c5bb0a0652ec372948909b220f4312831503ae128c93f41d782fe1d0a0eac17f0cb106ce0bf835c816302c43f480b50ab902e606b80b8812305fc3764063833212fc03182b327460f22031c071033212fc3b282a901ae1acc11f81b303ea0bec03181eb012232bc39f81d503d60c7417d853103ae079ca54907b11b2364c310820683cf436c13880352782069c2938cd1191a0b8c08291f9049a0efc9fe41d78a6207ac18e82fb2166))))) (q (q (q (ReplayFast.packedGroup 6 0x6212fd2bb003109760af89a883db07b40b840eb8a9e03aa060c0c10189095e61b801884ab21e400c425382ba5222126c003067109168c794b90409090e25987db273908f6155835a84770e44088423382ee268a115c1771319089e0bb89a083fb05d451341df82ea287a0ead01105f2048415982cf0e6d041639887330356009433782ed024604120d5c6a70d4617c40fe41058f4a1ccc39882a3047e0c5499086910f721c1c14981ab208a077c3c987870e661cc415180350a7e17c433680190d4e006c17e80250cde07843f4831d046208cc01685d305c607549aa81050e6a044494386250c661d4425b9392844b123c71f42238ebe3faa0dac4b5217d002e2c0800a814f029c236862d09de0adc3aa929e8363106c08840d9822212a47e7405f81b2017a02ac0d700aa06c40bf84328363035c02a82b3044646cc2f381b10ed206d2111d1b30bf5078e88b8855222e17dc2fc8f2883af194c21f41a7970608d2095c029170603ba08cc57f022102b60eb80ad023204ac46d801925ae01d4088918f0b26078a095c019104e069c08c81d7015a0c0c34585c312164b5c03a8111231e164c09541a7803212e40d38303104e04640eb80ad0d16170c4858111231e078e329879e834f00640eb92d7032506460148900823302b40eb882700320c0c4058075096a01bc03484cf0a3606440f184ff090618f433f81a70232312a056c1d700322fcc3bf80ac843b020c0774213876a164a104c87d0409075e109882704120814616801925ae075c2b4858c83af0824109801925ae0eec0eb421381e2082400c92d709721f1c106c59303cd0826104820d08f6084a104c20901e1086e00c869b0665084e07988270606027c2cc420984120024079420981e6209c10490490606166404d820d003203c43ed8539042604645c1421381e20824181820d104e006434585c3012a442c0b992d701aa015c07f87f702b6034c8b38f30841b209c181868b0b3e010c34390490032143c07980950b3211d41314209904e0c0c104847b25ba16640794209904e0c0c079809f0b32190415a8019040f1a6c28d420584f60f0c08841d78222164c13d419f886a04420cec7f71745064e1db859283231e442f4836282e3006402a415d904e13f402a413d8aaa43aa072c36b022103260ae8372818701d43f584b90fbe030c0648205199200dca2f860e8193181c8dd80fe818f1a142f880350ce6006c05080c902220c8407280252022435c6b6865300e6031c0c9816f12da131426885b707fa43341d490eb103e17442ec8fc3091e3972072c0a10be200d433986850036194c3518dbf01c63f9a050c685014216ec2df8191027a141400d86a30ca63f9c07280dd1ad61f046f9413d81420fe40ce910b033a064405083f7019204442f8832102e20814a22813c833b064406481110be20c8425c92d90279064605085bf067e1a14a468321032200ac3e080a3002a29aa0c8c6530d0a067400d415da3764de41bc413d806a19cc0ae40a181421a140c8801b0ca6075c09e82070d460ad47f3819f00c6039406e9127027233f2103c68500360c84012819d027225b209ec6530d0a0324088815d274600941ec88508143032408886850642000c1ab802b01420814476896d027a12dc40e801b03ae21849d1815d907a1d72064c3210192057427d850525b2442a0aec37b184e17c401a8673048217c401a83212022081a064c5f1019205741048035107a4e8c103420989f61414885832102de04ec329815d1e1e34a41c48f0082bb0dec61340c986f6309c342815d041203241bd807700623b6476d837d1dad0576104815d06f603248568653123105761bd832103e60d0c3e2815d1e7d0826190877b041217c401a8673048108261bd8c270be20c841f69011006a081e32981ff06d63c020ffc60120a215020f6c3010d2e1a2207fc3c101fe04420f3c3bd0aee044202ac673006a015414d41cb869604420d8d3a3095d05761d083891e8104460f681cb0dd2044427c85ed036104460e581ed03ce2e3417b8b8709e204440ae41e7839607b437484fd03fe079c8858a1c83ff072c0f681ff17162e1c278815d040e04545c64207839607b437481e710f228720ffc49d118e05720e5c1cb282907f633980348397081c339869b006a00940ff80190036022c32981cb0a4a02a421e8daa83970574103869b0362489c3dc87070f6e1d4c329831f03fe0c54179869905fa07f4285884b054608fc990892d0ec60a4c0ef85090e9a06ac119916f03963c920fec2070d3606c418f82b303f9081e0d882070d3a17c401a84f705ee05740b591b30dfd081e0ae81b1040e14f428293bf024a489c3dc908125a6202c5e042078362057417b84f7040e14149df8125062a05ac3ab8209042608344058b2a8427202c547420d85660be431293bf025a0c7c32983ed0a0a054c1d591c50b26064c448843b01060b8c28884b505b1082634887570f6e1e9c81b880b177d081e0ae807110ea07fe012846e83fb52ec1a841f1a7164aaa0f6c29f02b9079e0b181b083ab16a421e85fc83a32b045e88944837f02340458a98825704ac6328c2283334784a51415d82ba1dcc0d8921d158a066492f8b5c833306645a681bf16ca1dcc0d887b70f4e30743258b5e837f05743b981b10a5221e45b1419983621dcc0cc87810d3a) (ReplayFast.packedGroup 6 0x51409c8013021e12ec38082e102b605643f0415b9b1235dc2478d84821f05140098001027e0a74015810f02b625044a382e902f2090c4a484db2632216c49e894f03da02da0bcd2ab231e0c2407282791f623e9c3c6840b1f31056e0a28013021e089c000802b027204fc14e8179231e0c24072815b02ca39220bcc22700da090c8818233089e128c0c193070f72420424b81651b82377c2328936821f05d4087415ba556463c18480e51bb1043e0a28013027204fc15a810f02b505760bf8a2082b71f6ca3286530ff604ae7e780dd1bd1043e0008013027e0c24251824301f305fc5114079838a3b3a031cef11df60aac78940619dde0bb4775405592d225cc929897880031afc000817f027e051409c80132266015403092ab0a0a05bc190830700f2259c07c864900c501e60308139002644cc09f814500aa4aac282816f060e44cc05782b501f2192403c40f98a0a057428a407980f211dc4ca8867137d01e64cd88671385018e4bc847712e5000609f81450272004c02a850502de0c84899804b0d7e018495580cf00f220748838cb905a20b1407c84df0422018c40e85f10c921f0c8f18609021e35fc6c48d771ae200046c1410f82b2380c7038dff01c6099207cc0610272004c899813f028a015428292ab103a441c0b78321058a0b3c02580630c92145c15a80f9051247f48fd933d0a2503e62ca913f0192022678d82251e01018e0b78321219e056c70481591b1d018609f81450272004c02a850502de0c849c5913280ab14140b782cf226601bc38687db020d009e14e945480270514013801b00ea006400982b300aa174440f83091e310156013801b00260acc0128075028a04fc02a848700c602240308593233e17c401a830903fe02e60728fae811301d48c74063827e0514243806900de01d40dc81bd26860c742918cd306c606dc507406181ee237c13c80f71df60b4c45b4055804e006c00982b3004a03dc00c806900ea051410f81fb268642a446f88b704f60b4c77d4013856a009c00d8055003201a403780750272051409f82ff002606448da8e65231e17ac0304013828a04e4013801b00ea006400991b523c2463c030c6a30ca63f147fb82ab1f2d004e013801b00ea09e4013801b0032015403a8013030e2042009c027003601bc034801900aa0bfc507812b0cce00a410b807500c203bc05e80130b260d32009c59f0be200d427b829d00250186013801b00d2015400c806f00ea04e40a2813f04ba0bdc15a83ab05fe09e4031808904d201844228729260e1edc3d3924b197a1d0c2cf91b50052412a030c19500ea09e43b8829d00c220bc0ec92290db9022617f8019032246d47328421106a237a02ac02700360154342801902720a7415a8089061e02e4337853f05ce11dc19387510e3646d43d38a0f2636021439a40b982ee022615a802700360154342801900de01d409c814504ba1dc432c872904f2018c04480af170646d43f8874281131dc43428729062608d42e986930f6e1e9c988931b0e861bb48da8a6480c7460c8d4848b04450156013801b00ea0a740308cb900aa1dc432c85a3105e09e40ed86dd0dde10bc4d880af0ba6006435182d480ab04e4013801b00ea01a415a829d00c20c3c044806300a9022600c87f30fce11dc27b8741065e46d42cf85ad03861792031c019035a0c3c99c86a90be200d417583270e3e1b8c13c81da80ab093c00c88070eca19f43c582eb08ee078413c83270f3a1d3c38c871b0e3e1dd48da86e70f4e1b8c19b8089205a32f40ee81db0c4e07e42d081af0e1e03e46bb402780c2035c1b6810f004e018c02a8cb90b4620bc05c842d01ee08e205cc1710d464ce202ac063004e02e40bc8055018e205a0bcc17102f102e601382b480c7009c06b836d06ba07d401382b503d604e49b580630215009e159802501ee035c01380b90056449c3a540b9804a03dc6bd80e30d5e02e2013c0d70566009400d80270116091c01281392356194c1b54027804e17c401a82b3004a043c0c0d0510dad009e159802501ee006c09f8071282a0ca40c08027048e00942c082b30dae043c00d8139028a04fc8d5816f0ca6012c26784c50ff23c9420283150016120c3014181803601c4159802501ee04fc2c08027032e006c3668070804f160414e80611bf639dc0ee91a90b261b8c73083b5075e39cc3cd8e6f1ce2198c2a3802718bd043e1b6801b027e0a740308771004a0acc33e81b301ee1ddc0c080710b0241cc0ee91a90b26514436f8e61076a0ebc739810f0dce39bc738808b0336317a0c0c01b05661ddc012867d02720a742f880350c5e06043ba86cf0116031c3da86531af90db60bf801a86d7062c6c94111873204421adc39b02210d5e1cb811080cb0194088434b886e04421a3c42b02210d0e2148110867f107c088433d8886044219dc39502210ce61c9811086630e7c088430989520442181c4a102210bd61c7811085e30e3408842ed8716044216fc38902210b661c3811085a70e1408842cd8706044215cc38102210aae1bf811085430df4088429b86da0442149c3a302210a3e1d0811084f70e7408842798b0a0442111c2231f71029e25180a680bb167c02e410d861e0432138c30f087106d61d881b484cb0e4c225410b8216205a131c50109fd062e07387c0818b062c0624261a26a)) (q (ReplayFast.packedGroup 6 0x1cc526825700fb01f44f9407380e6277c03c8a4b142a130c520408f80f2292c03989df056209c4520407380f21d44056808f13e6047c0398a22811f01e4525807d8ece285203cc75100fa277c03c8a23023e1a744f98a15035a023c3298ed4811f32e4080407d8ea201f46518a230f9202164f9872f142901f63a8869d1946288a03cc325035e02b46548a4c80e7292c52682eb142a0a9442d8a4080db00640478034804f01cc00d850512820c6c4d0807d004e268c036844f094613c497f825d068202dc2eb8691155620b2013c01b0a0a250403c825d260e1edc3d384b5004d01f604380851346006c2828941096a01f40438085134601e600d84b5257601e2042c07900e6006c282894125fe32b412e81ed12f901e600d850512820c6c4d080b70bae1a443dc908100f2268c036844f0946124c41684f1041501e605b801b134214144a08079093a12cc072834309c901e64d080b70bae01cc26884c5099e01e4229882d0d42111c1a14079803614144a0831b0d221edc3d3807309a213142678309004e0974223851a80e7006c2828941063626844cf83c700f201cc05b85d708461a4463b92470f7a268c07284b3105a123427a871280f3006c4d0899f078e14144a0831b09ea01e405b85d708461a4463b87b70f76268c38886b9082a123407284b3105901e64cf801b13420f1c2828941063601e463b89a280f3006c2828941096a01e403ec25d260e414c0134079803612d44d092d70d2e255c04987c3061203946d092651b6501ce00d8079134612d40394079803626844cf83c70a0a321c4a04073810e267c00d85051282133c05484f525ae097498382f70f6e218c365862502c2042462a406d9346006c24e844f0a0a25044d084b901ca178a013c01b099e40b4822862512fa048462a4001828a04e40098001027e0acc0148075004e21ac03c80b7010a01cc036857b040e146c194832b0fb619241dc8c5509a60d6430e92c705c60d14040807d1ad9021603a886b056604e40a287d9277e00e42e88f19094643b203cc013000200a42c0806d00ea0acc09c81450ca64efc28d869b0ba23cd422081750f4101b6014806d00ea004c09c8145027e194c0398223080a472a039c3a9239500a613c81450ca6463c01485930272088a014c0010026051439e402782ae05541a24001805202140008013028a04fc00884f500e6021c054802702ea05fc03c815d23960d241e987392026528203cc1af02fe05d427a829d02ba0f1c50681b725ae07f42eb8cc2804f00a4000807912820ba40134079800200a409c814500f2076c0d74079805202140008013028a04fc14e84f9239213e40bb801109ea1f6c112821f090a25f417b8641062d01ce00080850052004427a807900e6004c09c8145027e0a740e287db03be05d40bb822512fa08ac10f826305ee0c5a115c175045606bc1b384a319a2299a112c17702ea004427a82ef043e236c0d784a30226322a10fc51b0fb613e4242862510c64c1c18b87b90d2e1adc94380b683bf000401481450272004c042801100f207141d4821f12820ba428d813f03be05641198225128d08ce70e8df7091e385a112c941084602dc34b894f2616414c99a41df8fb6087c4a0851b03be251c1e38423016e1a5c4a7830f18ee4c2c0d787b709f24c5210fc17f011a077c2128a2083bf367c6d2848f1af1071600080290026051409f81c5239606ba0e2c1c502ea00a409c814503b708ac32984a314cd076618d817725fa0c5a0e2c1c5043e000401481df12820ba40428013028a04fc14e893f03b607444a0845b03b24d8445341d9a5ae076405b421f828a056410f41df800202140148011028a02340ef821f88c6194c6d941df800200a409f8145010a004404681db894635ca0ecc85b128d071609f8145094603b203cc02900f2014403b802b028a04fc8568279061230ca0d7c0f90466252207cc17501f10046008817f03bd03b67098d9a80f302140098145027e1f6c03c80b9806206441b04079828a004c3ed813f23720514009851b000201e434b80b880f3051409c80130002021401480ed03360cd441a9461268642bc23c8223061201e2076c51b053a03b418480b90d2e194c7c381af02fe288c0dbc3e7145106be00881cb129103b628d81a70d2e164c07641a782ea05dc68940b98b260c2413c83e4805302140098139028a04fc03a806f00521fdc05c87db231e06442ce858b0ba2066e0cd81a71ef60aac7e641a785a60a847c2419b9f5a3dbc11d8fa0832313e42b6410f85b20ae47bd40b984be02b42c9827901ee463c1118cd10f060d8c05c810f032e2c6c0078b1d033e4172087ca891506175c0728fb481733a5c74982ab1d1d00a603a81450272004c8c780b900d201bc0428001027e146c3ed9465021e162c0c880ed2352164c304825f0052069c0cd81770ca6057c43d8468833705dc0af8a5908a2127c234406780ce1af41698c7a83231f6c087858b0a36463c3c680ec805300a4474903081db194c07640b98ca601d40008145231e1fdc51083090171061e13c8222821f13e432140858002043c009814525f2135426984cf00d201bc03a84fb027204fc0bc8a0f066e02140c1848501de020415a832304d609dc17141838fae46720bcd4650569056e28d92f9099e13ec8ce886f0cfe1214973410f827e) (ReplayFast.packedGroup 6 0x6c3428019062204da035c17101ae02c418f8013003601ac0b1806d0d0a006414e832d058e04dc94281c304dd01260588125235602bc009801b01ae05c401782eb027e042c02486d7082e19aa024c23903c220a4024413f8026006c06b8171005e04fa082c0130036035c0b8802f020a04fe0d98784820b04fc0824171804a02c209fc10b0e0e1ee49a8410b81ae004c00d8685003204da082c0d70026006c3428297052a06b411f40d7a36602c2063c3dd07c2367205acf0f05423bd2058c1ab282901c696f803f8062129a009c1a3016205d4038810b0116004c01f94bb0a7e15840128733018e361c0c58dc9016a0c8c828860c818f05d4399807101ba0004199891d06460412058c01300e200fca5d80252366031c09b80b101ae0374329836b1b9d035e03880130be200d48d980251b0e062c6e480b503fd02c603891b3004a035c15e815901c61b5c33e8e03054604fc76d407180e205c4120407182fe004c2f884610069004e412807106a2004c0d14071904a01c406b831f063a034405880d31042372a191c2b323664e8c3f440bd8a3a1c9c630406396a62e6405e89a306460394329806315b20c840f98f00864702f44d18b990e86141440e8b9106331094124c6531e1d02f63a18b530a0a1a1456c8249103a1f343ef80751722138c41380f1174a02f464f8c85163e2a1404d801e84931d0c1b78b9906e603943298f00833f067c17180b683db39cc13d823b1d1d072612481c90a19050e0f680b6811f1af40a1808e86170cc4169823b1a6d0bbe3d084410c5a22c214fc0310bb9089610380b700361e04159829d10d61a7400d865306123fdc2a1928c840f06ec10382f718e21e9480987b2840f0bdc6388bf90f4906ee10389bd1322489c3db87a7205a492431289b70376260414f899f00360acc09084b5044a121a103c9910376260414f899f00361a6c39189b705de0c2c4a241bb85de25140dd8177133d06ee1778945003606ec4db84b50586081c4de42ef80360a7c4cf8815137a13dc17b899105de26041598225081e05ac4db8625096a31a2177c01b13220a7c4cf8315102a4afc4de429f853e264215bcd4f1f4a09941478fbb094e4b7a10fc215010b0c644ab821f12be02141778955063a0c7c4a88cb31271021600d869b12ca4bf415b831b193a021449c42ef85de296c4a9421f8632255c1778953064624e498387b70f4e006c15984b50242052c0a88207009a25948168625043d0c8e325801a86330a7c4aa42ef86320bbc191896509ee05ac4aa4323803620544aa84e912710c6600d86250c5e05cc4b24317937a024c4b24313a77203443298d6e857b022c00d423f8f1608fc15e42eb8d0a1f52118c1eb113608c2140c7a520264d42137c4f726a21edc3d3907510ad09b6316800a84931d6c745405d80ba173479642258036089425c84b50d590896136824904de306401d83670a9e0892137c28711b60542124c121003613e413682f905020544124910b1046052a136c01b23c613ac175826d04de1f6c62a42eb80361e0417c82eb0ede466400d84eb23c602dc06985cb20560ed439542eba162528a16ac62d129d0abe15782d485cf0b9c1758fb305423f4a175c33905723e72173cf891eda0b647bc42e3867a0d2c01042e182ea017a166c2e11dd904460888f751a720bc47b3411185c604441668f9885c735141558d5085ab0b547bc42e19a3e0b3477b42d59f3a0b346aa42bb8c5e26b2047c08f15010abe15782a105be34fa157cf6d0676352a152c61308e6079a144c4b910820eea13bc2c9058a4d12138cd5d05be3ea2135c177197a057a134d1ff0291099613282a105be350a132cd4f06763dca12cc6912482198212bca8514e6275c6598a5884ab19fc9064127944e2e745ab8add024e003a127d39f050e51842c840b98b1605f405c42478686067c5c742438ad20a2a119d1e50b1603ca0ecc1d9035d006600c801a83ef03947cd41b18b7e1a7420340638bc202d4a0f874703610186031806105720d5c77c4091858a459201fc0d7003607dc048817f007e10940d58f1083ef00940fb801a803b063c00e40cd84b23892050c07b019e0284066422b8a764b7a113cdf10cba3752022c17500890896668843e8447518421f421fa90231520fed06306c907b60bf81fc83bf35041508d4c83bb3df47d182cd1aad05760ba815c83b7076c17682ab1f1d076e7f582b91f0d07160e2833105e23bda0e2cd1d05a6347a0dbc42302c3089c4a3415789164b1209cc0e50a81000e00183648203051409d844c818b463c3e380f0811f023c0bf895a811f1994047802102ee276c12a864b153a4c6454c408f811e1efc39080c5054e29da062c2e921be05dc06289da811f4edc54b4085824a4efa03ec76f236e1c94380406580e605fc4a4400b80e606bc3a8800b14961a7403292b3010901963a8800b149621ac13c80731292019434e89df00fa28b40398949140a065c15781dd0dbe1b9c37c84410116313203ec073129252ec9dc8a3913e61034520400b8ea217c42c0800b13be01f45168a05032e19dc52684fd02e6315c34182bb278a46fc74f407d8b0201cc4a487510d3629342d384cd08622902005c58100e625242f8875100fa1a6c04789f30632002c520408fa67611042e880bb1e4501f6959807c80e701e4525808f1446))) (q (q (ReplayFast.packedGroup 6 0x4e03a815b011e174c000801310ca01d403780690af60a4c0598c5325be156c04b82370f0a46a431291a3046a02e44508258817302e40e08eb481730dcc0d58eda816701d40348373012b0e2c04a82d304763baa04acef705563bb2047c1f5011e01d43c6806906e63c5c0a38f0a811f01a403a8373024600040fa8069011e08b4056906323f602ca047c001002621940fa8069011e034c05c86a0811f01d4047806f00d20dcc030836519a200042f5843e811f000400981a9098a133c034808f012a09fc059c1bd08b9023e03a806903520dcc0fa86050002004c26884cf01da0e0c0de855b08b9004e0fa806900ea06a41b9806f01de004c04080bf011e05a412f80b3026a035c091413583ea133c30492ad23620644191812103f502ce0ff820309aa134c26791410c0a4ab40c88121016604d410a830481af05a42e9860f0b3e035c0fa816903fe0c6c12f905504d5035e0d481f501de004c05f816903fe035c10188c51441035e03a80010562035a0b4c07508d6056e18482791e25048e091815b1f960bb47cf415b84f60b647d541239fd23ed41698fd4811f023c03a806f030608cc03483730b260182074c84f03ad023e03a806f030608cc034837300c2097c0fa81ff00ea01bc0c1823301de004c040806906e6182441a819b0b3a40c48e68309011d004e07781f500d201d40d483730406133c000806f01aa03a40ff825f02b618249568013024620d40cd859d023a4744127939f23f5056e0008653218103b6009806081d306a4034820301de035403a806f01da060c074815a824705f40c840ed80d201d40d484cf002603b410180ef01aa0004037812327461de408e8297015a0c048984123800201d43fb8123033e0a5c05680f70b260b6a091c06900ea0dcc00082930436047c1c485cd01ee07b409181e281db06a4034820301de035403a8373000201bc0768293043603a499d8653007217440c1823303b63f0a076c07500de01a4076818302b705f40ad829681db03bc05781a90406133c03a806f00d2004c3fb802106e6289c5ce819f06360f1c07280ed1f3249640be830302d103b60c88ba3071a0c0c07641a980ea06a41c781e1039a0d64000828b0ae6088a1c8d139044642a21c7c37503510e361c68ba2835306a41a0807506b208cc1c5438d839600821c5cef91e0a0a84777438987123dd47b482d91f010e261c48f9905723f1a1c4c2a106723e9a0d4c34100ea06a416982ab06b208cc77640b9a1fe06f404840138172004a144c289002501f603e8012870f21ac00941918322004a1c2d1b9002506c60d880128187030c00941b5836a004a0adc15b00250e0e8db80128307060c009411f823e004a074c0e900250e0643b801286ff1f24009437d902a004a16ec2dd00250dee264801286df21c4009436d8fb6004a1b5c4bb00250d76252801286b721cc00943599016004a1abc7c3002508de11b801286a31074009434d903a004a1a2c83900250d0697c8012866b192c009432f90de004a192c7cd00250c8e29b801286231e8c00942eb875a004a171d3bf002505ce0b9801285832a3400942bd87da004a152cc4700250a669648012852f44b40094295a266004a149c78f00250a063c0801284df442c009426d8c92004a123c701002509062878012847f12d4009423989f2004a117c4b9002508b634b80128407141400941ff8d3a004a0fcc69b002507d628d801283cb146400941e18a2a004a0eac5110025073627e8012838713ec00941a980264be403a880b035208ec77b41a984663baa0cfc24700420cfc5ce4181829600040a441718b2e02b446b414785a63bfa09cc29925cd04a618e9231059205141964123845e104a059c01309f22272058c0b10166355c19c8d6281670d6c19d8fd881633e3c6a0828f1ef9012616c82f51aad00d601f81e680370b8c0cf81ba80331c54009c01b0026006432a40258f0a00942e4402f91ae46fa012c1c1039a343a00dc049063602c401785f1006a0bdc009801b004a4cec05993090f4a492431b87410e9e08b430140b3a0220b3c15982f90242075414281e50c4a049409d902d01e21e9405792ea809302c401782f90be200d402480b3205a18940e1826c816701249b08732805f17c401a82f7016201240178733028e1cc2017c5f1006a02c40178025030219f2017c5f1006a00bc08482c30be200d4059801300321b4c3bb92270f6e1ee43d39081205a189440f8ca5061204a409c8498805f07d42f8803509ee004c00d876d0eee489c3db86cb0f4e19c465e81f9005e1e12059c0b1004a05c43d786bb0f4a404c2f8803509ee0bdc058804903fe19c408481e101661ccc0918730816717c401a84f702e21ebc35d87a5202607fc338810903c21eac37d82f70636489c3bb867d0c5e080c16080b3035107fe04992270cf9078605882f900920acc80882cf185d05c61ea80b10be200d4822902d24924c6c312817110ae18dc17c81c385664a5a0d9c5ef0c2106b630a861301e203cc23982a501fe332425b83f483570b4c76c413f840a1dbc9624137838a348416f8ef88217347c7828293038a52e47834105a3ee1faa06bcedb1dba09ec76f406d8a663b6a035ced703823aa2024c10b0092167c009801b02c601b41408cbc8093004c06b8019009201ac4304049809204fc08280d70026) (ReplayFast.packedGroup 6 0x42f422e4165845e01e4062821c822708bc0f6822f047e000c07881130a46370c7574113807e0d92083c23f045e00fc97385eb23c205042c182870fee03ac0078b9d033a044c07289028007059411f822f000608cc0a2810682cb08bc0a2823f000608cc0b2818981e2079c0d6918b000a183a0b2c23f028a07f2083c59303d9000e083822f028a03cc04e823f06ca4b7c6688003009301247924127833a2d5c3f88a26820f051411780c503c501e61178349018a01e40a281e280f30d240d5807907060f141ff809d012e23b40c491cf045e03140f1823f00d2050409d80e7141e0a540839465058e0b3c16b80eb03421fdc196938d0f0a049c12b819704c20bcc58f86ab164901e611780c506720a8477d8079045e0a840d580c50692078c09d8e3d045e05141498141047e05942a6939f038a2c344668b69055a18cc7a141c5a35233440e24165845e05141498593047e16448d785650ad618441168165038b3d141468ec682cb23345b4931916dd01e6117823f0356031419c82a107ba0f7c0e580e11f66368c09d80e71c9a164c14a8ddd02ca01e20d5c22f018a08bc118834903ce152c11a81ab038908d61a48264846308bc06282310b2608ae19c822a846308c40a0822f018a01bc0a28339054216ec2db85bf05024cf477d823f045e20d48d7824f0b3a3f0a118c22f000a08c4062833905423eea118c22f000a0a841218f0283fb08bc07891db045e01c40f1c1e305420cec68e41e39a360b7c77540eb845e03ac11a81e301e2462c0f3822f046a078c2f8803f03f903ae0758231045e08d4173918d03c508d62f8822f0b2508c611880eb81d6078c117803106ca17c48314231845e08c40f182350bf23bc4150918d1df508d6117823103c646340de42318be2164a115c2a11df5089e117814881c308d411382af047642fc0e192df006e4ab411580e103c908ae115822704623e741788fc8846308ac113833104e1038611a8227055e08ec85f81c325be00dc20084dd007647841158c810462092c16f8da301c208da125cda902b2388211dc23b04560b7c178823f1f9108ee11582271f3a0cc411f8270846f085463d80848463090403880f3007e11d41f791b08457089c15782351a96355416982712292301c64082371ace09041188037045508de11382af046a352c6aa82d3036a09c211ac227046a352c6aa82d91ac108d611a828f05be3eca11acfd305ea3e72118ccf702b23402113d2651e59000e1b9800306e107de11f829906e6000e291800283bf0ecc2c541dd845e052a024c0491a9a0a3c7d141d783ba07160ef833b05be3dc20dec21b1e0d067e15b819f1ab20bd47ed419f85b23c9a0b6c01302d9063e304832e826f07fc0fa410b826e042a0bdc17b031e353c1698d58831f0cc41788fa482f73f446af82df1f6105b6062816d1a423be416f8f0482db03140e240bd8472070c8f24043a27a08c201ac23f03e9001600291ff006a00140eb813b00fe1e44106403580fe00140eb823f0276399c01a801b03ee08fc733813b229e010a01ac07f000a05c40de9039006901fe304800503ae08fc09d8e6703ce010e8cb80b0800b075c12081d5017a07fc304822d033e08fc03f818f00860012087cf951ffa0ce47f240058282051411f800527de043c89e8d0b08b9043e087816d19320a1c0bd845d02de0c84a1e416d82da35b404740438b3e010c2a986450c360014148418f817a067c0c7422390360dca0c7c6090ca602c203fc0c503ae08fc05e819f0c0a08b430481ff03ce05140a0806f00fe043c3fb88ad050e306c1428653049601bc034828728ce306c0c791470af20b3c42c8cd3287901fe11f859f008608b412081d50aa6191403f861a821f043c111833905423eda111cf6f05b23e3210eceed1de20b6477541ed818a079a0cfc19f03ad043e7eb810f1f4102f60f681d7017a164c0f3819f847e399a05ec0bd09ce23040f6819f0b26075c0a0801b1b4e086e77682b91ded07ee7d18fd905723df205ec1d7033e006c0f6823f1cce02f40fbc1e70a96419c0ee40bd833e075c120816d003607b42c981c103f217340eb81ed033e006c120816d0b2607040fc918711ae02f4a6182791ca23e6c7648de1234a3f520e0c15d03b607da0cfc1d7037a07b40e081e70282067a03fc07f043a0a420cfc1bd03da075c0e081e703f617340fc806f028a4cf43fb819f05b507ee05686a1037a07b40e081e702e2047c18682fb015a14d40de81d70382079c11f8145209e0b3c8a393db08b907b69328789231e52e405841d783f6164c0eb81ec83f7075c30481ed848a01820ebd0b10aaa0fd446081ed03ae07ec0fc832b0e5a17320fdc8c103ae399c11c829706da09520ebc60903ad07b690588c102a1076e08c814283af069c07f41c1807e1e420dec6090b2506de0d480e506123e620d5c60920cd06a61a3833f0375058630481f482230444185811102c234ec1508d46834f1e24122419b82ba05a40728fc083234b7c075803b02a1060e815946082d305742eb814282c3044416f833b1ed105760ae816082b70b8441841478b5e02da09ac1751489033647f80cc824700c402883a900ed0016002800d00ed03b65108431144d035e1138de8817f0d0c1a380b6817302e405b81b7037502e6008842502b902ce30488d71805023e0d382d5035d)) (q (ReplayFast.packedGroup 6 0x8bc0fa836b06da1f7c009810507021fac1c3823901fa335401585890b0e181c00e82b50472048431d402b847200441178013020a1fac07e87df06da0d7466a8087015e097c102948506920da4245805708e60d3c0be80d50192049424290690b3e189418386910f6e1ee43de873b0f4e420436c849b295e130425e867507d628fa012c011070e009401587f704b900ae6548011070e009c136806f07ce268a012c011045a0d5a008c025002200ac0fa803b0052044407f8609065e435c8588030807752e48c7913d002200ac0d3832f0b7e04fa012c281004900c60b68067043d00960088025048a01fc012c03b002205b40288071216206a401280ff0062162c1b180770f0a1564026804f264a07240e7825b13060d2c5994025a162314c8ab856b004901c60288011005601f4038816d006201dc027804d08ba436c3e882ff0b7e099c0c3407180fa00c4038407d802200ac02880ff031e05ea028c01102da44f48ac812303a6478486d812123fe053201dc011005607d41b6836b045a00ec123807d00a2052c1c2804d00fe0dd41c8407f80220252028c16d202a04cc028804b036e0a540ae407d822208148ef814e8077004403090d300764424038c01106d607d401581912362182485c406182da0544018926c805700440b680710056018405e826f03ea07fc0ae830901ca3be2015c07d005601fc96f808f0386058447681e0811f01f4015816d103601da03fd163066a01f4038816d03ea07fc3c6939701b205b40ae8309081501f6085807180e205b4a46837280e301c489494b90d8d01c60b6822280df0ac4154898c80d3038c06f8d5680230044034806f019a04da037c011045e08fc03780b1033a079a037c22f297206d40898011a32201f40a2823f006204f4034806f00e20044124824103aa0a0409d8093175a0a54a05804b00fe460400b407d80d201bc03880110492194c0a28281027608bc11f80970c120ffc03f829500f901fe02580a080230924329823f045e01c4034807f00de0514140813b0022077c0474097812e0b641508f8e812f3dc419c8fb8811f02d4780401183be0ddc1ba9461021e023c1a5801101c60a542738db4811f06ec0478f2d052a139c0634071a32201c40378069028a0a0409d822f047e17c4329809304060a540f281c303be06a42738dbf1f8a3e5c071829b0891024e117823f00fb05741a3814880e308bc03481450502464409d807104062eb40f8829480e33e94072815c80df01a4117823f039a08b40f28445049206a40494069845e08fc0348233000601bc8b18f0e80df031403c406980e20514140806f00d2050409d8003045e08fc24e81c3109203cc116807d0fa239cc04b85d10fee24442ce809f02be2c7c27881172495025e037814102760514117823f050e17ac12384d707a25194507407d828208bc03780690276051411f80e7012e0cdc04e877928ca040426b807d04ee06e4127845c813b000c11f809c81e7000c117823f06220dec2678445066e519404ec6530ba216747f24071845e03140798163013a08bc11f811300e2065c1b24113845e044a0b1c22f047e08cc0c4822f0486044a09bc0b1034604da058c22f03ee02c209bc137045e08fc0b181490502194c15981d700921e848f091d90ad61f3a0b1c137045e08fc0e1820303ca194c0eb804923c24b7c304803701c2085411b808501ca20ec4df862d138505260ae81af01ca04340ec8940826f08bc066823f28c242bc1b8883500910336117823f038608b422281e48127008404980cd026e05245c78357069505260a48a37070e0d2a0a4c203063e0ccc96c81f4826f251c4d0837d02290336049817f128e080c152899303ea07944df82a7093a073443689c2812705d40b180210376033408a81cd0d8205940b982fd010a024c1b7828112e20acc9048313178e0b9208ac225138503360b1815c817307e40fa4021803608bc05c820306b6006c11780b904de0734271820305d60b8c0928021019a04dc5f3875717bd00860dd802108622f3c5e4811516cd02e600d822f03ea02e40fc8149037600842188175146d05260668137026a02da09bc43d040e270a066c423084a02da04fc0cd1cd1020e9e890bb0566060a040c5cb0f42401a03dc02d023e03c4077807b0aa21c9404081f5076e064c2c8852d036502060ff846a80f700b407880ef013e000417d8281065a30e42a581aa805b052401680d10102086403d855f251e039c06a8057010604dc0d04149805a0344040821900f6157c94780e701aa015c041809f0a4615940b881ad0b2608bc0a4820902420d9a0d6c1ff0c2105c604f8171026f0acc1404083813e0bec62c8083035a23740b88137000620120d6c0830ace0b441a28593045e0222041c09f01060b441a281a18b261634117915a8107020c05682fb11ba152c2e38137045e1642041c2fb03de23742d891be805b020417d811f063a00b40f593b3010645549ec408383d60c749d191551191020617d8081023e07aca21821104e63162040c2fb01a218a447780f30106020410b81a1035604dc0a28280835705c42c641a18362084c1a8419d86be065e668804882cb52ec36080a8816352e493280b08227078c1664079837a08ac10e4003845e08fc03c800322c601c477a4003800608fc117811300d205948f090eb0a46) (q (ReplayFast.packedGroup 6 0xbec8cc81eb0082010c014820c80230024000822f047e1734054801105c6194c09d80e1003a20c2008c5cd02b603848c881df0b260b9a007c009002a4f442a680310c890036015800e80030034009801100020ccc3298017001202dc0fc85cb01a63fbc7b0801901a237b4015823d204e19749264019801a194c00980110012005c2e580d304060b8c18f914b026636ec0ac8e2c802f003400980110002466404293a3066607e40048013016e03dc5e389831012262a008c0110386078400680130012080c00b80d3006a320a00bc31d00220034000832d23324e8c19982030386004c0fc80090032062c0c680910f0615c48319065030a191c00b4019863a00440068001065a0b248cc93a3066613440fc8009048e0cbc2aa907110ba20ac16592830c9e005e8b0843e802300340098001066607e400480170022080c0108d6d01a246640ba85cd03a2017c6d44017801a004c00093fd09ce0af4329882301120dd48604011801a00041998017000a38dc0f4800d0026000419981f900220bdc1ac81bf014e465464e401786b207a4006801300020ccc0fc8009002e38dc05980e8802f00440df82f7014e3274084812503b90036006801f002e006486d92c4803f003424580fe80330acc0224017801a081200ac52727490036027805103ea07e400485930106014c8708a8b002e404400680190412436c00a87df07ee013200ad0110012164c10490db049a0d34101858d0a5e2a2c0fa81f901060054165832f224e0fc40234015801202ec0168046801b014c0048593009e01440fa81f9005e003411c88bb041200fc01b803d042a007a006c04f00a207d4004859300a6005c8088a8b03c2080c10490db001a00543ef807b007e02aa00ac00900422012006c009001a005408281310042094200bc31d0652005c0a740538012013c8ae40518ace00249a6404f8ad2013c429814e809f00ec385803b074e002405c8083064615a4159818128b20de2026c11b00721f3a00fc01f0152435a023cc0d0f9e0bbc11e4045a7460acc01291b3001200d415980252366034400480d3008a372c06e8f0a808b00241598025016e404418382cf2366034419981f901a60be401880450b2a18641418109032a011c6e98deb0cba379a023c33303f208f434787b700aa13dc1e580470109011680882cf05660ccc0fc800901a60be40188fef1ec2197c32e8ff9200e51c49d34035808a172a018c23f006a0acc81582f90242060411c826f0062520c4114031806200d4159823f024207d40c091990ca6005a01ac23f001207d402686a0806300c4090823f009e00d40008060809f08fc026c36d04c500d6090823f02a20acc01a80090d4100d601d823f02420024152804d056600041348034809b08fc152803b001240ac8c78333006900ee0048592806b05b40ed815d01ca0c247d34031847e04841b68384805707e408a89c309ee0bdc015834d0406251c16192ff10c6260c8a989be805707e44e182f709ee00ac4c182b305f240444c982cf081e05ac95289be8057002405b8119061213dc15d82a31325003e004800f0056260c52d8653063a034c2e59008805700ac4c9865305463d92015c29d0566260c4c987f9192e26fc1528946801f0024007803503ea0ccc1ab8145018a164c0cf400f8012003c17c82b32022194c1c082cf02da031411f80030332164c0fd400f83f20024015800f1682030427b82f71406218c98392ff0c4a1edc59d87a7047e4a4465e816d1666167c60f402b80560af407780f1010e004c656823f00160b0c5f0402b815e00ac0048b7516ee03041618a128057002418a83e9257e291c0608be6804b0e040b6401783fe08bc1c08025002e014c3619269040646cc18f8341065a0bec054801f21ae03dc3c2802100d9007e0fc81ff00b9005e012822f057a007c0a880fb0262016c02c81ff045e0eec2a78151057a0e040fc80830b1a00ac1aa802111ae005c6f1402b81a6042406b823d028e029c06d8635038d009611790c0803f0e04117836b009a208c00a80cb026650f408180f50c7207e40ff83b5223a0e1400f83d5048e0e0c051820f0e4a46fc996878528c202042018e0d079a0d4c035401f804202941108d6d00a9005e069811b028d004618b808b062e023454e4009805600441c38017003e00240128a1f06322882015c01f001200441c38017045e07d4116802514520bdc015859f0b7e32f44eb87a50f5a022c80986eb0d220afc100402b89ee08bc1b581c305ba0fec07c8349089e1d12012c175002d007e0bf80168013194c00b800901c63c3a004c01700220e1c1178203068209b400481e90ca6139c095817f0946018a004c01f0022194c00b822f004a002406d4025a1ae005a00fc0170002068a00ec06921fa33e200bc011045e0e1c012825f07020a7400e8653002e0c9401887930f4a007c3dc9081005601cc01d844f094630745238fcf09e224da01dd31702bd00ae0088387045e097c00e802b0fd602bc00f87bd0db2194c0098105295e0494113811d00ae0222018d013003f4c1c0398b272632528200bc011045e009400987eb0702007401581f506da1f7c08283870386030c00f85f3013622ec02b801702f2009400e802b002208bc0e181f50186069400fc7df045e004c082891309da007a015c011070e0ad41c0401d8022) (ReplayFast.packedGroup 5 0x60004004835b000200140048203001a000c26884c5099e050c0ae81690d1a1edc3dd87bd0f4e1ae4007802701da20b418484a3001600c44fe904507b6001c50f844706ad001e27a83c7000e1234389400f800a0024101800d02d21a343df872102fe0c3c00780650062008c49e400f800a080c004816902ba000c22784f1021a128c105882c801b05d40028177004d001e1e38494800b000c0008009052e000c002801301fe0814056876f02ad0016001801302da04141b680f10fbe00040048005047203f414b80ad19a90016001801302da041407880250fbe00040048007030200cc002827d023a09d402b83bb1176332442f8296800f000c0b6801301e204942bd81f5015e009414e8009000e1894007867f22d245ac0e68325001a0c3c1748327061e1c6438e86d50d6e059c114800a801b000c00980f1015e0004004811b024d001e001801301e205b43ef8005000e094c6648288800f000c0008009052d0016001802500020ad2001c0070ca608bc00a813b000a000c004822f231e164c0084005801200040024003800200240018005802601d40a28593018a041c03c4003852a012c101816f058a2eb40018001001200141a6800d0316005c11f86a1053e45fc1234017840600141a6918f0ca60222006c009000a080c14a804b02de2eb40008003019e026426f85c50d4100160068009000900361018001001208bc1ad4003801a000c1018bac8007000c00481f5045e00642c98016803346440fa401783ea08bc008c0010012070405f815c801b0034001c01300063c42006c1f5001a0004004822f002246243b5819a80230024117859304f24002006c20303ca070c00481f5045e0016329801b1e1d00060088005000208bc11f8009001a0b8c15e831f025e04b409d8653003207541d5801727161f1c1b081d6802f080c0a990f709c2158c22c85270b264e2c1b281e6801b007c00e801700220014000822f047e00243b5859319a2424400680351faa3d3432d8fde803f00440028009001a034c01a8fe0803b07e400cc333002f194c000822f0012164c014801581620122008c00100060922002c31d05820014008831d000208bc1248653001a0b8c0f9813b009100360048001045e02fc006833d026900460008007845e00ea002c005000208bc11f800900060dfc99d8c43023e0eac1208155000e309c00880eb02720b2c2c990a303ce04a410d814101ce369a008c5d10ca60052002c001045e08fc004801100060dfc99d80050ba2194c075801580723f92008c31d000208bc11f80090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32352 : (runProg 6 (evenMask 217) (s32352,get4 s32352 0) p32352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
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
  intro h14 h16 h20 h24 h43 h60 h63 h64 h76 h78 h80 h84 h88 h91 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32352 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4202,(R (R Z7842 u59 59) u64 64),(R u1 Z18 1)⟩,⟨(R Z1119 u24 24),Z5238,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1974 u104 104),(R Z6000 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7229 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4450,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨Z2183,(R (R Z6474 u24 24) u88 88),Z2183,Z2183⟩,⟨Z3198,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),Z4616,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1533 93),Z5568,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z6759,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3570,(R (R (R Z7658 u24 24) u59 59) u88 88),Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4829,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1821,(R Z5700 u91 91),Z1821,Z1821⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z6971 u24 24) u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3773,Z7748,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4234,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z5260 u103 103),Z1167,Z1167⟩,⟨Z2032,Z6134,Z2032,Z2032⟩,⟨(R u113 Z2934 113),(R Z7267 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z292,(R Z4498 u91 91),Z292,Z292⟩,⟨(R u20 Z1415 20),(R Z5483 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u43 Z2244 43),Z6542,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7562 u59 59),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z501 76),Z4668,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1593 93),Z5603,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R (R Z7674 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z930 u84 84),(R Z4851 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1837,Z5733,Z1837,Z1837⟩,⟨Z2743,Z7002,Z2743,Z2743⟩,⟨Z3866,(R Z7773 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4336,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1261 29),(R Z5285 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2048,Z6266,Z2048,Z2048⟩,⟨Z2991,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z331,Z4528,Z331,Z331⟩,⟨(R u29 Z1477 29),Z5519,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),(R Z6594 u59 59),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,Z7585,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z606 76),Z4773,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5630 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6846 u59 59),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3677,Z7699,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z991 20),(R Z4879 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1869 u104 104),Z5772,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2777,Z7046,Z2777,Z2777⟩,⟨Z3954,(R Z7793 u64 64),Z3954,Z3954⟩⟩⟩,⟨⟨⟨Z141,Z4394,Z141,Z141⟩,⟨Z1328,Z5427,Z1328,Z1328⟩,⟨Z2150,Z6424,Z2150,Z2150⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7489 u24 24) u88 88),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z366,Z4571,Z366,Z366⟩,⟨(R u93 Z1498 93),Z5542,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6664,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3510,(R (R Z7638 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4808,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1760,(R Z5667 u91 91),Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z6869,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3724,(R Z7728 u59 59),Z3724,Z3724⟩⟩,⟨⟨(R u29 Z1044 29),Z5217,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R Z5821 u103 103),Z1940,Z1940⟩,⟨(R u63 Z2807 63),(R Z7146 u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨(R Z4020 u103 103),(R (R Z7813 u59 59) u104 104),(R Z4020 u103 103),(R Z4020 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4208 u91 91),(R (R Z7851 u59 59) u64 64),(R u65 Z22 65)⟩,⟨Z1131,Z5243,Z1131,Z1131⟩,⟨Z1983,(R Z6024 u59 59),Z1983,Z1983⟩,⟨Z2877,(R (R Z7234 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u14 Z255 14),Z4455,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1358,Z5460,Z1358,Z1358⟩,⟨Z2187,(R (R Z6482 u24 24) u88 88),Z2187,Z2187⟩,⟨Z3208,Z7517,Z3208,Z3208⟩⟩,⟨⟨Z459,(R Z4631 u103 103),Z459,Z459⟩,⟨(R u29 Z1554 29),(R Z5587 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6799,Z2435,Z2435⟩,⟨Z3577,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4834,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨Z2666,(R (R Z6975 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3827,Z7754,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4238,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),Z5266,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2036,Z6154,Z2036,Z2036⟩,⟨(R u60 Z2949 60),Z7272,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4514,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5490,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6556,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3316 u124 124),(R (R Z7568 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4696,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1639,(R Z5609 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R (R (R Z6827 u24 24) u59 59) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3637,(R (R Z7678 u24 24) u88 88),Z3637,Z3637⟩⟩,⟨⟨Z934,Z4857,Z934,Z934⟩,⟨Z1848,Z5745,Z1848,Z1848⟩,⟨Z2750,(R Z7011 u104 104),Z2750,Z2750⟩,⟨Z3875,Z7777,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4352,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5293,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2053,(R (R Z6354 u24 24) u88 88),Z2053,Z2053⟩,⟨(R Z2995 u124 124),Z7363,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z343,Z4536,Z343,Z343⟩,⟨(R u93 Z1486 93),(R (R Z5524 u91 91) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z6606 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,(R Z7606 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4777,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1712,Z5645,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3688,(R Z7705 u104 104),Z3688,Z3688⟩⟩,⟨⟨(R u20 Z998 20),Z4887,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u45 Z1880 45),(R Z5789 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2782,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2782,Z2782⟩,⟨Z3990,(R Z7798 u104 104),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4408,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1335,(R Z5435 u103 103),Z1335,Z1335⟩,⟨Z2157,(R (R Z6450 u24 24) u88 88),Z2157,Z2157⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7496,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4584,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5547,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2332 45),(R Z6704 u59 59),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3530,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3530,Z3530⟩⟩,⟨⟨Z767,(R Z4814 u91 91),Z767,Z767⟩,⟨Z1765,(R Z5673 u91 91),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z6879 u59 59),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3738,Z7734,Z3738,Z3738⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5223 u91 91),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1948,Z5843,Z1948,Z1948⟩,⟨(R Z2835 u127 127),(R Z7156 u59 59),(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z4031,Z7819,Z4031,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4215,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),(R Z5249 u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1993,Z6064,Z1993,Z1993⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7240 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4471 u91 91),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨(R u43 Z2204 43),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z7532,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4643 u103 103),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1564 29),(R Z5591 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2473,Z6807,Z2473,Z2473⟩,⟨Z3591,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4840 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,Z5718,Z1829,Z1829⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6979 u24 24) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3854,(R Z7758 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),Z5272,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2040,(R (R Z6186 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u60 Z2961 60),(R (R Z7292 u59 59) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z308,Z4519,Z308,Z308⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5509 u91 91),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2259 60),(R Z6570 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3323,(R (R Z7574 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4704,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5615,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6833,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3651,(R (R (R Z7683 u24 24) u59 59) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z944 20),Z4864,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1858,Z5756,Z1858,Z1858⟩,⟨Z2764,Z7019,Z2764,Z2764⟩,⟨Z3879,(R Z7781 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4370,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1310,Z5305,Z1310,Z1310⟩,⟨(R u45 Z2089 45),Z6378,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z7371 u104 104),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z4546,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1490 93),(R Z5530 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6630,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,Z7620,Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4799,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1735,(R (R Z5655 u91 91) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6856 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3707,(R (R Z7710 u59 59) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z1005 20),Z5208,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1906 109),Z5797,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2786,Z2786⟩,⟨Z4000,(R (R Z7802 u64 64) u104 104),Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z180,(R Z4422 u91 91),Z180,Z180⟩,⟨Z1343,Z5441,Z1343,Z1343⟩,⟨Z2161,(R (R Z6458 u24 24) u88 88),Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7503 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4595,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1507 29),Z5554,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6712 u59 59) u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3540,(R (R Z7646 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R Z774 u80 80),(R Z4818 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z5680 u91 91) u103 103),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2614 113),(R (R Z6905 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3758,(R Z7739 u59 59),Z3758,Z3758⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5227 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z5974,Z1960,Z1960⟩,⟨Z2840,(R Z7170 u59 59),Z2840,Z2840⟩,⟨Z4042,(R Z7829 u64 64),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4223 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R Z5254 u91 91),Z1146,Z1146⟩,⟨(R Z2001 u47 47),Z6114,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2921 113),Z7259,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,(R Z4493 u91 91),Z283,Z283⟩,⟨(R Z1385 u59 59),Z5474,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R (R (R u43 Z2214 43) u47 47) u59 59),Z6534,(R (R (R u43 Z2214 43) u47 47) u59 59),(R (R (R u43 Z2214 43) u47 47) u59 59)⟩,⟨Z3305,(R Z7550 u59 59),Z3305,Z3305⟩⟩,⟨⟨(R u76 Z489 76),Z4656,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5598,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6818 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3614,(R (R Z7670 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z896 20),(R Z4845 u91 91),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1833,(R Z5725 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2713 113),(R Z6990 u59 59),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3861,(R Z7769 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4326,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),Z5278,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,Z6242,Z2044,Z2044⟩,⟨Z2979,Z7321,Z2979,Z2979⟩⟩,⟨⟨Z317,(R Z4523 u103 103),Z317,Z317⟩,⟨(R u29 Z1469 29),(R Z5513 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u76 Z2286 76),Z6578,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3335,Z7579,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z599 76),Z4769,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5621,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6840 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3671,Z7691,Z3671,Z3671⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4871,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1865 u104 104),(R Z5764 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2773,(R Z7030 u64 64),Z2773,Z2773⟩,⟨Z3883,(R Z7785 u59 59),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4380,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,Z5420,Z1321,Z1321⟩,⟨(R Z2133 u107 107),Z6414,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u60 Z3066 60),(R Z7386 u59 59),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z355 16),Z4556,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1494 93),Z5535,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z6648 u59 59),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,(R (R Z7634 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4803,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1752,(R Z5661 u91 91),Z1752,Z1752⟩,⟨(R u113 Z2556 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3716,Z7719,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z1013 20),Z5212,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1928,Z5809,Z1928,Z1928⟩,⟨(R u63 Z2796 63),Z7138,(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z4007,(R (R Z7806 u59 59) u104 104),Z4007,Z4007⟩⟩⟩,⟨⟨⟨Z194,Z4434,Z194,Z194⟩,⟨Z1347,(R (R Z5446 u91 91) u103 103),Z1347,Z1347⟩,⟨Z2175,(R (R Z6466 u24 24) u88 88),Z2175,Z2175⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7507 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4604,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1527 93),(R Z5561 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R Z6729 u59 59),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3564,(R (R Z7653 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4824,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5688 u91 91),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2626,(R Z6924 u104 104),Z2626,Z2626⟩,⟨Z3762,(R Z7743 u104 104),Z3762,Z3762⟩⟩,⟨⟨Z1114,Z5233,Z1114,Z1114⟩,⟨Z1970,Z5990,Z1970,Z1970⟩,⟨Z2852,Z7185,Z2852,Z2852⟩,⟨Z4195,(R Z7838 u59 59),Z4195,Z4195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4203,(R Z7845 u64 64),(R u65 Z19 65)⟩,⟨Z1120,(R Z5239 u103 103),Z1120,Z1120⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨Z2867,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z233 65),Z4451,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R Z5456 u103 103),Z1355,Z1355⟩,⟨Z2184,(R (R Z6476 u24 24) u88 88),Z2184,Z2184⟩,⟨Z3205,Z7513,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z447 65),(R Z4623 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1535 93),Z5570,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6793,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3572,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4830 u103 103),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1822,Z5708,Z1822,Z1822⟩,⟨(R u20 Z2647 20),(R (R Z6972 u24 24) u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3774,Z7749,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4235,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1169 u24 24),Z5261,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2033,Z6136,Z2033,Z2033⟩,⟨(R u113 Z2939 113),(R Z7268 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4499 u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u60 Z1417 60),(R Z5484 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6544,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7565 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4693,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5604,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2506 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R (R Z7675 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z931 u84 84),Z4852,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1838,Z5734,Z1838,Z1838⟩,⟨Z2747,Z7004,Z2747,Z2747⟩,⟨Z3868,(R (R Z7774 u59 59) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4338 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),(R Z5287 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2049,Z6270,Z2049,Z2049⟩,⟨Z2992,Z7347,Z2992,Z2992⟩⟩,⟨⟨Z332,Z4533,Z332,Z332⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5521 u91 91),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z6596 u59 59),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3359,(R Z7586 u59 59),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z607 76),Z4774,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5633,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6847 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3680,Z7702,Z3680,Z3680⟩⟩,⟨⟨(R u20 Z992 20),(R Z4881 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1870 u104 104),Z5779,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2778,(R (R Z7083 u24 24) u88 88),Z2778,Z2778⟩,⟨Z3982,(R Z7794 u59 59),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4402,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1329,Z5432,Z1329,Z1329⟩,⟨Z2151,Z6426,Z2151,Z2151⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),Z7490,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u16 Z368 16),Z4572,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1499 93),(R Z5543 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨Z3512,(R (R Z7639 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z724,Z4809,Z724,Z724⟩,⟨Z1761,(R Z5668 u91 91),Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z6872 u59 59),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3733,(R Z7730 u59 59),Z3733,Z3733⟩⟩,⟨⟨(R u29 Z1050 29),Z5218,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1943,(R Z5828 u103 103),Z1943,Z1943⟩,⟨Z2817,(R (R Z7150 u59 59) u104 104),Z2817,Z2817⟩,⟨Z4023,(R (R Z7814 u64 64) u104 104),Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4210,(R (R Z7852 u59 59) u64 64),(R u65 Z23 65)⟩,⟨Z1139,Z5245,Z1139,Z1139⟩,⟨Z1984,(R Z6026 u64 64),Z1984,Z1984⟩,⟨(R Z2887 u104 104),(R (R Z7235 u24 24) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u14 Z261 14),Z4462,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1359,Z5464,Z1359,Z1359⟩,⟨Z2188,(R (R Z6484 u24 24) u88 88),Z2188,Z2188⟩,⟨Z3209,Z7519,Z3209,Z3209⟩⟩,⟨⟨(R u14 Z465 14),(R Z4632 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1555 29),(R Z5588 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2453 16),Z6800,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3578,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4836,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,Z5713,Z1826,Z1826⟩,⟨(R Z2675 u124 124),(R (R Z6976 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3829,Z7755,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4239,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1173 u24 24),Z5268,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2037,Z6156,Z2037,Z2037⟩,⟨(R u60 Z2950 60),Z7275,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4515,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u20 Z1424 20),Z5492,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2253,Z6560,Z2253,Z2253⟩,⟨Z3319,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u43 Z532 43),Z4701,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1645,Z5610,Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,(R (R Z7679 u24 24) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z936,Z4859,Z936,Z936⟩,⟨Z1852,Z5748,Z1852,Z1852⟩,⟨Z2752,(R (R Z7014 u59 59) u104 104),Z2752,Z2752⟩,⟨Z3876,Z7778,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4356,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z5294,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2056,(R (R Z6356 u24 24) u88 88),Z2056,Z2056⟩,⟨(R Z2996 u124 124),Z7364,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z347,Z4538,Z347,Z347⟩,⟨(R u93 Z1487 93),(R Z5525 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R Z6608 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,(R (R Z7610 u59 59) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4779,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1723,Z5648,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6851,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3689,(R Z7706 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z999 20),Z4894,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u45 Z1886 45),(R Z5791 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2783,(R (R Z7114 u24 24) u88 88),Z2783,Z2783⟩,⟨Z3992,(R Z7799 u104 104),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z174,Z4414,Z174,Z174⟩,⟨Z1337,Z5436,Z1337,Z1337⟩,⟨Z2158,(R (R Z6452 u24 24) u88 88),Z2158,Z2158⟩,⟨(R (R u60 Z3078 60) u64 64),Z7498,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4590 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1504 29),Z5549,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6706 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3531,(R (R Z7643 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R Z771 u80 80),Z4815,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u43 Z1770 43),(R Z5675 u91 91),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u113 Z2605 113),(R (R Z6883 u59 59) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3739,Z7735,Z3739,Z3739⟩⟩,⟨⟨(R u93 Z1070 93),Z5224,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,Z5845,Z1949,Z1949⟩,⟨(R (R Z2837 u103 103) u127 127),Z7167,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,⟨Z4032,(R Z7821 u59 59),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4219,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R (R Z5250 u91 91) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,Z6080,Z1996,Z1996⟩,⟨(R (R Z2891 u88 88) u104 104),Z7250,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4472 u91 91),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1382 u59 59),Z5469,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R (R (R u43 Z2210 43) u47 47) u59 59),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R (R u43 Z2210 43) u47 47) u59 59),(R (R (R u43 Z2210 43) u47 47) u59 59)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7533,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4644 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1565 29),(R Z5593 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u104 104),Z6811,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3594,(R (R Z7667 u24 24) u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4841 u91 91) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,Z5720,Z1830,Z1830⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R Z6980 u24 24) u59 59) u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3858,(R Z7762 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4314,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),Z5273,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,Z6196,Z2041,Z2041⟩,⟨(R u60 Z2962 60),Z7309,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z309,Z4520,Z309,Z309⟩,⟨(R u76 Z1451 76),Z5510,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2279,(R Z6572 u104 104),Z2279,Z2279⟩,⟨Z3325,(R (R Z7575 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z593 76),Z4714,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5617 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6834,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3658,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u20 Z945 20),Z4866,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1859,Z5757,Z1859,Z1859⟩,⟨Z2769,(R Z7020 u59 59),Z2769,Z2769⟩,⟨Z3880,Z7782,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4374 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1315,Z5308,Z1315,Z1315⟩,⟨(R u109 Z2115 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R (R Z3048 u91 91) u107 107) u124 124) u127 127),(R (R Z7375 u59 59) u104 104),(R (R (R (R Z3048 u91 91) u107 107) u124 124) u127 127),(R (R (R (R Z3048 u91 91) u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4547,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1491 93),Z5532,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6632,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R Z7628 u59 59),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4800,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1737,(R Z5656 u91 91),Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R Z6857 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3708,Z7712,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z1009 20),Z5209,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1920 u103 103),Z5798,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z7124,Z2787,Z2787⟩,⟨(R Z4002 u91 91),(R Z7803 u104 104),(R Z4002 u91 91),(R Z4002 u91 91)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4426,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1344,(R Z5443 u91 91),Z1344,Z1344⟩,⟨Z2162,(R (R Z6460 u24 24) u88 88),Z2162,Z2162⟩,⟨Z3158,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4596,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5555,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2337 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3543,(R (R Z7648 u24 24) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z776,Z4819,Z776,Z776⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5682 u91 91) u103 103),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2615 113),Z6910,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3759,(R Z7740 u64 64),Z3759,Z3759⟩⟩,⟨⟨(R u93 Z1083 93),Z5228,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨Z2841,(R (R Z7172 u59 59) u64 64),Z2841,Z2841⟩,⟨Z4043,(R Z7830 u59 59),Z4043,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4224 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R Z5256 u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2002 u47 47),Z6118,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2927 113),Z7262,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z285,(R Z4494 u91 91),Z285,Z285⟩,⟨(R Z1386 u59 59),Z5476,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R (R (R u43 Z2215 43) u47 47) u59 59),Z6536,(R (R (R u43 Z2215 43) u47 47) u59 59),(R (R (R u43 Z2215 43) u47 47) u59 59)⟩,⟨Z3306,Z7553,Z3306,Z3306⟩⟩,⟨⟨Z495,Z4659,Z495,Z495⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5599,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6819 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3615,(R (R (R Z7671 u24 24) u59 59) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z901,(R Z4847 u91 91),Z901,Z901⟩,⟨Z1834,(R Z5727 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6994,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3862,(R Z7770 u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4330,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,Z5280,Z1200,Z1200⟩,⟨Z2045,(R (R Z6246 u24 24) u88 88),Z2045,Z2045⟩,⟨Z2982,(R Z7330 u59 59),Z2982,Z2982⟩⟩,⟨⟨Z320,(R Z4524 u103 103),Z320,Z320⟩,⟨(R u29 Z1470 29),Z5514,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6580,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3337,Z7581,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z600 76),Z4770,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5625 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6841,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3672,Z7693,Z3672,Z3672⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4872,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1866 u104 104),(R Z5766 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2774,(R Z7032 u59 59),Z2774,Z2774⟩,⟨Z3884,(R Z7786 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4384,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,Z5421,Z1322,Z1322⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨(R u60 Z3067 60),(R Z7394 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4560 u103 103),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1495 93),Z5537,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z6650 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3470,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4804,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1753,(R Z5663 u91 91),Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z6863,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3718,Z7720,Z3718,Z3718⟩⟩,⟨⟨(R (R u20 Z1014 20) u24 24),Z5213,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1930,Z5812,Z1930,Z1930⟩,⟨Z2797,Z7139,Z2797,Z2797⟩,⟨Z4008,(R (R Z7807 u64 64) u104 104),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4438 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R Z5449 u91 91),Z1348,Z1348⟩,⟨Z2176,(R (R Z6468 u24 24) u88 88),Z2176,Z2176⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7508 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4607,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),(R Z5562 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3566,(R (R Z7654 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z785 16),(R Z4826 u91 91),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1818,(R Z5689 u91 91),Z1818,Z1818⟩,⟨Z2628,(R (R Z6947 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3763,(R Z7745 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R Z1116 u24 24),(R Z5235 u91 91),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1971 u104 104),Z5992,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7203 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z4198,(R Z7839 u64 64),Z4198,Z4198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4204,(R Z7847 u64 64),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z5240,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1976 u104 104),Z6008,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2868,(R (R Z7231 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z244,Z4452,Z244,Z244⟩,⟨Z1356,Z5457,Z1356,Z1356⟩,⟨Z2185,(R (R Z6478 u24 24) u88 88),Z2185,Z2185⟩,⟨Z3206,Z7515,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z452 65),(R Z4624 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1552 u78 78),Z5577,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2412 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3574,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u16 Z797 16),Z4831,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1823,(R Z5709 u103 103),Z1823,Z1823⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z6973 u24 24) u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3823,Z7751,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1170 u24 24),Z5263,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2034,(R Z6138 u104 104),Z2034,Z2034⟩,⟨Z2946,(R Z7269 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z295 u78 78),(R Z4506 u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1418 20),(R Z5486 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u43 Z2247 43),Z6546,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3314 u127 127),(R (R Z7566 u59 59) u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z512,Z4694,Z512,Z512⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,(R (R (R Z7676 u24 24) u59 59) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z932 u84 84),Z4854,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1843,Z5736,Z1843,Z1843⟩,⟨Z2748,(R Z7009 u104 104),Z2748,Z2748⟩,⟨Z3873,(R (R Z7775 u64 64) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4340 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1267 29),(R Z5288 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2050,(R Z6286 u59 59),Z2050,Z2050⟩,⟨(R Z2993 u124 124),(R Z7360 u59 59),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z334,Z4534,Z334,Z334⟩,⟨(R u93 Z1484 93),(R Z5522 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R Z6598 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,(R Z7595 u59 59),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z611 76),Z4775,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5634,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6848 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3682,(R Z7703 u59 59),Z3682,Z3682⟩⟩,⟨⟨(R u20 Z993 20),Z4884,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨Z2780,(R (R Z7095 u24 24) u88 88),Z2780,Z2780⟩,⟨Z3983,(R (R Z7796 u59 59) u64 64),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4404,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1330,Z5433,Z1330,Z1330⟩,⟨Z2155,Z6440,Z2155,Z2155⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),Z7494,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u16 Z371 16),Z4576,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1501 29),Z5544,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),(R Z6694 u59 59),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3527,(R (R Z7640 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u16 Z729 16),Z4811,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1762,(R Z5670 u91 91),Z1762,Z1762⟩,⟨(R u113 Z2602 113),(R Z6873 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3735,(R (R Z7732 u59 59) u64 64),Z3735,Z3735⟩⟩,⟨⟨(R u29 Z1051 29),Z5220,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1945,(R Z5830 u103 103),Z1945,Z1945⟩,⟨Z2820,Z7152,Z2820,Z2820⟩,⟨Z4024,(R (R Z7815 u59 59) u104 104),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4211,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R Z5247 u91 91),Z1140,Z1140⟩,⟨Z1987,(R (R Z6054 u24 24) u88 88),Z1987,Z1987⟩,⟨(R Z2888 u88 88),(R (R (R Z7236 u24 24) u59 59) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u14 Z262 14),Z4464,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1368,(R Z5465 u103 103),Z1368,Z1368⟩,⟨(R u43 Z2191 43),(R (R (R Z6486 u24 24) u59 59) u88 88),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R Z7520 u59 59),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4635 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1556 29),(R Z5589 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6801,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3579,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4838 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,Z5715,Z1827,Z1827⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6977 u24 24) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3830,Z7756,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4240,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1174,(R Z5269 u103 103),Z1174,Z1174⟩,⟨Z2038,(R Z6162 u59 59),Z2038,Z2038⟩,⟨(R u60 Z2958 60),(R Z7288 u59 59),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z299 u78 78),Z4516,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u60 Z1426 60),Z5499,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),(R Z6564 u59 59),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3320,(R (R Z7571 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z539 76),Z4702,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5612,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6830,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,(R (R (R Z7680 u24 24) u59 59) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z941 20),(R Z4860 u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1853,(R Z5753 u103 103),Z1853,Z1853⟩,⟨Z2754,Z7016,Z2754,Z2754⟩,⟨Z3877,Z7779,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4362,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1304 u91 91),Z5296,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R Z2998 u124 124),Z7365,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4539,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1488 93),(R Z5527 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R Z6614 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,Z7612,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z615 76),Z4780,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1729,(R Z5653 u91 91),Z1729,Z1729⟩,⟨(R u113 Z2550 113),(R Z6854 u59 59),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3690,(R Z7708 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u20 Z1003 20),Z4896,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1894,(R Z5792 u103 103),Z1894,Z1894⟩,⟨Z2784,(R (R Z7115 u24 24) u88 88),Z2784,Z2784⟩,⟨Z3994,(R Z7800 u104 104),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4415,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2159,(R (R Z6454 u24 24) u88 88),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7501 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4591 u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1505 29),(R Z5551 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z6708 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3533,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3533,Z3533⟩⟩,⟨⟨(R Z772 u80 80),Z4816,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u43 Z1774 43),(R Z5676 u91 91),(R u43 Z1774 43),(R u43 Z1774 43)⟩,⟨(R u113 Z2612 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3741,Z7736,Z3741,Z3741⟩⟩,⟨⟨(R u93 Z1076 93),Z5225,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,Z5848,Z1956,Z1956⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7168 u59 59),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,⟨Z4033,(R Z7822 u64 64),Z4033,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4220,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R Z5251 u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1998 u47 47),(R Z6094 u59 59),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7255 u59 59),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z276,(R (R Z4482 u91 91) u103 103),Z276,Z276⟩,⟨(R Z1383 u59 59),Z5471,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R (R u43 Z2211 43) u47 47),(R Z6526 u59 59),(R (R u43 Z2211 43) u47 47),(R (R u43 Z2211 43) u47 47)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),(R Z7537 u59 59),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4654,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5594 u91 91),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6812,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3596,(R (R Z7668 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z883,(R Z4842 u91 91),Z883,Z883⟩,⟨Z1831,Z5721,Z1831,Z1831⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R (R Z6981 u24 24) u64 64) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3859,(R Z7766 u59 59),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4318,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z5275,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2042,Z6212,Z2042,Z2042⟩,⟨Z2965,Z7311,Z2965,Z2965⟩⟩,⟨⟨Z310,(R Z4521 u103 103),Z310,Z310⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),Z5511,(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u76 Z2281 76),Z6574,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3327,(R (R (R Z7576 u24 24) u59 59) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z594 76),Z4715,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5618,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R Z6837 u59 59),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3665,(R (R (R Z7685 u24 24) u59 59) u88 88),Z3665,Z3665⟩⟩,⟨⟨Z953,(R Z4868 u103 103),Z953,Z953⟩,⟨Z1860,Z5759,Z1860,Z1860⟩,⟨Z2770,(R Z7025 u59 59),Z2770,Z2770⟩,⟨Z3881,Z7783,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4378,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1316,Z5418,Z1316,Z1316⟩,⟨(R u109 Z2116 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z3049 u91 91) u107 107) u124 124),Z7377,(R (R (R Z3049 u91 91) u107 107) u124 124),(R (R (R Z3049 u91 91) u107 107) u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4548,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1492 93),Z5533,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6636,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R (R Z7632 u59 59) u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4801 u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,(R Z5658 u91 91),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z6858 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3710,(R Z7716 u59 59),Z3710,Z3710⟩⟩,⟨⟨(R (R u20 Z1010 20) u24 24),(R Z5210 u91 91),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1924,Z5800,Z1924,Z1924⟩,⟨(R u63 Z2789 63),(R Z7126 u59 59),(R u63 Z2789 63),(R u63 Z2789 63)⟩,⟨(R Z4004 u91 91),(R Z7804 u104 104),(R Z4004 u91 91),(R Z4004 u91 91)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4430,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1345,(R Z5444 u91 91),Z1345,Z1345⟩,⟨Z2164,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2164,Z2164⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7505 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z406,Z4602,Z406,Z406⟩,⟨(R u29 Z1509 29),Z5557,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6725,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3559,(R (R (R Z7650 u24 24) u59 59) u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4821,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R Z1814 u103 103),(R (R Z5683 u91 91) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6915 u59 59),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3760,(R Z7741 u104 104),Z3760,Z3760⟩⟩,⟨⟨Z1095,Z5230,Z1095,Z1095⟩,⟨Z1968,(R (R Z5982 u24 24) u88 88),Z1968,Z1968⟩,⟨Z2843,(R (R Z7176 u24 24) u88 88),Z2843,Z2843⟩,⟨Z4044,(R Z7831 u64 64),Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4227,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5258,Z1148,Z1148⟩,⟨(R Z2003 u47 47),(R (R Z6122 u24 24) u88 88),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2928 113),(R Z7265 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z286,(R Z4495 u91 91),Z286,Z286⟩,⟨Z1413,Z5479,Z1413,Z1413⟩,⟨Z2242,(R Z6538 u104 104),Z2242,Z2242⟩,⟨Z3310,Z7554,Z3310,Z3310⟩⟩,⟨⟨(R u76 Z499 76),Z4666,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1581 93),(R Z5600 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6820 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3616,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z926,Z4849,Z926,Z926⟩,⟨Z1835,(R Z5728 u103 103),Z1835,Z1835⟩,⟨Z2731,(R Z6999 u59 59),Z2731,Z2731⟩,⟨Z3863,(R Z7771 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5281,Z1254,Z1254⟩,⟨Z2046,Z6258,Z2046,Z2046⟩,⟨Z2989,(R (R Z7334 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z328,Z4526,Z328,Z328⟩,⟨(R u29 Z1473 29),Z5516,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6586,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,Z7582,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z601 76),Z4771,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6842,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3674,(R Z7695 u59 59),Z3674,Z3674⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4874,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1867 u104 104),Z5769,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2775,(R Z7033 u64 64),Z2775,Z2775⟩,⟨Z3885,(R Z7790 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,Z5424,Z1323,Z1323⟩,⟨Z2144,(R Z6418 u104 104),Z2144,Z2144⟩,⟨(R u60 Z3068 60),(R Z7395 u59 59),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z362 16),Z4564,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1496 93),Z5538,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3508,(R (R Z7636 u24 24) u88 88),Z3508,Z3508⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4805 u103 103),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨Z1756,(R (R Z5664 u91 91) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6864,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3719,(R Z7721 u59 59),Z3719,Z3719⟩⟩,⟨⟨(R (R u20 Z1015 20) u24 24),(R Z5214 u103 103),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1936,(R Z5818 u103 103),Z1936,Z1936⟩,⟨(R u63 Z2802 63),Z7140,(R u63 Z2802 63),(R u63 Z2802 63)⟩,⟨Z4012,(R (R Z7811 u64 64) u104 104),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4442,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R Z5450 u91 91),Z1349,Z1349⟩,⟨Z2177,(R (R Z6470 u24 24) u88 88),Z2177,Z2177⟩,⟨(R Z3183 u61 61),(R (R Z7509 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u65 Z440 65),Z4608,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1530 93),(R Z5564 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R Z6746 u59 59),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3568,(R (R Z7655 u24 24) u88 88),Z3568,Z3568⟩⟩,⟨⟨(R u16 Z787 16),Z4827,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1819,(R Z5691 u91 91),Z1819,Z1819⟩,⟨(R u60 (R u20 Z2637 20) 60),(R Z6957 u59 59),(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩,⟨Z3767,(R (R Z7746 u59 59) u104 104),Z3767,Z3767⟩⟩,⟨⟨(R Z1117 u24 24),Z5236,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1972 u104 104),Z5994,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7227 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z4199,(R Z7840 u59 59),Z4199,Z4199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4206 u91 91),(R Z7849 u59 59),(R u65 Z21 65)⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨Z1978,Z6012,Z1978,Z1978⟩,⟨Z2871,(R (R Z7232 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z247,Z4454,Z247,Z247⟩,⟨Z1357,Z5459,Z1357,Z1357⟩,⟨Z2186,(R (R Z6480 u24 24) u88 88),Z2186,Z2186⟩,⟨Z3207,Z7516,Z3207,Z3207⟩⟩,⟨⟨Z455,(R Z4630 u103 103),Z455,Z455⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),Z6795,(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨Z3575,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),Z4833,(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1824,Z5710,Z1824,Z1824⟩,⟨Z2660,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2660,Z2660⟩,⟨Z3826,(R Z7752 u59 59),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4237,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1171 u24 24),Z5264,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2035,Z6146,Z2035,Z2035⟩,⟨(R u60 Z2947 60),(R (R Z7270 u59 59) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z296,(R Z4507 u91 91),Z296,Z296⟩,⟨(R u60 Z1420 60),Z5489,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6548,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7567 u24 24) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u43 Z528 43),Z4695,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5608,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R Z933 u84 84),Z4855,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1847,Z5743,Z1847,Z1847⟩,⟨Z2749,(R Z7010 u104 104),Z2749,Z2749⟩,⟨Z3874,Z7776,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4350,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1278,(R Z5290 u103 103),Z1278,Z1278⟩,⟨Z2051,Z6350,Z2051,Z2051⟩,⟨(R Z2994 u124 124),(R Z7362 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z340,Z4535,Z340,Z340⟩,⟨(R u93 Z1485 93),(R Z5523 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R Z6604 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R Z7603 u59 59),Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4776 u103 103),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5643,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6849,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3684,(R Z7704 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u20 Z997 20),Z4885,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u45 Z1873 45),Z5784,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2781,(R (R Z7107 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3984,(R Z7797 u104 104),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4407,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1333,Z5434,Z1333,Z1333⟩,⟨Z2156,(R Z6442 u59 59),Z2156,Z2156⟩,⟨(R u60 (R Z3076 u59 59) 60),Z7495,(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨Z380,Z4583,Z380,Z380⟩,⟨(R u29 Z1502 29),Z5546,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R Z6696 u59 59),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3528,(R (R (R Z7641 u24 24) u59 59) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4813,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1763,(R (R Z5672 u91 91) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R Z6877 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3737,(R Z7733 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u29 Z1056 29),Z5222,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1946,(R Z5833 u103 103),Z1946,Z1946⟩,⟨(R (R Z2834 u103 103) u127 127),Z7154,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,⟨Z4030,(R (R (R Z7817 u59 59) u64 64) u104 104),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4212,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R Z5248 u91 91),Z1141,Z1141⟩,⟨Z1989,(R (R Z6056 u24 24) u88 88),Z1989,Z1989⟩,⟨(R (R Z2889 u88 88) u104 104),Z7239,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z263,(R Z4470 u91 91),Z263,Z263⟩,⟨Z1374,Z5466,Z1374,Z1374⟩,⟨(R u43 Z2198 43),(R (R (R Z6488 u24 24) u59 59) u88 88),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7525,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4636 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5590 u91 91) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2467,(R (R Z6806 u24 24) u88 88),Z2467,Z2467⟩,⟨Z3589,(R (R (R (R Z7665 u24 24) u59 59) u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4839 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R Z5717 u103 103),Z1828,Z1828⟩,⟨(R Z2677 u84 84),(R (R Z6978 u24 24) u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3840,(R Z7757 u59 59),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,Z5270,Z1193,Z1193⟩,⟨Z2039,Z6184,Z2039,Z2039⟩,⟨(R u60 Z2959 60),(R Z7289 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z300,Z4518,Z300,Z300⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5501,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2256 60),(R Z6566 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3321,(R (R Z7572 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z543 76),Z4703,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1655 u80 80),Z5613,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),(R Z6831 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z943 20),Z4863,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1854,Z5754,Z1854,Z1854⟩,⟨Z2763,Z7017,Z2763,Z2763⟩,⟨Z3878,(R Z7780 u59 59),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4364,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z5303,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2084 43) 45),Z6368,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z7370 u104 104),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R Z349 u103 103),Z4540,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1489 93),(R Z5528 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R (R Z6624 u59 59) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3455,(R Z7616 u59 59),Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4782,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1730,(R Z5654 u91 91),Z1730,Z1730⟩,⟨(R u113 Z2551 113),(R Z6855 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3691,(R Z7709 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z1004 20),Z4899,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1905 109),(R Z5794 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R (R (R Z7116 u24 24) u59 59) u88 88),Z2785,Z2785⟩,⟨Z3998,(R (R Z7801 u59 59) u104 104),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4416,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1342,Z5439,Z1342,Z1342⟩,⟨Z2160,(R (R Z6456 u24 24) u88 88),Z2160,Z2160⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7502 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4592 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5552,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2335 45),(R (R Z6710 u59 59) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3536,(R (R Z7645 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R Z773 u80 80),Z4817,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1788,(R Z5678 u91 91),Z1788,Z1788⟩,⟨(R u113 Z2613 113),(R Z6899 u59 59),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3756,Z7738,Z3756,Z3756⟩⟩,⟨⟨(R u93 Z1077 93),Z5226,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7169 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,⟨Z4034,(R Z7828 u59 59),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4222 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R Z5253 u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1999 u47 47),(R Z6100 u64 64),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z2916 u59 59) u61 61),(R Z7257 u104 104),(R (R Z2916 u59 59) u61 61),(R (R Z2916 u59 59) u61 61)⟩⟩,⟨⟨Z277,(R Z4486 u91 91),Z277,Z277⟩,⟨(R Z1384 u59 59),(R Z5473 u103 103),(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨(R (R (R u43 Z2212 43) u47 47) u59 59),(R Z6528 u59 59),(R (R (R u43 Z2212 43) u47 47) u59 59),(R (R (R u43 Z2212 43) u47 47) u59 59)⟩,⟨Z3304,Z7546,Z3304,Z3304⟩⟩,⟨⟨(R u76 Z488 76),Z4655,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1567 29),(R Z5596 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),Z6813,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3613,(R (R Z7669 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u20 Z894 20),(R Z4844 u91 91),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1832,Z5723,Z1832,Z1832⟩,⟨(R u113 Z2708 113),Z6988,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3860,(R (R Z7768 u59 59) u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4322 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R Z5277 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,(R Z6230 u64 64),Z2043,Z2043⟩,⟨Z2978,(R Z7318 u59 59),Z2978,Z2978⟩⟩,⟨⟨Z314,(R Z4522 u103 103),Z314,Z314⟩,⟨(R u29 Z1468 29),Z5512,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u76 Z2283 76),Z6576,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3333,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z595 76),Z4716,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1659,Z5620,Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z6839,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3668,(R (R (R (R Z7687 u24 24) u59 59) u64 64) u88 88),Z3668,Z3668⟩⟩,⟨⟨Z954,Z4869,Z954,Z954⟩,⟨Z1864,(R Z5763 u103 103),Z1864,Z1864⟩,⟨Z2772,Z7028,Z2772,Z2772⟩,⟨Z3882,Z7784,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4379,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1317,(R Z5419 u91 91),Z1317,Z1317⟩,⟨(R u109 Z2128 109),Z6410,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R Z7381 u59 59),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z353,Z4555,Z353,Z353⟩,⟨(R u93 Z1493 93),(R Z5534 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6646 u59 59),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R (R Z7633 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4802,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1751,(R Z5659 u91 91),Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R (R Z6861 u59 59) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3715,(R Z7717 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z5211,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1925,Z5807,Z1925,Z1925⟩,⟨(R u63 Z2795 63),(R Z7137 u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z4006,(R Z7805 u104 104),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4432,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1346,(R Z5445 u91 91),Z1346,Z1346⟩,⟨Z2166,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2166,Z2166⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7506 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4603,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5559 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6726,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3563,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4822,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R Z1815 u107 107),(R (R Z5685 u91 91) u103 103),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2617 113),(R (R Z6920 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3761,(R Z7742 u104 104),Z3761,Z3761⟩⟩,⟨⟨Z1105,Z5231,Z1105,Z1105⟩,⟨Z1969,(R (R Z5984 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2846,(R Z7180 u104 104),Z2846,Z2846⟩,⟨Z4194,(R (R Z7832 u59 59) u64 64),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4228,Z35,Z35⟩,⟨Z1161,Z5259,Z1161,Z1161⟩,⟨Z2031,(R (R Z6124 u24 24) u88 88),Z2031,Z2031⟩,⟨(R u113 Z2933 113),(R Z7266 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z289,(R Z4496 u91 91),Z289,Z289⟩,⟨Z1414,(R Z5481 u103 103),Z1414,Z1414⟩,⟨(R u43 Z2243 43),(R Z6540 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7555 u59 59),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),Z4667,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1582 93),Z5601,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3617,(R (R Z7673 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨Z927,Z4850,Z927,Z927⟩,⟨Z1836,(R Z5730 u103 103),Z1836,Z1836⟩,⟨Z2734,(R Z7001 u104 104),Z2734,Z2734⟩,⟨Z3864,(R Z7772 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z87,Z4334,Z87,Z87⟩,⟨(R u29 Z1255 29),Z5283,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,(R Z6262 u104 104),Z2047,Z2047⟩,⟨Z2990,(R (R (R Z7341 u24 24) u59 59) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z329,Z4527,Z329,Z329⟩,⟨(R u29 Z1474 29),Z5517,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,Z7583,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z605 76),(R Z4772 u91 91),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5628 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),Z6843,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3675,(R Z7697 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z988 u91 91),(R Z4876 u103 103),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1868,Z5770,Z1868,Z1868⟩,⟨Z2776,(R (R Z7036 u59 59) u64 64),Z2776,Z2776⟩,⟨Z3886,(R Z7792 u59 59),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z139,(R Z4392 u103 103),Z139,Z139⟩,⟨Z1327,Z5426,Z1327,Z1327⟩,⟨Z2145,Z6422,Z2145,Z2145⟩,⟨(R u60 Z3072 60),(R (R Z7397 u59 59) u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z364 16),Z4569,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1497 93),Z5540,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6660,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3509,(R (R Z7637 u24 24) u88 88),Z3509,Z3509⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4806,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨Z1759,(R Z5665 u91 91),Z1759,Z1759⟩,⟨(R u49 Z2578 49),(R Z6868 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3722,Z7723,Z3722,Z3722⟩⟩,⟨⟨Z1042,Z5215,Z1042,Z1042⟩,⟨Z1937,(R Z5819 u103 103),Z1937,Z1937⟩,⟨(R u63 Z2805 63),(R Z7145 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩,⟨Z4016,(R Z7812 u104 104),Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,Z5454,Z1353,Z1353⟩,⟨Z2182,(R (R Z6472 u24 24) u88 88),Z2182,Z2182⟩,⟨Z3195,(R (R (R Z7510 u24 24) u59 59) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z441 65),Z4615,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),Z5567,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R (R Z6752 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3569,(R (R Z7656 u24 24) u88 88),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4828,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1820,(R Z5698 u91 91),Z1820,Z1820⟩,⟨(R u60 Z2645 60),(R (R Z6959 u24 24) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3771,(R (R Z7747 u64 64) u104 104),Z3771,Z3771⟩⟩,⟨⟨(R Z1118 u24 24),Z5237,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1973 u104 104),Z5996,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7228 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z4200,(R Z7841 u64 64),Z4200,Z4200⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32352 ok32352)
