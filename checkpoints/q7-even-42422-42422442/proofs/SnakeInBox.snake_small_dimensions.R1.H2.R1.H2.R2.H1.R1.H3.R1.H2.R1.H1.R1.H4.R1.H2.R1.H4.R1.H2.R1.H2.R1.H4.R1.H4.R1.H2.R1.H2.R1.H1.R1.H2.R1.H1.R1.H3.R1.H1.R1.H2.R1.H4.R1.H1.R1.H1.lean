import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 1044953867785797664) (lf 57349)) (node (lf 1368103) (lf 954857688666898476) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 7527091332868290822190) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274567) (lf 1044926383417786406) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3482023) (lf 9076897090125446414440) (lf 2885804043)) (node (lf 61026184060967) (lf 8855148807692109463576) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 1135023667752697940) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 1130538759554515012) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 639011) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 13423198254) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577618071) (lf 1071941932861472780) (lf 16577618071) (lf 16577618071)) (node (lf 1135041812513980628) (lf 1107966880112607240) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846089) (lf 1135007172595253302) (lf 48932092846089) (lf 48932092846089)) (node (lf 417835) (lf 9297942726354516951070) (lf 417835) (lf 417835)) (node (lf 794719) (lf 1130512368188047382) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 140747420729364) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3293509) (lf 140753998102560) (lf 1597575)) (node (lf 12416508069) (lf 954862086713409588) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943859833552900) (lf 1135002771931119662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 108862053597232) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780147877691534) (lf 8264952076524132401176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096335) (lf 85222217662472) (lf 7584096335) (lf 7584096335)) (node (lf 132507192090799) (lf 140754334302278) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087049461892) (lf 819744752982736926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633258007) (lf 105565330604086) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272277) (lf 891797947900542990) (lf 15101272277) (lf 15101272277)) (node (lf 7986913337) (lf 17180262408) (lf 7986913337) (lf 7986913337))) (node (node (lf 221195) (lf 131952334995534) (lf 221195) (lf 221195)) (node (lf 2056347) (lf 918844285750181918) (lf 2056347) (lf 2056347)) (node (lf 140752589668568) (lf 16844718112) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195149) (lf 1153055654958497812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 9076897053841562697766) (lf 10000375941)) (node (lf 15772016811) (lf 131954818285680) (lf 15772016811) (lf 15772016811)) (node (lf 12027736546106338197510) (lf 8265060178308352278580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 17181925424) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593105863866925062) (lf 13087473688) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3557187603) (lf 9298077831044803428376) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 138003205521416) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194609) (lf 1099005862830047336) (lf 7584194609) (lf 7584194609))) (node (node (lf 10671562903) (lf 954857689941966892) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 1638478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 1130494775867523092) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 1107962482066194444) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 83572548026392) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130494776941264932) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 828752495148040224) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 9076770962947600744504) (lf 4765048839)) (node (lf 95119232770189) (lf 105563317338136) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 109964048318528) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 1130538758749208632) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731948684) (lf 11678277678) (lf 9731948684) (lf 9731948684)) (node (lf 64324987297813) (lf 131951999451166) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 85221546655756) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 1130538762373087342) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945346069) (lf 1135002774548742190) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 138552693194836) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 1130537656821645332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014640652382) (lf 8560262105793049591822) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 29140078338053) (lf 16912613500) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 8855301941074556616748) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 1098968479434702884) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 135247849455648) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 1108004263508508704) (lf 548871)) (node (lf 10847144907794593103878) (lf 810743600102408238) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 918844286823923758) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 1071947981182058534) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3424633) (lf 1153055660864077932) (lf 11476787339)) (node (lf 34637770711055) (lf 7527046284777389129752) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 1135019264605536332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1044943975603830854) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 14228414548) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002839869819446395028) (lf 123156980039726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568621060294) (lf 1107970729880502284) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 9298262528114529304756) (lf 3221487624) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119307280507029) (lf 1080971125838446656) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548459) (lf 8264952079822667284510) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 1130533258909286422) (lf 778271) (lf 778271)) (node (lf 3416479) (lf 1062930883168043028) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7969885242734605287460) (lf 7158066364012550996100)) (node (lf 12349391012) (lf 918834389206007862) (lf 12349391012) (lf 12349391012)) (node (lf 125908377215173) (lf 8264961099116549947444) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404873) (lf 127553751547952) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 8264961083723387158552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184725470445646) (lf 137999715434504) (lf 184725470445646) (lf 184725470445646)) (node (lf 1080995317913796782) (lf 1130533263338471512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 17044108140551) (lf 1134996726899245086) (lf 17044108140551) (lf 17044108140551)) (node (lf 93694038668630720082395158) (lf 116560447045686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272217) (lf 1130531059349127182) (lf 15101272217) (lf 15101272217)) (node (lf 7852597337) (lf 1071975465952673800) (lf 7852597337) (lf 7852597337))) (node (node (lf 1302559) (lf 1008922875703066708) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 918821190637289502) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 138001997414432) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 882787994900365334) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1071957873766367280) (lf 13221666949)) (node (lf 26941055131661) (lf 1135019265948090444) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 900825490804703286) (lf 15503777927) (lf 15503777927)) (node (lf 68726792478765) (lf 1130512370469748792) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387275) (lf 819744752580083736) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 9298113859841822457880) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 138004547862536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363565) (lf 140753058881640) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488019) (lf 810743601377476654) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 16913072252) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 882790749048438804) (lf 1810635) (lf 1810635)) (node (lf 1711436585126035516) (lf 747675606019473422) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1297089471455674392) (lf 10604380190) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 532543) (lf 7527082324569524437036) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 1107975676205760544) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 9076897063737167347768) (lf 11208417415)) (node (lf 130304812884133) (lf 116558433779736) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 954868679756595264) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 1130512371275055172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187982) (lf 12080930868) (lf 1187982) (lf 1187982)) (node (lf 93091568007182266614972436) (lf 100067101294636) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9002984002601856041108) (lf 1130494775330652172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566565) (lf 140753864188020) (lf 8389566565) (lf 8389566565))) (node (node (lf 31337759301641) (lf 918841538447507508) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 6715389548831227346974) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 82465519788054) (lf 8389402717) (lf 8389402717)) (node (lf 1720439936224313406) (lf 7969669061156398088212) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10773348923200854310916) (lf 819742003264143390) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 96716463925156082222497824) (lf 1135017068803883052) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638241477) (lf 140748495478820) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 1044936275599491104) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 140753058463776) (lf 1106053)) (node (lf 15503581351) (lf 918829991159496750) (lf 15503581351) (lf 15503581351)) (node (lf 1663171) (lf 1080973873409556526) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1107976778201088038) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3219847) (lf 1153056760509939822) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 7527055291976643887128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302181903) (lf 8855446078252865290324) (lf 5302181903) (lf 5302181903)) (node (lf 7584210991) (lf 1071965573368102982) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 105565196386356) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568620961942) (lf 698140415144149006) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 7986896951) (lf 127550328406024) (lf 7986896951) (lf 7986896951))) (node (node (lf 118757524684948) (lf 131954818023491) (lf 118757524684948) (lf 118757524684948)) (node (lf 1564843) (lf 8264961087021922041886) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1107970730551590934) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 9076626827968315326484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 9076861023945032040484) (lf 2483101701)) (node (lf 15570763942) (lf 109964048859200) (lf 15570763942) (lf 15570763942)) (node (lf 117111747289221) (lf 8265006135112823734324) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241481) (lf 130849266073627) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891447050372) (lf 1179715) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446959) (lf 8265006119719660945432) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 16844718088) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 1130538760896692312) (lf 1974385) (lf 1974385))) (node (node (lf 10256524826167014998022) (lf 819749701120606252) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93696104730989123407757334) (lf 13423345728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307448473) (lf 1098963530759962638) (lf 119311307448473) (lf 119311307448473)) (node (lf 1693418338862825560) (lf 1108016358136594440) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 86441664369572064459407374) (lf 10201727000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 1008893184392675358) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 129752774836256) (lf 843843) (lf 843843)) (node (lf 3424537) (lf 1107967979624333334) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1099009158747635760) (lf 1006706695)) (node (lf 59926672416805) (lf 1135023663994601556) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906183) (lf 1080973873946427446) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792429613) (lf 1130531062167699512) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911371) (lf 954852741401444376) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 98966650126366) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 138005084798984) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507124990184) (lf 1130537662727225452) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671546503) (lf 864786796906020910) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 131955086458956) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 972862741596012564) (lf 1827019) (lf 1827019)) (node (lf 141304224719037) (lf 140747018076174) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 319523) (lf 12214992950) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 9297969755648862617644) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 972867689868099620) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 1071947978161569824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188963496369373188) (lf 3195245) (lf 9003056061838852423768) (lf 1188963496369373188)) (node (lf 1062952877763674276) (lf 6346391613663047041048) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7315496973) (lf 8265096213702441074752) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091565) (lf 1130531062973005892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422740499) (lf 12885426211) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025331) (lf 11543363628) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564352151) (lf 882790748511567884) (lf 14564352151) (lf 14564352151)) (node (lf 68727329169461) (lf 675621309442588680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31338296188949) (lf 1080962877555081268) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526425) (lf 7822194193255813709854) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 1130493676490096662) (lf 15101305037) (lf 15101305037)) (node (lf 141303419248833) (lf 81367081943060) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11611185285) (lf 86871082909726) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238511067168) (lf 9298077842039919706156) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906676901) (lf 828753601303609382) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 140749836845088) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1108016358136594464) (lf 1597573)) (node (lf 100617059360903) (lf 1135002773273673774) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565911115702338) (lf 8855355985369596788782) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577847527) (lf 101165472088112) (lf 16577847527) (lf 16577847527))) (node (node (lf 1207006484530044932) (lf 3441021) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015105872015) (lf 9297942723055982067736) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 85221680726024) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927759) (lf 1107994370387132486) (lf 7449927759) (lf 7449927759))) (node (node (lf 810731505810817156) (lf 16912769148) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508519) (lf 116560312827956) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332377) (lf 747682759824424974) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 972867685371379720) (lf 16577781943) (lf 16577781943))) (node (node (lf 118759605084308) (lf 1135019267223158860) (lf 118759605084308) (lf 118759605084308)) (node (lf 1466523) (lf 864777995108745246) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 137999715434528) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227913) (lf 9003074038853966594068) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3293523) (lf 1107976775717486630) (lf 2483200005)) (node (lf 11745468587) (lf 112163608985676) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 1008916279774150708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535279146) (lf 138005084799024) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 25840603750407) (lf 112159850332195) (lf 25840603750407) (lf 25840603750407)) (node (lf 1369155863667154990) (lf 1008916277895102488) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 64327403610181) (lf 138001863180296) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913457) (lf 1062977065811017832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615582834835) (lf 918828892922937388) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 123158187999296) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 85222083526676) (lf 761939) (lf 761939)) (node (lf 1693417238545760312) (lf 76969035431948) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 999903581552459926) (lf 810731505474502680) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 9298113863140357341214) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 138005219033120) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7969822184643240591382) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 140753863868464) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 94568200896536) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127556839325892) (lf 954863182198456374) (lf 127556839325892) (lf 127556839325892)) (node (lf 110016382146554406048989228) (lf 1130534360702631992) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783705509597364358) (lf 10940039198) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 29140480991253) (lf 112160789856286) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 17181925384) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 140754334613612) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 107214061289518) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 16107044942) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 1062934734143586324) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 972855590743572494) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368227) (lf 1179726) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 8855256905078282829868) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 1062939682415673380) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 118753161773088) (lf 3391789) (lf 3391789)))) (node (node (node (lf 145137145552902) (lf 3244399) (lf 8781713156148537688168) (lf 145137145552902)) (node (lf 1062952877763625100) (lf 7526983234382605828120) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 116561655005262) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1130534361507938372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 1638595) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 138550008840236) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564253847) (lf 1044920335097200652) (lf 14564253847) (lf 14564253847)) (node (lf 139104664461525) (lf 972858889278226440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846101) (lf 109964250497078) (lf 48932092846101) (lf 48932092846101)) (node (lf 499755) (lf 6715398556030482104350) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 137998776008726) (lf 16980353229) (lf 16980353229)) (node (lf 1157563658807279808) (lf 1044916484389994516) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15369281669) (lf 810742500590780460) (lf 15369281669) (lf 15369281669)) (node (lf 106115624304824) (lf 1135001672419491884) (lf 106115624304824) (lf 106115624304824)) (node (lf 9003074085041038983332) (lf 891803996086911014) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408183) (lf 140750642249760) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 1062968266563715104) (lf 90117)) (node (lf 30239724199943) (lf 1008900884195442732) (lf 30239724199943) (lf 30239724199943)) (node (lf 140750441906360) (lf 8264961095818015064110) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274535) (lf 1130531060959739942) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3252619) (lf 9076870070726705397868) (lf 9597722763)) (node (lf 61026184060943) (lf 9297870665461944008728) (lf 61026184060943) (lf 61026184060943)) (node (lf 990904631520952460) (lf 1135039060915486832) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368015970476) (lf 140750642962500) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801122309) (lf 1335374) (lf 46732801122309) (lf 46732801122309)) (node (lf 6936804533563976614036) (lf 112161863598126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577716423) (lf 1130534357749841932) (lf 16577716423) (lf 16577716423)) (node (lf 1135041812513980596) (lf 82465519747080) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84628054252200188107210772) (lf 1135007169977540662) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11584834534455200006170) (lf 6715425577628246376478) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 1044920335768289302) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 7969732111551181389844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3342661) (lf 972867685371478052) (lf 1204363)) (node (lf 15637733541) (lf 1135006071808557108) (lf 15637733541) (lf 15637733541)) (node (lf 117111747322053) (lf 8855392014166615818286) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 138001997414448) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664260774) (lf 7084369463003828371480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096333) (lf 137998775795720) (lf 7584096333) (lf 7584096333)) (node (lf 132507192058031) (lf 1044953871208480856) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087250813060) (lf 89620801503262) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307581975) (lf 13423263798) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1130512367651176462) (lf 14564368585) (lf 14564368585)) (node (lf 7986815065) (lf 972878680487821320) (lf 7986815065) (lf 7986815065))) (node (node (lf 1302683) (lf 131954482479182) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 109961766617118) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589652184) (lf 101165472088096) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244301) (lf 738672804677025814) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 1153055656166457382) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 112159850348620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468229558381068294) (lf 954862082686828596) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 9224444023324234301610) (lf 882806692436803640) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593105864873598986) (lf 878288798956634136) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7717953587) (lf 954846689524039704) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632900) (lf 127553751547912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 1130537662458789992) (lf 7584161841) (lf 7584161841))) (node (node (lf 100615582834823) (lf 1008900885470511148) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 14228717652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955020955674) (lf 85222083657748) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585663037532) (lf 140746883858444) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 53330676293663) (lf 954846693550620696) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592311) (lf 8855220876281263800364) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 90170355744804) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 972867685371379744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 9003056044246666379320) (lf 10134610055)) (node (lf 130303739125925) (lf 13423018008) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 1008916280579457088) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873069) (lf 140749837656120) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731948684) (lf 11677491246) (lf 9731948684) (lf 9731948684)) (node (lf 93089501971846011145191444) (lf 138549069316126) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406084) (lf 738675560435449868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 140753461534830) (lf 2007157) (lf 2007157))) (node (node (lf 18143619768329) (lf 1135002771931029550) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 131956428636256) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 1130538756333289492) (lf 1810525) (lf 1810525)) (node (lf 210014640652350) (lf 9076770939857856561166) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 55528894341157) (lf 774706006990356510) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 918844286689706028) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1130537657895387172) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 17180262432) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 140751984590880) (lf 155659)) (node (lf 10847144912192639614982) (lf 819750799357165614) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 109962840358958) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1130534359494672422) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3449251) (lf 1153056760375722092) (lf 13624270987)) (node (lf 61026049777679) (lf 7822194189957278826520) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 8855392030659290234956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211051) (lf 1130531063107223622) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516071190675) (lf 14227767363) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 131953073193006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917878626533526) (lf 1130538755796418572) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1135041811574325428) (lf 101158828113928) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119309428007063) (lf 112163609141324) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548443) (lf 8855247890182446678046) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1071941933532561430) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 140747420860436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8560262117887677497380) (lf 1089541)) (node (lf 127555698213028) (lf 100065222443062) (lf 127555698213028) (lf 127555698213028)) (node (lf 117111478853765) (lf 9297978767246163886132) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145191) (lf 138004279394352) (lf 16175145191) (lf 16175145191))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 900825488791437336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 184725470445644) (lf 91269867290632) (lf 184725470445644) (lf 184725470445644)) (node (lf 131957436268718) (lf 1071975468972752984) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 30238650343447) (lf 783720904101576748) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 123157516910646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564270233) (lf 1062934733740933134) (lf 14564270233) (lf 14564270233)) (node (lf 7852597305) (lf 1108004263508508680) (lf 7852597305) (lf 7852597305))) (node (node (lf 18144022421519) (lf 1135023665269669972) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140541) (lf 7822338308443889827870) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 118757658394656) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 891795194289324054) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 1107986671322202160) (lf 13221798021)) (node (lf 59926672416811) (lf 116557896908878) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035937878814244998) (lf 8265006136212335362102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930637) (lf 972878684984377400) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87420906365063) (lf 109964250251288) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308936883) (lf 8855446045267516456984) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 130852286480392) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363561) (lf 140754334580840) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546515) (lf 819750800632234030) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558581) (lf 13690847308) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 1130511268542185492) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 78068547059726) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10625756967207516225560) (lf 11543904300) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228309039) (lf 7822230229749414133804) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130511269615927332) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 140748494503968) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 1153056756886061112) (lf 13355901063)) (node (lf 130303739076749) (lf 123155503644696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1008911876090347584) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 972885282054144068) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1187980) (lf 12080144436) (lf 1187980) (lf 1187980)) (node (lf 93091568025198314593222676) (lf 105564659515436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 85221546786828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 140754334679156) (lf 8389566549) (lf 8389566549))) (node (node (lf 48929945346057) (lf 98966985883700) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 900814494077648926) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 85222217744406) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686305) (lf 9002686729286012026900) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10773348927598900822020) (lf 864777999537930270) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779568176) (lf 918828887218683948) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 140754334023716) (lf 15638241445) (lf 15638241445)) (node (lf 3309873) (lf 1062950674377408544) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1071986461069115424) (lf 1138821)) (node (lf 12282290311) (lf 95667175931950) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 1135017068938100782) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1130538757541249062) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206988890263601156) (lf 3375485) (lf 1153056760912593012) (lf 1206988890263601156)) (node (lf 91277957943849737030778894) (lf 783709903281045528) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449862223) (lf 9298239993616737894484) (lf 7449862223) (lf 7449862223)) (node (lf 62129856700463) (lf 1130534361642156102) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235077) (lf 16107462768) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796951) (lf 13423247412) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568218308758) (lf 85221680873486) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 974951) (lf 129749620097032) (lf 974951) (lf 974951))) (node (node (lf 972878684850667668) (lf 131954818703472) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 8855256897381701435422) (lf 1564827) (lf 1564827)) (node (lf 6510288929) (lf 140747891458070) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 8560262109091584475156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 1153052357497307172) (lf 4630585349)) (node (lf 15570763940) (lf 918839886764146752) (lf 15570763940) (lf 15570763940)) (node (lf 8412670172896167502018) (lf 9298023803242437673012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145161) (lf 130852286480432) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891648401540) (lf 1597584) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62126769446957) (lf 9298023787849274884120) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 101165472088072) (lf 1728659) (lf 1728659)) (node (lf 7584211053) (lf 140751984590875) (lf 7584211053) (lf 7584211053))) (node (node (lf 10256632912558071889926) (lf 864785697394393132) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091751) (lf 112163071557696) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622395033) (lf 1107970730014720014) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693418338862825528) (lf 140753461166088) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 105014031999119) (lf 711652313672171544) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 1080950779504345118) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 130852286480416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 828744798566744086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1108016358136594480) (lf 1543577607)) (node (lf 33538393350157) (lf 1080987065535823968) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668906181) (lf 1135017069474971702) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 1062950677531951160) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911367) (lf 954870333587488792) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 100066161770526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 135250333057032) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663541484) (lf 1108015258624950299) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282224791) (lf 109962841055278) (lf 12282224791) (lf 12282224791)) (node (lf 4362543159) (lf 138552156323916) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1130522263658627092) (lf 2056415) (lf 2056415)) (node (lf 141304224653533) (lf 7969732108252646506510) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 352291) (lf 12886081600) (lf 352291) (lf 352291)) (node (lf 516143) (lf 7084369473998944649260) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1130522264732368932) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 1107976775717404704) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496369373188) (lf 3244397) (lf 9076843038133824847960) (lf 1188963496369373188)) (node (lf 1062944631225090188) (lf 6420178589958019465240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 9298113881832055013440) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 1062957274601717828) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 116559775957036) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967054535) (lf 891797947766325260) (lf 14967054535) (lf 14967054535)) (node (lf 139104664576213) (lf 81366008102920) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48930482233365) (lf 1135006073083625524) (lf 48930482233365) (lf 48930482233365)) (node (lf 864792845495992472) (lf 8264916051025648255006) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980386013) (lf 747682760361295894) (lf 16980386013) (lf 16980386013)) (node (lf 141304157569248) (lf 828743699054985236) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 15369347237) (lf 954849992085504030) (lf 15369347237) (lf 15369347237)) (node (lf 11806208974138999439392) (lf 954857684640317484) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16443547845) (lf 1130504672680280102) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 972885277557686304) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 140753461166112) (lf 1138823)) (node (lf 127005875364007) (lf 819754097892048948) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953868503918561476612) (lf 954858784151945262) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 138001057775664) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3473789) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458746023) (lf 6715425574329711493144) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 137998238859272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 1130538759688732742) (lf 7449927727) (lf 7449927727))) (node (node (lf 954846693886673028) (lf 16912449603) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65424767508503) (lf 123157382692916) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385241) (lf 85221681004558) (lf 5973385241) (lf 5973385241)) (node (lf 135805928259766) (lf 140748494503944) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269787) (lf 116553870327875) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 7822284265248361283614) (lf 2056371) (lf 2056371)) (node (lf 123709958095064) (lf 91269867290656) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260681) (lf 9076861015148939018260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 140748628820006) (lf 4630683653)) (node (lf 11611234443) (lf 13422952526) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 1135017069340753972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 135250333057072) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 112163273441356) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369155863667154988) (lf 1135017067461705752) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 48933972254741) (lf 108862053597192) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210993) (lf 1130533264412213352) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268893331) (lf 918841537910636588) (lf 10268893331) (lf 10268893331)) (node (lf 135801968320663) (lf 131954281152576) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 738675560972320788) (lf 761883) (lf 761883)) (node (lf 2072827) (lf 828739301008474124) (lf 2072827) (lf 2072827))) (node (node (lf 999903581552459918) (lf 819738704729260056) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 9298239963929923944478) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 17181138976) (lf 1876163) (lf 1876163)) (node (lf 3178785) (lf 9076861016248450646038) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 140753998102576) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 95667712540696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874296258756) (lf 1008906378532208694) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110016824881924623630434348) (lf 1098979474550980664) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 783713206245908618) (lf 10603749406) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412517) (lf 10603839518) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 698136016963354636) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662547) (lf 1099009161364930670) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143619768341) (lf 1008901984982138926) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825639449) (lf 16912449614) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 1130533258775068692) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 140747018207246) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 14228258900) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 900825490133614636) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 1130533259848810532) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 129749620228128) (lf 3457325) (lf 3457325)))) (node (node (node (lf 145137145552900) (lf 3285391) (lf 9076861061328427384936) (lf 145137145552900)) (node (lf 1433647) (lf 711652309242986520) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 123158724870222) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 1098986071620747332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161436819) (lf 13691543628) (lf 14161436819) (lf 14161436819)) (node (lf 101716973625493) (lf 98967723868206) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577667223) (lf 1130531059214909452) (lf 16577667223) (lf 16577667223)) (node (lf 139104664461493) (lf 1044916484389896200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31338296188937) (lf 100066497511478) (lf 31338296188937) (lf 31338296188937)) (node (lf 499739) (lf 783713201815928862) (lf 499739) (lf 499739)) (node (lf 1135030266232471756) (lf 882790749182656534) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141303352131776) (lf 1062930883167911956) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 99517413499013) (lf 819749699845537836) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 9298113870836938735660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1130512369261789222) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 972886377069330464) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 1071975465952673824) (lf 155653)) (node (lf 56628540203047) (lf 1080958478233501740) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 8855256906177794457646) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 1062940781927301158) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 3375481) (lf 1153052362329145452) (lf 11476770955)) (node (lf 25841409253391) (lf 7084324427007554584600) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 954875276826361932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298226494919463764140) (lf 140754334285892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645284720658) (lf 639043) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9002857885867424759972) (lf 11677581358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966907031) (lf 1098963530625744908) (lf 14966907031) (lf 14966907031)) (node (lf 1135041812513849524) (lf 972859988789870600) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84628054252200188107194376) (lf 105564055650368) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 810734799580200990) (lf 1564861) (lf 1564861)) (node (lf 778319) (lf 1130531059885998102) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 1153011674492731412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3162439) (lf 140748494602276) (lf 1335435)) (node (lf 15637880999) (lf 864791193677463606) (lf 15637880999) (lf 15637880999)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 118757658394672) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 900819991233216536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 184724396556364) (lf 10402136072) (lf 184724396556364) (lf 184724396556364)) (node (lf 131957436268774) (lf 1130531064315183192) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1237015) (lf 86866653634590) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 112162400469046) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368537) (lf 972862741193359374) (lf 14564368537) (lf 14564368537)) (node (lf 7986815033) (lf 972886377069330440) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269907) (lf 138549404860494) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 1008916278297755678) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 107762541953056) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 82466593570838) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 891813885987192880) (lf 13221601413)) (node (lf 1417261) (lf 1008918476381487180) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 1008905279020580916) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 1130511270958104632) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105864873598982) (lf 774708756306296856) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 92487031301390908245950482) (lf 1080947480969461784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632852) (lf 138004279394312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 1108013062084804712) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893319) (lf 1080958479508570156) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 15034024032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 137998641790996) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037500) (lf 9076861010750892507148) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 53330676293657) (lf 1080947483117223960) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 137999715532836) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 1062939679260966944) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 9076843020541638803512) (lf 11208351879)) (node (lf 130303739125901) (lf 112160387203096) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 918839882334961728) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 140754334187576) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731948684) (lf 13087653934) (lf 9731948684) (lf 9731948684)) (node (lf 93091568025198314593337380) (lf 95669054717996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 1130493675819008012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679253) (lf 140754334629998) (lf 7852679253) (lf 7852679253))) (node (node (lf 31338296188951) (lf 819754099167117364) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526455) (lf 138553498501216) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 140747891441684) (lf 6510321749) (lf 6510321749)) (node (lf 210014640521278) (lf 9076861011850404134926) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10773132750418740527108) (lf 783713206245113886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356228145) (lf 109962706141228) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906709733) (lf 1107975678689460260) (lf 15906709733) (lf 15906709733)) (node (lf 3178801) (lf 882806686598234144) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 1099005860212703264) (lf 286731)) (node (lf 12282355879) (lf 864786795630952494) (lf 12282355879) (lf 12282355879)) (node (lf 1614019) (lf 954873083842953262) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1098969578946330662) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3539321) (lf 9076897093423981297774) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 8264916047727113371672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449731147) (lf 1080980466318344270) (lf 7449731147) (lf 7449731147)) (node (lf 7584211047) (lf 1062958374113345606) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 138550143057966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621060246) (lf 140747891376140) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2023543) (lf 107756703186952) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 112163609403468) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056381) (lf 9297969747952281223198) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 1098963531296833558) (lf 15101321375) (lf 15101321375)) (node (lf 3457285) (lf 7969822183543728963604) (lf 3457285) (lf 3457285)))) (node (node (node (lf 872488965) (lf 3342663) (lf 9076770951952484466724) (lf 872488965)) (node (lf 15570616484) (lf 954863186225037366) (lf 15570616484) (lf 15570616484)) (node (lf 125907571875973) (lf 900825490670485556) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257865) (lf 129752774836272) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 864774696573861912) (lf 35737416622125) (lf 35737416622125)) (node (lf 12470512450370236071954) (lf 137999849668616) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 131957436235950) (lf 1130534362850115672) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 30238650327059) (lf 878297596391964716) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 131953610063926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622493385) (lf 1071941932995690510) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852466233) (lf 1099008059235991560) (lf 7852466233) (lf 7852466233))) (node (node (lf 86441664369572614550798358) (lf 1135030262339436640) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 9298077834343338311710) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 127553751547936) (lf 827427) (lf 827427)) (node (lf 3211543) (lf 972859988789952534) (lf 3211543) (lf 3211543)))) (node (node (node (lf 882795696851353733) (lf 3318163) (lf 140751984590896) (lf 882795696851353733)) (node (lf 59926403964965) (lf 131951059927118) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 109963377229878) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 1130522266074546232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96216999387271) (lf 89620398850072) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771155) (lf 138004682096648) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419347177) (lf 1071986464089030764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12282159251) (lf 819750794189783086) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 116561923440716) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 891797948303196180) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1071934784021987342) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1297089473536073752) (lf 11678122030) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4228309023) (lf 8264952087519248678956) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 891802896575283236) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 91262686642208) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3391851) (lf 9076861041537218084932) (lf 13356032135)) (node (lf 130304812884109) (lf 131951596797976) (lf 130304812884109) (lf 130304812884109)) (node (lf 7315497029) (lf 1080969471202017344) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823917) (lf 1130522266879852612) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 13423181868) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 137998104920076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566517) (lf 140753998405750) (lf 8389566517) (lf 8389566517))) (node (node (lf 48932092846103) (lf 954862087988478004) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 7527046288075924013086) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 137998775877654) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686273) (lf 738671705165398036) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 88255274414894044026257412) (lf 109961767157790) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568160) (lf 8265060173910305767468) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 91269867372582) (lf 16443613413) (lf 16443613413)) (node (lf 3195187) (lf 1071957873766367264) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1108015258624950304) (lf 1204357)) (node (lf 15503646887) (lf 954858788178526254) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 918829986730311726) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 140748629696550) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 7822203197156533583896) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449731087) (lf 85221546491912) (lf 7449731087) (lf 7449731087)) (node (lf 7449960527) (lf 1098987171132375110) (lf 7449960527) (lf 7449960527))) (node (node (lf 117110136316053) (lf 16107044931) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930775) (lf 112162266251316) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 738675560569667598) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 135247849324552) (lf 974903) (lf 974903))) (node (node (lf 972878684850667668) (lf 1080976071694614604) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056383) (lf 9297978755151535980574) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517664) (lf 140754333909014) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178761) (lf 8781623037976501747732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 1153055656032239652) (lf 2483134469)) (node (lf 1400875) (lf 105562780581952) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 918844287226576948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080992019110461640) (lf 138004682096688) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 94568939913260) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430828) (lf 109961363963928) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 138001057775624) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 140751985139800) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10256632915856673923078) (lf 109962706837548) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 101717107859607) (lf 12885540928) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627771322520) (lf 698140415546802196) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1693418338862694456) (lf 140753863868424) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 855771350710796430) (lf 774702708455473176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 1134993975838097438) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 138004682096672) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 972859988790083606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 140753461166128) (lf 2617319431)) (node (lf 59926672416781) (lf 1135039057157390448) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 918834384776822838) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110016824881924623630630988) (lf 1130533261190987832) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 6420178585566483398790) (lf 1008913529116033048) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 138005219033096) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541480) (lf 1108015261108060268) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12282159239) (lf 109964250431534) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 14227767374) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 1044920335634071572) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 1153012773601722382) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 417827) (lf 1638544) (lf 417827) (lf 417827)) (node (lf 516127) (lf 7527091331768779194412) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 1044925283906158628) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 140748628738080) (lf 3326247) (lf 3326247)))) (node (node (node (lf 145136138895364) (lf 3309933) (lf 9076861052532334362712) (lf 145136138895364)) (node (lf 1062952877763674252) (lf 7084261376612771282968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 112163608445004) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 1130533261996294212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 123156845821996) (lf 134702322573461) (lf 134702322573461)) (node (lf 14967054487) (lf 1130512367516958732) (lf 14967054487) (lf 14967054487)) (node (lf 139104664576181) (lf 81367081844744) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 109963377926198) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 9297933719155262193694) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 1130494776001740822) (lf 14832804045) (lf 14832804045)) (node (lf 141304157569216) (lf 882786895388737556) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 12148056197) (lf 1080950781652107294) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744825) (lf 1008900880974069804) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 882796796832153638) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 1098986069003108384) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1108019656671526944) (lf 1204359)) (node (lf 127005875298439) (lf 864790094165835828) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940561512599404548) (lf 1008901980485697582) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 107762541953072) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787531) (lf 3506557) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 7084360455804573614104) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510207053) (lf 85222083428360) (lf 6510207053) (lf 6510207053)) (node (lf 7449731119) (lf 140750776483867) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087250813074) (lf 878296495940796446) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 30239992635415) (lf 131953475846196) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288921) (lf 828747553117241358) (lf 6510288921) (lf 6510288921)) (node (lf 7986913385) (lf 118753161773064) (lf 7986913385) (lf 7986913385))) (node (node (lf 253979) (lf 123156241842254) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 8265006123018195828766) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 137999849668640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 9003083046053221351444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 9076861025044543668262) (lf 4630814725)) (node (lf 15772000427) (lf 116561655496788) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 918833285265195060) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 138005219033136) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448981879698046982) (lf 10939990040) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466419) (lf 918817892102406168) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 138001997414408) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194665) (lf 1071984265065775208) (lf 7584194665) (lf 7584194665))) (node (node (lf 87421443301511) (lf 94568939372588) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 138551351017536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 1130493676355878932) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 972854491231813644) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140077751713934) (lf 109961364504600) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 6715398563727063498796) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 17181925408) (lf 1876131) (lf 1876131)) (node (lf 3211553) (lf 1153052356557783062) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2617434119) (lf 3260771) (lf 8560262128882793775160) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 98966247473176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127557845983430) (lf 1080963973643878454) (lf 127557845983430) (lf 127557845983430)) (node (lf 110016824881924623227781164) (lf 1130537659237564472) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 783713206245908614) (lf 11544059948) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 698139315498287116) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 1130537662861443182) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 1080959579020197934) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 123159530176596) (lf 4362543129) (lf 4362543129)) (node (lf 2056395) (lf 1071941933398343700) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 1153022669206519822) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1466531) (lf 15033565280) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 7527136367765052981292) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 130849266073632) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1138699) (lf 3375473) (lf 1153051262549065832) (lf 1138699)) (node (lf 26941189349415) (lf 7822131139562495524888) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 131954818023502) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 1130537660042870852) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7748434236364146507923) (lf 13690830915) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577618119) (lf 1062934733606715404) (lf 16577618119) (lf 16577618119)) (node (lf 139104664330421) (lf 1071938082556772360) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48930482233353) (lf 1008906383028650038) (lf 48930482233353) (lf 48930482233353)) (node (lf 516147) (lf 8264925058224903012382) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 1130511268676403222) (lf 1826911) (lf 1826911)) (node (lf 1157563658807279808) (lf 1098959680723746836) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 125906229502117) (lf 918828891647868972) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 7527082325669036064814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 972868789379727398) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 1107994367903711264) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 1098997064119549984) (lf 90119)) (node (lf 10846928735012479320070) (lf 1135001673762045996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1130533259983028262) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3408249) (lf 9076897092324469669996) (lf 13624254603)) (node (lf 61026049810471) (lf 900814493674995736) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464460) (lf 1080976068271784012) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 1130522267014070342) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980840614172431630340) (lf 1597518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 116559910174766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577519767) (lf 1130537656284774412) (lf 16577519767) (lf 16577519767)) (node (lf 1103514964915290292) (lf 1098960780235292680) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094462613) (lf 1080969474624847936) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 7822230222052832739358) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1062934734277804054) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 972858889278455828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3211591) (lf 9076626836764408348708) (lf 1335443)) (node (lf 15637880997) (lf 109963377770550) (lf 15637880997) (lf 15637880997)) (node (lf 112713432342661) (lf 900819993112264756) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621357445551800420) (lf 138003205521456) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260750) (lf 819738700300075032) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 184725470298188) (lf 90170355646472) (lf 184725470298188) (lf 184725470298188)) (node (lf 1080995317913796782) (lf 1062968269717995608) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 17044108140563) (lf 1008895937332641822) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633159703) (lf 12214452278) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 1044920335231418382) (lf 15101272265) (lf 15101272265)) (node (lf 7986683961) (lf 1044953867785797640) (lf 7986683961) (lf 7986683961))) (node (node (lf 1269899) (lf 138546787237955) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 1135017067864358942) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 108862053597216) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 828744798566613014) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 1044936275599491120) (lf 11074183301)) (node (lf 26941055131685) (lf 1080976070419546188) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 1080962874132250676) (lf 13490512007) (lf 13490512007)) (node (lf 68726792478797) (lf 891813891691561016) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87420906365067) (lf 810737553325326360) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282405043) (lf 1134990677303214104) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 129752774836232) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107241) (lf 1130538761970434152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 1135001675037114412) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 16107765872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 828747553519894548) (lf 1810643) (lf 1810643)) (node (lf 1711436585662906428) (lf 1153052355886694412) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1297071879269629976) (lf 1134990678645768216) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592287) (lf 900818893063749676) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 828752501791981604) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1098968476816801824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 9076861034940148318264) (lf 13355835527)) (node (lf 103915460010125) (lf 10201186328) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 8855355995265201438784) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 891820488761327684) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731948684) (lf 12080021539) (lf 9731948684) (lf 9731948684)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 747682759690207244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415221) (lf 1130538762775740532) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48930482233367) (lf 918833290969448500) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719513) (lf 138554572243056) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 140754333892628) (lf 6510321741) (lf 6510321741)) (node (lf 210014103650366) (lf 675621310113693716) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10773348927599370608674) (lf 810734804009386014) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35737953509409) (lf 1080973873275338796) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443580645) (lf 1130538757407031332) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 972878680487821344) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 1108013059601661984) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 109962840899630) (lf 11745419399) (lf 11745419399)) (node (lf 1630403) (lf 1008916279371497518) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1130537658029604902) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1153055660998295662) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 9297933715856727310360) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449731143) (lf 1135023662652096590) (lf 7449731143) (lf 7449731143)) (node (lf 7584211023) (lf 1130533262130511942) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 1108004269683425430) (lf 698139315632504846) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 974963) (lf 118753161641992) (lf 974963) (lf 974963))) (node (node (lf 101165338640532) (lf 13423108174) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 7084369466302363254814) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 1130537656955863062) (lf 1826975) (lf 1826975)) (node (lf 3482023) (lf 9002839851673342902292) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 8707908128071660404772) (lf 1409359877)) (node (lf 127555698213028) (lf 1135007171320184886) (lf 127555698213028) (lf 127555698213028)) (node (lf 125908377247941) (lf 7822284277342989189172) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145189) (lf 138004547862576) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828891648401546) (lf 1335440) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62125695688749) (lf 7822284261949826400280) (lf 62125695688749) (lf 62125695688749)) (node (lf 1745107) (lf 10402267144) (lf 1745107) (lf 1745107)) (node (lf 131407344877742) (lf 1130537661385048152) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84022336846697872777953286) (lf 810742501865848876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104703966975552176150) (lf 138550679928886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622493337) (lf 1130534357884059662) (lf 123709622493337) (lf 123709622493337)) (node (lf 7047159865) (lf 1108015258624950280) (lf 7047159865) (lf 7047159865))) (node (node (lf 86441664369572614550798350) (lf 1135039058432458864) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107765) (lf 954849988058923038) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 138004279394336) (lf 876647) (lf 876647)) (node (lf 3277079) (lf 1062931982679539734) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1108015258624950320) (lf 1105927)) (node (lf 26941055082509) (lf 138548129792078) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1008916279908368438) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 1044936279022436408) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 83568118751256) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308953267) (lf 95668115193886) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530389) (lf 134150821412872) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837160) (lf 1130534364192292972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615985488007) (lf 878301994572759086) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 123158993305676) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130512368053829652) (lf 1827027) (lf 1827027)) (node (lf 141304224719069) (lf 1107963581577822222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 303139) (lf 12080775220) (lf 303139) (lf 303139)) (node (lf 516151) (lf 8855247897879028072492) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1130512369127571492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 972868784883023904) (lf 3227943) (lf 3227943)))) (node (node (node (lf 891803995751956615) (lf 3178861) (lf 9076861042636729712710) (lf 891803995751956615)) (node (lf 846771849111306380) (lf 138548666662936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167947789) (lf 1135012667535769664) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091597) (lf 1044942876092203076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 112161729380396) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352199) (lf 828747552983023628) (lf 14564352199) (lf 14564352199)) (node (lf 7852433461) (lf 140754334695542) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143619751945) (lf 1008905283517022260) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 774706002561171486) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 738675561106538518) (lf 15101305045) (lf 15101305045)) (node (lf 141304224555201) (lf 747678904554356756) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 12148121765) (lf 918821195066474526) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238779502624) (lf 8855355984270085161004) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15906676933) (lf 137999849750566) (lf 15906676933) (lf 15906676933)) (node (lf 3277107) (lf 1107986671322202144) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 140753326932000) (lf 1335429)) (node (lf 15503515783) (lf 1080959577745129518) (lf 15503515783) (lf 15503515783)) (node (lf 46734412128261) (lf 7822338317239982850094) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 140754334040102) (lf 15638257831) (lf 15638257831))) (node (node (lf 1207006484530044938) (lf 3416479) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 131403384971431) (lf 8264925054926368129048) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 137998104625160) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960495) (lf 1130537660177088582) (lf 7449960495) (lf 7449960495))) (node (node (lf 117110136283269) (lf 16107724912) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 12080234548) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 1130493675953225742) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 17180131336) (lf 16577880247) (lf 16577880247))) (node (node (lf 118759605084310) (lf 1080976073842098252) (lf 118759605084310) (lf 118759605084310)) (node (lf 1466539) (lf 900825489194090526) (lf 1466539) (lf 1466539)) (node (lf 141302345490649) (lf 90170355646496) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211529) (lf 9002983966861419020308) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 1071947978161651750) (lf 4630618117)) (node (lf 3154485291) (lf 954868683783176256) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 954873084245606452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 134150821412912) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 95668451541038) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369155862660497452) (lf 954873082366558232) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 46734814781461) (lf 107762541953032) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211049) (lf 140754334449752) (lf 7584211049) (lf 7584211049))) (node (node (lf 87421443301523) (lf 109962706051116) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669479) (lf 116561118134336) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130485979774369812) (lf 778333) (lf 778333)) (node (lf 1693418338057388088) (lf 666609712812425228) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 999886538786652302) (lf 783709907710230552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980123837) (lf 8855392005370522796062) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 135250333057056) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 140747555078166) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 1108019656671526960) (lf 4764803079)) (node (lf 59926403915789) (lf 86871619387416) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760746303684) (lf 9298077847537477845046) (lf 118760746303684) (lf 118760746303684)) (node (lf 110016824881924623630630956) (lf 1071957876786708536) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 711647915559436422) (lf 1134996726496591896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638579237) (lf 13423067166) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 17181138952) (lf 134704738771141) (lf 134704738771141)) (node (lf 140753663525096) (lf 1130538762238869612) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 6715326495144419672198) (lf 95668451000366) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 15033172046) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 1130531059751780372) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 828740400520232974) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351843) (lf 13691387980) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 8264961094718503436332) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 1130531060825522212) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 101158828245024) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188963496369373188) (lf 3162479) (lf 9076897081329353392216) (lf 1188963496369373188)) (node (lf 8707709974640019669132) (lf 900806797093486616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1080976074177642572) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1071964473856475204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 1638467) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577667271) (lf 972862741059141644) (lf 16577667271) (lf 16577667271)) (node (lf 134706483601589) (lf 828743699054886920) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48929945329673) (lf 109963377139766) (lf 48929945329673) (lf 48929945329673)) (node (lf 499763) (lf 6641611579735509680158) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 85222217875478) (lf 16980353237) (lf 16980353237)) (node (lf 141304157438144) (lf 972858889278324756) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 15369412773) (lf 1134993977180651550) (lf 15369412773) (lf 15369412773)) (node (lf 141300197728441) (lf 1080958476085739564) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 1130511269750145062) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 1107993268392067104) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 140753863868448) (lf 1335431)) (node (lf 8486322024707295297670) (lf 98965710815284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 1080959575597367342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 138001863180336) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458745999) (lf 900818891721572376) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583948877) (lf 137998641561608) (lf 7583948877) (lf 7583948877)) (node (lf 110620845065368920025317422) (lf 140750777180230) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 810737553727979550) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633258023) (lf 138550545711156) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054346960920) (lf 882790748645785614) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 7986913369) (lf 129749620228104) (lf 7986913369) (lf 7986913369))) (node (node (lf 221203) (lf 131948912164899) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 9298023791147809767454) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 10402267168) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326217) (lf 9076870022348193775636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 78582687194285503361908741) (lf 3424597) (lf 1153052357631524902) (lf 78582687194285503361908741)) (node (lf 11745452171) (lf 123158725263456) (lf 11745452171) (lf 11745452171)) (node (lf 1468216364241534982) (lf 7822338320538517733428) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15906726059) (lf 17181138992) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593097067773902854) (lf 10201096216) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3691421747) (lf 8855355973274968883224) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 118757658394632) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695729) (lf 1130534363923857512) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985504407) (lf 107213927071788) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 13691846732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 747682760227078164) (lf 778267) (lf 778267)) (node (lf 2056427) (lf 1071933684510359564) (lf 2056427) (lf 2056427))) (node (node (lf 35736342749209) (lf 918817896531591192) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671898681516) (lf 900815594528817196) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925351) (lf 747687708499165220) (lf 1925351) (lf 1925351)) (node (lf 3244321) (lf 90163174998048) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 9002983986652628320312) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 100065759117336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127557845983428) (lf 918844288031883328) (lf 127557845983428) (lf 127557845983428)) (node (lf 139104396091627) (lf 1107986671322202139) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 13087637548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 698140415009931276) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 1108016360619688046) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 1080971124630487086) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719541) (lf 131955623329876) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 1130534358286712852) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 7969885230639977381902) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 16107307120) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 864785691690139692) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1130534359360454692) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 134148203610144) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1153052362060709992) (lf 1006739467)) (node (lf 26941189316623) (lf 8264852997332330070040) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 138551887888462) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 1107993270875504708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 13691805772) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 105564793733166) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161600663) (lf 1130533258238197772) (lf 14161600663) (lf 14161600663)) (node (lf 134705544077493) (lf 1098959680723648520) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092911641) (lf 1080963977066709046) (lf 48932092911641) (lf 48932092911641)) (node (lf 516123) (lf 8855220868584682405918) (lf 516123) (lf 516123)) (node (lf 6510338127) (lf 891797948437413910) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 1107966880112705556) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 94567664304172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922748) (lf 900819992709611566) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986815079) (lf 1130522264866586662) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 140750776483872) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb847c0470b878e160c3c147058ade14b6296859a8d0f1c2c2dc87048d071a1c2db8682a40315cc3b5859e8fb722043ed51ff8dda1bbc63951fd8eea16828fdc237052147e62fb81fea3ef18ec35351f58db21c0a8f9c6d90be61c0a8f8c5730ee9087e1ef83e1043d47be1ee833ca3bb145c534486b901621aa3ecd1dd0fb107a60e7803504ae07a28f6c6d921fd47ae079811ea3d303cc8f3c0830051479639d8776a3c7441438351e18db21c1a8efc67b0ee5477644b88a4a3b707648ecc621043d20661ec912c8b4710342b78571087516862d185450b4120264568383103220228ebc32d23ab229c3fdc88b0ff5474e2da86a6a3a31c6c19d850aa39f0f6435351cd8b1a166a8e5c0830155035e04180d6a393076c11d8028a38f11048ce8078a343015c8d051c5a1420dc408c51c38c221a928e0c319041546fe1ec83f8a37b09ec35451bb8c1e11028dcc61d0d5111062038440a0ef41dc395872920c141de834872f20ed46de293877aa36b0b1c1d1505d8e421c7c82e51b387160e7413751b183b218742e751af83a2058c1938071235b082c8d5d0c50f29464e0309190944718748c94a21a356288c3758a20a3571bb43778a50a35301d43e1c7c3234f22443cb47e991061fa28d2c6270412466e8628862906f213441b47e5911e1f928c8d191233601d28d1d185106146862038441233f01d48cec8252337223c3ca5199803a008c06b519784720a828cac4c3113220fe445883ea3271b2435246df8b9e1cf436f8560a323101c8b8c82508850bc62f686c90e9a19f4178847f22e219fa8c7c4530c6946361aa835d1891462e0e7911903d922561e283ea8f1322543c488510b29222644c87350f171e2c44451898ad21d0a20ec4050839461e3e09185911e20928c1c54d0abe120a8c0c007012945fe0e781e8a2fb2cc456b81bf14c545ee15086a8a2f3083c3545177a2ee32840ad8c9ca2ef05bc0b18d34a2eb0ebc3a244cd8c2218d2178d1750d9217b43a6867f0cfa1dd41788393220a428438142f18e9a1b243b985990b2e1dd41da85ed099a120c2ae86ab220a42d487d823905e113362f684790db61c0438184cd0ac20e5485046db8e7a1b6a8bac6c90bda1d3433f867d0eea1dcc1da857122e2166c13285530aaa1aac88290b521f60bc638182f1074545ce20285d7083945c63ba83b50d56441485a90fb04721c0c17e826e8db71b6c2b0516f85ba176401c81eaa2db1bf43ad516b81e6046a059c1410b1e06f2057c0af002602ca865c3df21951e0e3c18594a2d315d42118482a2cf06741e6812b035945960ce83d1017606ba8aac3c522a9458e37c86f30b9d45861d886530e911e0e1f7875d90aa215c40a41b9834606e2201c5790eb9048e39d875b0eba1b642f685ce823b047400a81228803100c1c28400886b012421a4781801e1e0c3c0515f8c8211a28aec76722b7428c42747b191161ec28acc5d903d10b3e16783a2a2af0b1c19f515587560fba8a9c40d03ae012c0145151889e45128a7c5ef08f610ea8a6c23904dd1ea644887a890ef223c43b4d2f9a5e34b42b0514b8bee012c21b4821909a20828a4c8910f85451e16a8372a28b185489f514381ea0e8a8a0c0f30f93011c180811e8f0f1e1c3e4408f834e023a421c87b108544fe207844aa277103c89d513383e200a23d9d1330f65430634482a6905f4304417513d8c761a9289dc623089544e60ec821ea26f03dc0ab513581e6055a899c8a3109d44c60868113005144be2e38702a25b08e4153512b8aea1392894c1d90c46087a893c4af09d51e8e44187a2a24b0edc1ff4873910621ca891c57316a5448639d875ca23f224440e4009801200042ed8659083a21cc441881e8f1f1e3c417511d912e1f6288dd0ad10a14466410884d0f8d445e2bc8488a22b0ed48765113903a224443251118346069c06b47318e720c64398510f8dda0ebc3a3510d8c7619fa450c8a111461fc2885c2390545442630986348cf308e433c81f304e1441e2da871aa20b17042e386a4a20716d42db86a4a203161485b50ff8c321c6a43fc78f10fd43f68518892a1f70ed41fc50f9876a43de1b883f8a13f0db484f50f586ee0cb2879c35907d50aae1a38397055543c60ed81dd074543be87583eca1db08e413a50eb87e61d9a84dc68f213543a62338560a1cf1cec1de867b0ebd400638f871d20011e4e3c987f7065943961e190d0a1c7434c1f650e1a1a60faa86fc1ef077209ba0ddc0d303751fce44b87f284ef029c0fd8276a1bb10c401450db858e435a86cc3ab1691435e11c83b9074543561ac86ed07d61d14869d0ad101d434615f832ca19f0da40cb50cd822a0662865c1a3027e06e2864c5e70c69431e2f98438a18b223c3e540dd81760372356c3f307e11aae35585bf0d5903763498f4c81b7036c00d80dc902f22b41f587918f22205a861c6910e2a1d8a860c881115142fe3b390bd852222a43f0c8810fc142ee34890b98b121d9a85bc68f0ecd42d61ec87748fbb228c3ee50b381e600a2858c1a3037542be25784e6a15b225c44a50ab901a42a645187b2a14f161c0ce868f07aa1d9c0d790a591561ee642b87b8a147228c45050a186d6427e1d983f8a13b0ee4138509b879216143b3909987de0fce45088a310190fc61f9837507e1425e0ce8583078e06b284ac4650901) (ReplayFast.packedGroup 6 0x4ae66e68dcf0ac10aae1ee82aaa56f11bc20e5295a22648ea8cdd19b24754a2691d85d70076219488f841ea4e71804220526d80b24a52931c603041148ee2eb8626a46718043618441243f468c2545219a466491a908c46f22e5463e8c791baa05f1b0c360902ea40b4ad4307827f231d47463b88400a35f163485851a58c2244f28c7c82d0faa08228b6c0b70f014566030923ea1cb0584931505d8c1a4642451c62123a1225e02991ae9123182c8c9488f80aa4842385c1c30e15222e30191a49107174c94448818c0e48ea43dc06124e50bc631d82f090db014494a48618d6a49b242fc055248116b602e85ac90bb103490f485780c2486242ac71d20b921360e79158909705ec90248498e7645b2423c5e9231d06be0ce81ae83cf073c0f341ed839e07b20f2c1cf03c907ae0e781ea8833101420c441b880a106a210c405084121161a590e4836306740d841ad833a06b2103c1d1040d08260e8820883770f840dd443f880e10fa401c8571005202e42b88548f3f202c3cf44ad909a12b23c2c84d0f0920ae426882a807f220401f47f591161fd231cc8970c71200644b88008f1b225c3c64805914620123fbc8a30fed1dfe43d877e906b220c41a47bf91061efa162c89105891e8644887a0801f223c007463990da18e22d9c8610b6520e642f85b2900f21742d945439092150a402c8450a85200e42585429003211c2a144ad907212b21c1c80707051fbe40183828fdb20141c1478d90020e0a162c7ed05891dfe3f782c4807f1e3401f400f8efe003a3c2c785001d48a63a685ed24514ad6307806125671244220527580b649d2904c5212411491e0309246861b103c186421f83b2087a8fcc1d723f107a62ee81e8a37701848dd40b3834602ca8afc41122bd100e39d8402a2cb161c8b24435881a10d287dc3d921f5453e206914ea24715c489140fd834a03f2121c1db048511a62088468a12f070c84b41ff83ae07fa21dc40d0875190e39f86428eb71cec3ad47598e761d623abc73b0ead0b4e0ee82d2836f068c0db41bd834606f20dac1a303691d7e39d875e886f103421b4433881a10ca894c06d2251452e206914aa1cf15e487352b1872e0e4419f52af8e2a2742956c29d0d554aae09b8028a5531ac435242798b4e1a7a139c273071209e2950c54307064a8442552a780764872952c61b227d4a8e31d867c85f317bc17c50db87ba436a950c857100d4a7e16a811e8fab202c3ea529d88ce121a938c619245e43fa8d2c1d105021ae48d2524d80460362916c40724e145c62038863111e45c28f9d22d0c4d20f644b883c820f17cc926874d096a47cc16a8106a43b10142eb921c8887101c221441f880a107a105c1d1041548ee0e89275051648ea8ecc06903b20cec8ec529b8bda493294cc04900514a1e02992970f5e4a1a94bc02f02ee01da915c1d124554a563019240a527175c2fe86b90c4d4a4636c925d8be64972947c04922d54a3631d874d0cf921ae3cf886b0c4d4a2e435879ea5131afc313528781de058409944fd8a0613f23cec79d056e21343f544cf899e1582942c57509cd21c644888708f4b223c3d24879910621e2936c2550bb611cc93647d180ae057407787d0a5071f2c15b528181be49fe13d82b68fa30c9c3e89246a48717a4921527d84aa11cc04a524389b2490a3ffc8a30ffe0e0a3d7c7af10f61e6a92cc61524b149ee0e8827f00f246ac103524183a2490293cc5e524ef18ec3638680a4eb181c24c8440a4e7101c3079271062e491a276c4db0a6913a6274854709d949be030926e8873103421c5271a466110a3f2c0c10f4e20a23e5c7e50f95498e01d84bb01de107c099881b0f57223c3d545ad8b5a169418b820a85f31034022926285df0be417783a2a4df48dc919807b83a201ea936c6370cb149ae17f811ca4d3010485952678b8617140145219880e0c9c90c9247246748cc4155265881e1794022844f24c711fc21b447d88fa11dc2b052598bd2496227ec4fd0ac149860a38196a4bf1b1c8fb485b9122216c2d9525d89c20bfc383525b804602c28e0c1d100aa01ee30691c080f301e4000807aa4b3113c31a5257880a00cc20f52558d8e184435452538d8e44f2921c40d2485494636386a8a49f489c33e524d8db21d3438051a784820e8a40ed1a71039492e0198510a4931854225c40f08a2112a921c0492485491e0e8860f0415491630886aea487114c21c51ad83a205a418b91ad00f1490613f8208a47f101c3078442a47b09ec06f523b905648cc1045239808245aa91bc407243120964128169111e1e5403b5235a23e209a919c84d0fa548c630c90ff0b8e1a9a917c5c70d5d48b68c28862a4570a0410452298cfe489e2e387008a2310142ef84b9083d143e287854f0a214896036913aa4471494910c4af0a19487e36c85f30b9d487625d841ea18f1034863521b864e483290cc60b0885485e434921580ee0d16426879c86870d0c1c78344a2df073c8b7520d83a248323d3c8830f4d484e00a801102ad48460e88209241f46ac03b520d8c06017410547d182661f4443d87ae861b019c2254309861a0e1c184520b833a16041ea8765214a06b2904c56f240f162c2cd4bd18282163c2864bc597a230cc1d88bc497a30eac1d383a917a13dce9028f7302ee3f9a902c17503023dda901d01f1f96)) (q (ReplayFast.packedGroup 6 0x3640d4827b0262498c0b4903d26c308848335353808612a48278f2f00a2420c005907b0bfa1ae414180750f320d143f48869056e48ec313824520da17548fc8301210d12a6005907b21061adc25493610952190c8378f2f006641b40189031005e3e6c84184951eca020c03380d922a609ec0798fbb26a63cbc0178f9b006641b401890310c8641bc2fb9083092a3d94041806722a603d425480d901ae0f84005907b0d6e00ac2fe8ed71daa189c2ea908709c20c0434381ff077a09841d153539e5e00cc8368001001641ec4318869218a0d149318079207a05ac311930fa0ea113489f44a9a106002c83d864320de3cbc019906d006240c435b802f1f3600ac2fe9171210e17542548627092a21a47b283450106019c03c901522a6058c9a944a9801641ec0158f2f006240c4019906d005e3e6c8b890870baa190c83790830bfa1adc3138867106a129c254846b229611349879074a2e317dc2708301087602940ff46439e5e015c841800b20f617f4321804520da175c8b8800b20f64bd484153618da229329aec62725eb1ae482752bf89c24bd2321cf2f00ae420c005907b0bfa1adc24791f30c8611042e885d70baa00bc414906d210e3e6c41a84e1094e11ac21d46439e5e420c005907b0bfa190a8f9c5fd0d6e123c8f952698bc64c12005d083001641bc827926925c240f2934d083001641bc3038f2f044640c401886428103012495f400b80163cbc040800100a601547dd903d266a01e43cb935d223e4524836922b03b2019c20792b726c23d147cd808324d10206841904f1e5e02047cd802f267a01c43ca90c50b5240f43cb914900164d74836922b26c3178c992935f844a419a9aec06722a1020600580671e5e02040199333a2a241b2040d04f2106002c033840f1e5e01d43cb87950f32447c86287e9106a16a481e81d926663d140418041010200a49a9c0f31f754cce8a2844f20da4adc915c22320611a362f4843681030494841904f0b5240f40ec800b00ce185420780830082020489c8029059a08941a0821f01bd16a6304922a81030104827908300161aec13d82b7048a020c03380b108d612ac80a91450b26114483a400ba09e420c7978f650016419c2d490c50102089481e45a98016419c12f8f2f00a20f963ca807485af093c04a425f9e5e00c4113903080173cbc8279083001600cc017906d1f36490c83a818104be1e5403c425f9e5e43148c2808124ea40f483780c380da4542005cf2f210601449ad8795230a49d4005906e8103182442f400d85be4d4a005d04f21063b4c1418f2f26ba01449ad87970f2a1e643f4935f0f4a030c060800d0016020412f9361218a1a3492093332079097e8a482b705720ea41f383e50b121d9445288ab223a1e343dc825f05ae06b40f583130b520b129b0cf2f00a2413c9ad908305064d7c3cc88350fd21aec25482b90b220f8c84586330ef54d7e24a9082a6bb3cbc827908305060144016807f26b61e543d2849501814d6e03a8f2ea6b301ac8a2535788d64d562f1841ca68718240169342a6a717840f55351a69201da95bc5e3256d4d3e303934d805a190e24791a088cb1194321534b858e0d029a4c17d20294d1e0bd9014a68b182402a934385164d0603a933fa356082299ecf2f02ba05dc99dcfbb267313e483a5337a28a114423792cb20e94cd6797822509f2419c0c09074a66701b48a24437889e10da996c60700ae00b4247932d08814cbe028932ea663058c80a532fa4ea4cb68ce8072a6570f5c85051f3a3e61102889c41d2226189a994c035049e45fa993d2c921154c9601d932385ba07aa990c05d062e082a98fc2c707ba0d0298ec5450a194c6e1dc90eca63302942425317822a42ba98ac13b01f94c4e1ec90a0a5eb4bd483a5311a2922194313530f8b264052919c49124654c362a7859a951341b40ef904f1e8a09cc242824f08de2a22985c03d0bc64c1416e930990461e1c0f541cd87ce05fc0e6530780c2183c91553058976107a981c6c322e345c43135301893a2702964c61125914bfe3618626a5fb06ac4e452fb876a0fe41c88274a5f307ac81852f78e5e41d294fc03d083e07ac25a929ea337180c8cd52f58e52421a245c44d20da1adc91d42d98f2e1e548a490c503d645fc104820b075a0b6411b83cb0f1a1fe41964485890a152424552f38c1e0184978d18508854b8630780610502123c8c752cb80764b8294ac601088220a48c2883510c64b2a26ac29d0c3a44e2267d2952421057e26a84ce825f03bc0af812ea5df017c221426586ce0fe2042c2650c7e0212976c3d707f54bae2ca880110a11f9602d927505061f92974c2c706050a5e14b83a2818b09042e740c3818a001c06152d5a5aa110296dd18525b54b9e141869ea5cb138421d52e38506284a2dfc5bf0cf902160428242a3770f6c1ff51a388da45ca252d1bb23461292970c4bb08354b7e17f84e2a5bb0f641fe52058ade139202cc05924094b6e431923aa33749b4361919aa5b315c424052d78c76217296ad1a3094d4b4e08780fca42300dc90852d18bbe107a916d22d04154b3e26c8438a597129c313846b25954b362a8859ea597174421b52c98d9618d2963c5a5083948d691a8442a58b15442cd52c3906a207a84dc2b321354b062c681b6a57f138486352bd8922276295dc467011d) (q (ReplayFast.packedGroup 6 0x413a97cc2dd03c948ae7cd922b20f64be4827533d8bee4d9a97cc297207a3cbc0178f6525ab014492e926ca4573cbc0178297207a3d94028922b267a41bc307904f248249763e9834500e948ae797802f1eca01440388297207a3cbc1139031005e3d9402887970f2a447c862904f2482422c2d2860f210e41bc2f3925d245641d292ec00b08a24c9a915cf2f005e002c982906d09a3113c993429789a241ec14b935ea1171784170807115971f0c0f542979596134483d82971e5e3d94005861d00a248ac818803126b61e5c88f925d1f7605a497c908b20da0b5416e85e31f364b5408e525d9e5e4d1c268907b1e5e413c915903100623d94028935b0f2e45240069087223e2b2c14b800b0c3a422c16a82dd1f3603cc92e8f4504e6093c07289b4a4bb4974020906d253f178c94f530f8b1e42c2915c4d1044641ea565c4d120f60a5c7b2800b0c3a0564565906d044a419c91592f99e5e17a4028803121160b749ad82df1f361e5484384e10092461421c844f20de4bde248843e95973cbc0198f6500a2413c0ac84d120f601cc3cb9149044640c42f193291e8a134483d8acb1e5e00cc7b2805102b201cc3cb9149223e107423584d120f6088c818917f048a03a405752d59e5e00cc25a841ea5671b74169525d80821384090508b9e5e00c402880710f2e452400690870bce1e548c281eb0b4a178c83686351e5e014422792b320dd2b2e2f1922a89bb010409044d19e5e1344836803300161874845906f00da175c7b28051209e01d43cb911f083a107c25a91490c4a0a5c361913f08be14ac29384f91f761374562cac5093a2b2a26ecf2f02ba05a47cd9067023a088416a92f889a3002c30e908b20de01b414b8f2f1eca413c028930f001618740368f2f25aa01d41a288690d861e5c8a4872f0e52419c84382212062073c2ec884d03d64dd4313824505aa3d142d8804524ba3e6c97b84dd09a24d849b98423227d4d86036840f03b23b5c76a9376a5ef17cc8f1525da20a497296acf2f005600c401790311f3608842fb906725ee4b3e22692cea117413c7b2908b20ea4d8483686c325a94d863008f2f1eca00cc841508b9e5e18047b2805126d64d8214bcf2f1eca0144358937121160a5c83793532062088483392f725ab3cbc0289353206218049b1846b09224b529b1cf2f22be13647cd8491005e468214bd08b00161874036930f052e422c9b18f45008a01b420686b103b23cbc76b8ed526c21e5c1a2914910d21cbc3949067210e08842f990310876073c01885d9109a137426884e10c4e09147cd85b126e64dde07680ef00523eec04385050ac14dce3c0807d01610a5e005861d211618947978ed71daa1b5c9b98423084a113483a93610f2e4524397872920ce421c1109031006217640f582d50d0e1c1c3a885c70dba1abc14d8296a6c33cbc03a8079006206049b09030a6c7002c30e806d2116413c797802d00ea1e5c8a4937526c640c29bac5d92651457e2fb804b0875422e3588f2f20da00cc2eb80750f2e0d1488f914910d2107c20e923b08d6180483784ef24223d12277c00b0c3a01b484584b520da175c312937520620884833872f0e5641d484384ef227d1d3e1eb909e89df002c76b8ed50a4e457c277874f0af54dd600584b51e5e41b40198ed71daa07ac16a86ef210e1a1c3a7937308be13bc8afc08722bd4dce036800b0c3a44fa9b8c00b20f64dbe365908aa6db13e497b536b8f2a461495953698fd20ada9a9c60100624d362ec886aa10712448d045b7806601da254c6ab0015122e2e385b70e0d002e841800b20f612a47a2848b2062413c97ac5d90bfa1ae49889328a5cf00b48b8c05100e9122e841800b20f64bd4973907522e20d1443484a91e8a420c005907b0bfa3cbc91d862720da17442ea804b210e4d3426b906f091610e2973d1710f2a43148418f2f25ce40f402a85a9209d4b9e005935320f545c68b88fbb1e5e4da402b807925ce41ba9b4cf2f09523d14998c02d00e945c679784a91e8a00b4029933122e240c4797805309523d14841800b20f617f43cb8345223e21a49a69365242241bc2e885d520da421c025936920ce1cbc83a848b09ae10e29b4d17120623cbc84180530f2a4314110904f0b5240f29b3c04b08714cc69988076a6cb00b42fe86b710d721ac03a5171801641ec2ec8f2f00a612a47a2802d00ea1e5c8a49329209d13be27984ef0ac112a6841800b20f617f4797917120621764254904f0d72189c9aec86926730d1403c464388d61072254c00b20f645c481885d9210617f432184a9068a21a49ae46438c8641bc79780531f764b9e80a817d267112a6254935aa2e312a479791711eca014403a91711eca420c005907b0bfa1e541a2887710d2413c35c86270b4e125497351718c8641bc03391711f36420c005907b0bfa3cbc82790150d6e05bc03c834510d248ec836936700aa4d929b3d083001641ec35b85fd1e5e3e6c80a816f00f20d14434923b20da1e5486285a926cb40f43119363a27e113483a93538e5e4d828b8c04303ae12a4321906f081e420c005907b0bfa3cbc9a98f650106019c01480f31f76014c03a834510d24d8c35b923b0c4e41b42ea9171210d4d8e79780430c8641bc20781d726a63d940338083005203cc7dd8053095201d43ca87ab218a03b4005907b01ae) (ReplayFast.packedGroup 6 0xa5e098935a84cf46a49944261810602c2076cf2f006604bc09880bf081e019c228935b20ea1e5c3ca911f229243143d58511210e0984818822720ce13440768fbb04ce3d14237933708363e6c25a8047060203cc0904267825e088c81e81d71e5e00cc09880bf0086020c01480f302963e6c06f930504f6169410440ed825e089c8338223207a075c7978033080a04c405f85ad062e439420e81331f3611bc076804723ce3d12130cf2f006641d42889087025e18cc318800b0bc607ac20f82d5096a478a098c00b025e02fc797804f00a6015402b8fbb207a41bc99a829d044644a4191844f20621fb40a38083151104be797907b066640c4097805300aa015c7dd903d20de08849b69066825f413c130906f20f604bc7cd800b017e3cbc017935b068a21a43cb9149223e0c8c3618131089a41b42eb841d083e484491d846b1e8a180c277903c826341ec130906f025e3e6c36183332062002c05f80671e5e00bc9ad834510d21e643f487950f5643143cb832320ea117c0bb87290e5e012c843906704420bf481e91f903a2180c931820b048a189c13d830f057616ac1f1837304ce3eec07781310f0206a403e80de84cf04ec0a08f6522a504be1338333206202fc130906f00160c8c83d812f20ce1cbc3959075210e148c180811c825f099c1999031008e41ec797822105f640f482786030f92218c4338869218a1fa41a29263041609ec187837307c604bc9ad8033052d1f2683d83332062088481e8603209e099c130906f1dae0d14361907b001602fc191833320623cbc91d862720da1754226908720ea13843e480f300f205ac7dd4ed7a0f60ccc8188221207a180c82782fb04ce011c3e987eb24c6082c13d830f06e60f8c097923b052f41b48fc8245057504be097800a84cf0984837800b017e0c8c295845f066640c483d829722be11ac1334297801602fc191852b257d099e797800b017e41ec0ac80790f3220d4191852b20ea413c80a86c30b2612aa130c333206241ec797843d254a00ac019802f005a41b47cd8f450bee098413382970872063422e4297866640c483d8261052e099e26c92be84c30ccc818907b017e002c76b8ed520ce1cac843830109c204741188065010617dc20681d7005203d4085810d03fe457c1338261014a0e8c14f80d8a54b41ec300929fa6b648b69788794a43b019426a4f6581b6020c0754ed38bb200c43cb87952292431442681eb24c60eb411b84c089bf00c48d4937486673cbc199906f00ae41ec82786c326a50cce0ef80bf0016019c26f8f45010608cc11684d5053a1fb419980df1053163c0dc47ed89aa0a740a980de8f4f4d4479744dfa0f6002c05f80671e5e00c40ef904f26ea08cc11687c709aa0d1419a807500a63eea268cf2f030205a499d44c18c060154931820b057e0f2c14887e10fd9129630185d925fd0c8e03392a4852f0bec08e41cd805e4a5c40e921c839713049684135861e48b2097c6b10d5502fe09a8f2f1eca014405f906d006601d43ca90c5052e40f40979031044e4cca097cf2f017e41b40198f6500a201d43cb911f026a04bc0e5818d20ea144425281871f7605641a4914901fe0a5c81e8ed322fe07ac1d6904f048e49ec18e83230ffe1fc417341cb9e5e3d9402880bf20da00cc03a8795218a0a5c81e9347026a3cbc7b28051017e41b401980750f2e452488f812f052e40f42d28603083a41ec2358227206245fc122904f26523d14020929f004603a40564135a0ce3cbc7b28051052e40f480a817b026a3eec18b81cc826b3cbc7b28051017e41b401980750f2a431414b903d026a41bc3079346826b04d47979067202a05ec26f84d10f4e06a47b28051017e41b401980750f321efc27c90750b260d4c0e547a79e5e3d940288297039a40f226fcf2f20ce40540bd8f6500a20a5c81e830f039b49ec8274135a0ce3cbc7b28051017e41b401980750f2a1eac14b903d039a3eec18b901502b206ac09a41cda0ce3cbc7b28051017e41b401980750f321efc0978189202a41d42c981cd209d134609780f31e5e3d9402880bf20da00cc03a8795230a0a5c81e815700d648fc83744a59e5e3d9402880bf20da00cc03a8795218a0a5c81e85a5268d0a260968780817f04bc14b903d1e5e3d940288ed309be134483a924320f602fc818803100ea0a162ec80310c0601443cb87952292431442681eb10da498c10582bf075a0a1414487ff0fae097205fc297207a04bc02484d120ea490c83d860309b23cbc7b280510bee457c967846b20de4ad42488829105a468425287a70f3e000c05f807903824052268c4d11e5e4d2403c44d1852e40f47978f650f2a43142689333a0f621b482744d18f2a461414b903d1eca002c2f492b509a241ba915c2d522db063408e44df852e40f479784df20f6180c7b292e70f2a431442f904e89bf3d94797802d052e40f426f906f0c1e420a26fc5e9025e490c024844f0872134c26f8551228a01ac28644df825e17a4024844f0872137c21b8091090d04be14b903d1e5e3d940288f9b005e48ac833817500e21e5c097911f1f7645b42d2860f0c0641bc83d806b09f241d4999935f805e4c128b6cf651e5e014414b903d1f3600bc915906702ea4d7a097c7950f5643143cb81d126420c5c07785b1040e45b4097535f80e21e548629347a482)))) (q (q (ReplayFast.packedGroup 6 0x1dc49e753eb8e6a41ec3b253e9a14a06c2860c0b521814f969f28290a7cf298c0e08b448fdf1fec3f753e58f721f8a7b2c56f1ec94f8e10682a2a7c30afc1e786ed069e1c5417287330656077c312820104554f7e07f851503314f7630c86a6a7b71db420053d986da10029ebc58120614f5611b82af04b94f4e329856d0e9545862b69160a7a30e0412382e4a79f162c2cf44c5907e13129e6c21923dd4f2e1e483eaa79319b433185cea78f0f243b247fd8ffa2b5a132c3d704c94f163fc87fb0fee42b445388850e921d8c39b86450d121894367539f8dda4e7a9e1c36507f14f060f782c906054efe42793bda1464ec62c0903ca6db1c5439a47fd8ffa4db45985349877a4d229cac5710b354e4605093b0a16f161c1ea90b6a6db4e443fe917d271a27549ca8529277a2c4c3768b49077a15cc9a4936d168e4e8e9d18b3ea77b4e3429490cd16861bac5a4858b0ae6166a9cac7fd271a45f42949394a777185c31a53b78d221d9a9d8c09b00514e561e387fd22fa4e344ea93b116264eec5a083b9276e4d2486c9394a76f16845a387750ae64eda9cac3b926922d249ca8b430ad61d1c44990a3240e1d9c81e854b0a9a1a7459190db16014eee2c38b40a77307bc11453b18ffa4e348be93b127654ede9b6849f167d4db6052867b26d94ed62a88486a7674e545a153b18ffa4e348be8529096a0b544ea87fd22fa4e440cc819701e6137407553af8bde10e2870d0e10e8d4eb6386812506854e463fe938d0ffa4e448be53ab9126428c9d4c58920793cbe2b587351e5e1d1a9c8c36f27214e9e8698748a7234e444ea8b1327422cfc9d2c529079a4e8c5a385a10ed6162438a8b490eca15b495253a3893e2d029d0c0a501d54e7e15f9376a73b08041955377875e4dda9cdc7fb0f6d4d262b99348a7331c543b29397a0f61cca9cac56f0a5e481a9c8c7fd272245f29c9c4b101f94e461b48b22a6931dac9a4538f8ed616829c6cb3103862d129c5c893221d4e0e2c380bb03614dde17387f511321d1a9b3d1d904611ff61da938326ce4ddc1fc83d707220e3c35884010ee616241ea8b230e2a1d9445387fb27122c4c1a782bf0ffa0cac312820104614e260f79387270b1d3413847fd876a4e0c1fc83d7164616241ea87150eca229c3c587fb071e1ff439b87330a2a1b8c9c3938516254e1e0f78304a70b0afc1968125032d4e0e1b887fca7030ed483653778ffa3e6c9c093670ffa4ddc1b3836d16464df45a453818eda2d1a9bbd37716914dfe3778734a6ef4ddc1da83f907ae2c8c9bec589207a22948568b450ad2443c58953798d3a31329bbc3b507f20f5c5918b49076a0fe41c78589207a2294856937726f14dee08a86e3060d4de65a1811503de0c0a9bbc3b507f20e44375856b0e8619149b9c1ef04e14dc65a3837123a14d9e3fe93671f354dbe2c585290b394d9e3fe83710ee22d1c87d858907aa4d9c9a88766a6cf1dbc9b38b48a6db4b142435367a6ce03ac4ea5367914a42b41da83f9071e4d9c59f80a513a94d8e3a487450ad61b8c3769362a6cf15b4325910f0e861b8c375936396862c4c9b0c115060d4d6e0328028a6a31a443478c0a986f1bac3768c368ffb1ff453153498ce24482978c6eb23131c54843903ca1eb40f437588a5215a46223fec15903824bc44ea917d21ea1ff45a2533586aa1c5481e86eb0a36421a3fec77107fe41b41eb91d10b120f545808b23025643443fe87b9266943461a4836b16261c5486853478ce64cee0528274a1eb43d40528b47168a15c41ea8589264e039c05a8767114a22ac85687b9036204ac591858b24124cac2cf8b4316261dbc5a493378ad6443a87acb3f168a2d1c993858907aa1d9c45288a7115642b43fd87b9266e10041fc876f07ae2d24591856d0c9604ac1aa871521ea1d2299bc3d506924cdc3b78b490ada192c887874916260ddc9958b2302561c5419653378b120f541ff906d07ae2c04591812b266b06c4999c0bb16814c9e3478b4098f702ec63d52f1876a45f2968c58d21954b3e1db906ca02b0f8480a52bf87aa1d9485281aea55b1a743b352a5914a4a7e856910ea3cf0e5c13851e38ad61bac3a350e58e2a4242859d0fd0e8d421e39a907b8f16229a83ac803115541be41f84c2a0db0f641ff506787b20a9a827c585207b0f3c818c7150ec93d962c58f64a02b033c8d74fbb8ade16727cdc37108013d96290859c9e8b033c1534f2f8f16226276bc4690ac12a26137823d0cf91f262f687030b8e19f23d5c4db0d0d1e9e092870d06811e0610682a08b570f5c1b383fc89df015430784d1a45a01da12fc5e3265104c64e089b7017626ca097c05100e103b60ba9325017f1f0c03c400b801602fc09780ed064641bc098860f207a0894268413184be002c05f80ed064641bc098929e89a302fc26881df025e002c114936f25591346818800b01da04bc2f5932684bf002c05f80ed064641bc0978f2f005600c4019802f005a097c818906d1f363d1483381d704461034041903d10f63eec14bc063216503b609780ed08a641d409882970f4e04bc076845320ea3cbc12f90670953060403c4297825e03b4227906f0f2a431414b8131017e002c13d829d207a0cce3078208852f04bc31984a881db41b4076906f1e5e00cc0978633026202fc00582970f2a4614956923f2079) (ReplayFast.packedGroup 6 0x24e4954891d05460764014941f11bd2476a0f81a5034e24b4a1d891d1d9a37641408e0503b2509c014491d925a069c0d180df034a069ca1c81d90052103448e543b925a069c0d18d010506037c66d541fa876507c67e52a99272265c1c5839d04ea157c0d283930a9a069c244840d005207641519437287224b4a1d92a919f950ee12782551bb150e6a1c828304fe3822a1cc55f0aaa15342ad8d19050234baa1bc1a70346037a49cc99707160e7413a855f034a0e4c2a681a7034638b46758e331b8624e412b8489081a00a40ec82a31bda24b4145943581be346a4cbc38b073a09d42af854d132e38b467588ff090e24e66e1825708e224e247fcceb1c5a157c0d2854d034e075c8a980290912387423988fea553339c66d8ce304fe09444964997a552157c0d2854d034e50bc128825519c6075c8a980290912103ca1486c1132e2634a19c63308b150c60d381a301be09ec9a0542f87160e7413a942e92770f1c1f64939834a069c49c893b005124760d1893f1276247405d8d1f08e6336aa17c1a5034e237446f8028a55306940d38cfd255200a40eb8dd9049e0e2c1ce827511b950b6227822ca5530e2c1ce8275255233f4702840f1d1a0184307840d1ce600dc0d381a3198e01d43ca90c5248250ae104923d1a554aa60d281a703b21874014840d081e1724a158cfd1ce63a3401b942d1bb2088c6638eb900ae18042eb8075068a21a49548626a85b093c46f5427881a39cc2f18037081e3a34a138cc6a85750aca125311a6222132a15c54d0abe10342448251127650a6238846d19e1509e02b8266a84b103c206942504aa237aa12c1a519e233cc67185db0442088c6778c9519f200cc02b86bf0c02189c4328869223e0d1420f8077096a05640ba811b19b9508e6808cfd0ba60e2c1ce827519d606941c981a719ce0a8c140892d04a2338c0eb8029081e33cca10c061111524b60d281a7125a24ac014541f84a2338aa0ec047192a33743138869068a01e40ba822119dd21262bb83bb1091506e106836904611986330866b0b9d50662f785ed09c520462b490e30e910ca61e1832907da1fec4085417838a26c2a0ac14b02a200a2a09c66f0af212bc291842327d2138c84a9162a82312bc29184e4a81f0c049d9540d847e0a9a208c40d08221202a05c6f50df6173aa04c5812762456c2ca540787be163c0a981b8a80b17042da8706a8070f7c09f81b4836f163c0a081b6a7ef163c0a081b8a7e70f4c34e90be829f0f7c0a781b4a7d318a42228454a7c3155c2a8850ca7af06bc3d9c7b30b2945f61ed877a9577083415247fd95761ff48be53d3a356082a9c6c3d527d11ff655d8ad70ffa4e3212ec3a9055a09729d9c5f503fd4df6107822898c30da410982288553127463042a585520e44152425d846e0972609c09101c51ff69be8abb15ae1ff460953a5841a0d0a613c35906a6309a9bfc3dd26c70834958d2b1054542de05a80e2a0f705140cb4c4d8eca41ec85b4c1396622bb46098529189942de1ac937e989b0ea41e38b41271e2d1c15990b7115a1e441f5835324c22c8a609cb31078e304c2c48c4d1126428c3b2870d0b1614a40a393630b3531365988b4915da0ea48f193b298272bb459193a916622d241d488a5215a478c5a18c4d18254df61b7836918262b5a9bdc58b0a52166a3fac6ed0ca64f4c86a889311321ffc3fa93d098272c4c5918529274a2cfc2b89206981f1bb43778c8095771ff456b8abb181e304a9bcc57327e54dc634e90bd0ed131462b4910e98272bb41b88c1326e22d1c9ed8c5107662c4a628c37104ca0fe41c78b13168a4fdc5a48b230b0615a481e88a5215a478c3a3937b1685304e9b883d5168a4df49a88583075a06746098c11046e09949f68c5098274d441b893db04ca0f542c183ad033a4de49eb93ed114a229c11b87f30ff61e2c9f08c12a6f3314c5ff8569221e224c851937921714ff625980fca6fb160c16a8371070e0e141db8b490ad20f549be910f1646224c85187650e1a4ff2a00c4a114754ffe1db9120a7f30edc3b783fea6c7151c2864c0f95762b5c3fe8c0f15d9313629790cc981f3e6c9ff8c0f189a1dbc45290ad27f219341d8837107f20e3c9b153f9a6a2304c15793f8a6a30dc48df4c4da6a20d9c2c490b7207a31329a8d3ff237e4d4485c44c5898a22629ffc387070a0e941db83b306e22d243268b130dda0f542c487451126428c3b2903d0e1a2c8c9fec147068142e61ea90b8a7f70afc19453f98b120f5411b86910ece22a43f08291017631fa607cc0f06e20edc35893338ee6100263dc4a11681303e5768371237e4ccc60783d1055e08dc2c486910ece22a43f08c7b05214cce2c191bf16020f4415782370d221d9c45487e126660a4285dc3d121754fde1d88b48a7eb0f6484f53f38ede44829f8c2ff0e054fb638a82bf10121d929f3c24705c5434619a806922692aee55d8ad70ffa0f549f38aed21a22d241db876f20da2d049a88b01220208dc15780bb217943469f383b121a2229485691e3278b48245a152f1a146434685b8b4087fb0ecc1fe4abb968e2b5c2c487fd27ce1dc42d091d10a2a0d249f685630ae615bc9f8835f1646434455d92f1156d43461a483d502562bb45a4871507624f1486853f1962604743438a6316922d0c37693ef82023e829f6cad727ce)) (q (ReplayFast.packedGroup 6 0x136426b8d4305c238da244c035034e069424480291177075c0ec822c891333ac2af854d117500d6675855f034a15340d38489006a00a445dc40d1c3a120c23780eb11750f9602b8095830201da01acceb03ae370c01a838b073a09bc2e581d90912499c00485e5012a18cc3409183285a38846578057283e0f9204ac5e50129507e0ec92f31bd9499e0d281a724cd1f4615180de89131f4471284891c3a33ac657846f283e350c0bb92cb286b207403c541f8056068c0238dc3256e208c3cf807900ea05640c0816b00aa3864996cd7721a237b23e8c4891c3a00ac0048ceb073a0e2c3e88047195e09bc6e1932d283e38caa13c7870b65507e9a792b71c42208c27c879f1aee014c03a532d8bca157c2a686c70c7649de24186808fa3122400485e50fa21b1c31d9183009a237e0f886808fa3350c0158ceb1c661f44657934f1c42237c1118dec8fa30134244c0090bca33ac1ce838b00960124137848908a61f4404ac0950c69237e02a84f909ee35dc71d815d01de50ec19387af8f5e04ca3e8cd43195e0e741c981a7034617ec30886170c2a184c7198ded0546388471d80550fa235dc114818b24260c3c92387d31056110424c9434891301246a18caf1c4a05dc2398caf0bca109c2278e21265a49dc7194473834611c63fe8d9e812b1b3471f400991be00247168ceb08e638740258dc304ae32bc01581e90f8a1f1c3d1834508e20254003807488e700246758e2d11be157c2a6855b0826176c2398489283e095c6e180471a86509c71284e5288f12ec5a654278056107440d8823218a1e7c0238d43195e068c03c815902ba05d46bb8e192426088418784f91bda491c710541f8a9a157c2098489001233ac7168473284d0026004941f198d50ae3fe8db0a83f002446f941f1ce633f401594451bb2011ca158eb9288e5094a248ecca84b50dc14e94251c09512635c85fd099d511e00488df283e39cc0158cfd288a3764023942b1d7234ac9738797285f447c908542b9ce651146ec8d59285e1e5c3ca911f218a5124a258e8d288e069c0d1860f10be50aaa25d44b09ee002c11182271c0a01ec729544b9ab239cc753846f2595512602a944784463812a17d42f287601d47538d8700ae511aa22c25f0f8e50a641092b6a83f00ac0258049283e37646638d59285250bca228ea6a88f13e47465445805650ec6c384f91d1a015c038816f1b6150ee029815d00e150be0bb8078a85333f43cb87950f32452486291850fd245fc9ba92f90b4a3ae472994231d1a496411286b11c0a0adc02a924104f650dc695542380ae110aa0ec07f012900261c5839d04ea002464a82550abe15342438c8b88e2508a004c8df285e5074679800919f250ec35f802b034a069c8a9804719ba33c42e991a31046447c3cf886500f2189c0bb85ff19ee13dc6844009801250bca0e8cf30c36237c2af81a50a9a069c24386c12876454c0238cf12852337489f8451282233dc25d8d0d0d96322aa1dd42f0d82237c015838b073a09d4a0f8ce30bba50eca22541da85e237c015805700ea1e5c88f9149283a338c2ee9444a83b00ac0d281a722a65072a22d41f22fe338aa21c057034e068c06f829d19ce51063079430a87f015c35f85d30c0221aaa1ece6f284a37d2a17c471285d50ee3e287e9056e09eca1b892ca85f157c2a6848704aa509e1c5839d04ea508aa12c0550c0650c2a11c0eb13f94d7620e8bd5903a01d2430c1a703461f2e14e80de80131f2c13d88df0012332c4308c94979345243f348618d6a095415b87e710e2452443081e9196e012c6534009873a0e4c3e582a304f6237c0158009283e4d742ee917f0f8a1fa436082b680130e741c987cb0546237c1c582750abe06942a681a722a6122402381a7034a454c13d802b00122f545e4527d866a484a5eac6b5034e06948a980750f2e1e6488f87e928452f266808e7704aa11cc0fa820d04422f245ea834f1cad00260d381a522a6001c00480790f2e1e6488f87a10fd25094680927d1ced509635a9423856e0954a0eccf10bb650a420e400980a6015c0d381a522a6068c0ac941d0012055ca1183351a9a05d4723542380a60024110942309f205d40c08d5080131ad431b8cdf001235eaa11c6b50c6e33bc721800984aa11cc004541d9aba05d41108e56a6bb507c6718ddd0d6a0adc3f387eb10e20d144308dc9009234ec03c92a9834a068c0ac817502ba371c6b7833502ad265e2c193d692734a2c03a47cb8f96507c0d381a301be0e2c1ce8275125b03844e548ff85060ada472c0df1a5d1f2e1c5839d04ea157c0d2854d034e454c24487cb1cee23fc68047cb8a9a157c0d381a522a6122446f838b073a09d435a8047034e06948a988e504aa23fc65b8d49125a37d4140860900aa0adc3e58208925b069c0d291530442088c7218e6f02ea17f448ed35d110523fe12a847315dd239635a8637034e06948a98cf1192a176c4728ce7044633e42fe941c91cb069c0d182810c12015410487cf10f21a7c06f849519b5237e1c5839d04ea06941c981a7132e237c0eb81df22a623fc014942f11ca0954a128d0119ce508c15186b5050233e44af863312a92396207839d072633f47668e731d1a24741518e050502239248ec607006e088c6638eb900ae01d435c928b2475237e4cb838b073a09d40d28393034e) (q (ReplayFast.packedGroup 6 0x1a1286ec02d10ca21a488f8345287635be27c8d6e9ddb3bb4a1788649ddb4a4c91d85ff09ee3b7a774c6b11cb606940d386c91db61e5c88f8de922a648447414d6f834a069c6b79153242235ea76dc02d25ce01d402a805309f235cc4308d109cb7093c9ba84df0f8a014402987e9056e09ec27c94371a21368e3588cf7020f368c72d8ce30bb200c476d834510d2189c2ff84f7020d3b6e03a80531db5396e6d1840f034a069c0eb85f122a600a4678802b008e337472d943b1db713e466f4e5b8f2e0d1488f886903964a4c91d8d051a0217fc301863b1a12339c36c91b09b4706940d38cf31b46180402b915319e200cc49c923a9b47338c6798d8d80ae4d4a6c5c7fd1949234e03f87e589321f923f6c7ed196e02fc65f8c95006a1b0c26785ff0c02334c27b8cba8fdb325401a8009073a06941c581a722a609bc653824f25ea332c31d87ed0d92335a3f6c5ef081a06940d386810d862f9c4a28427005102fe01a8009073a06941c581a70fda02fc64a8cb70bde454c1378ca725ea332c31d8729199e335c3a686c90cfd122630d913c817f00d428a8009073a06941c581a70e5e1ca439188d322a609bc08380bf1a0a396c6f084df25ea01540288edb1c1a34c419b84d4820f34246f284df25ea01540288edf1c22218469940bf834e06948a9840d017e4a6c6868de909be4bd402a8488817f069c0d2915309c2041c7318d0d1bd2368c05f9374820f138436c81a7034a454c2f7838b07321d3438183031b161ac43648d8d020e01e46d1c1a5034605640b581771a6a0ce40ab41078bfa157c2aa854d0ab61e5c1a287a910d2189c2ec8ce31a7600b49a78177020e4ae407785071add36366808ddd1aba4dd40bb80be9b1717bc20681a5034e19fc34185cb21b9234e2a6855b1c8639ec74188d31cfd1fb628a800908261cbc39487230fda15342ad8cb3199e335c66988d38bda4a6c36c874d27e213923f6c009006a1c8c394872f0a2a00cc4698d8d1036447c8c288652526362c91d86b11b261fb4a118da31d2938fe71f861d0c32384271fcedf0c4238223f6c7ed0c36187c76f4d9380aa01d26c5c03500121cbc4698d8d223e219494987230e52104c28a854d0ab617ec30086031b26138ca0c84e51b461fb46c58edf1dc6395c36c874d27e1368e2aa855b1d3237e436c88a29b2700246d181cd0fda362e3648eed0a0e364a469c0330e461ca42eb8797068a447c434841f252612d46d18d8b0bf6180430181cd081e234c3648eed09123ba2469c0330bae107c25a81cd081e234a6c5c34510d24a4c01985d70f2e447c20f84b51b461e548c2923b28461ac46c581cc9b473b7c771929b1db5362e30d863b081e0d1443492930f2a43143cb911f0bae234c02a91bd04111fb628a85550ab6069c6c58e110a1a3b7c68487ed25ce34ca6c5c507227a50b46c54d93a85a364a6c6c0330bae104c953841f0a2212d46c6807902fa368a6c6c07900ea05646c680551c1a49ac69f4d8d80ea015c03c816b02b206940d381d9044236346a6804d1c7d36360d190d1023a0bfc6c6516d808e048271fc40f0051234e019924b083a107c23584b511a644f476d48d38bda122476f928d1dd912262f686d925363b8c70a82d98c7646c20e6ce991d3e4a6c74a4035806a38a424481cd0e5e38620e6c035091207340d18d9f0ffa14540d281a708e20b640144471881a103c22d42d9806a22ea0e6c8d3091200d47148009039a37b4a14944b005605640d18caf00f247843cb8e1d229217bca26842b08e10736a25802b02b20d240cd86031c7e35dc0c38caf1a86015403c81cd1c3a012c39182d91b85234e24480351c5206940d188d302ae0ce4a1448d3891235dc8b692910a2a06942a6855b034e387496f8d4309ca12ec0b088d311a200a296fc1a50a9a156c08d92df02314a466bb80351c5212248b681a5034e103401487231c7622f40b08d4325221ca471b516d9aee122401a8e29001245b46f68e3f8c06512c28a839d071615342ad87231c76513c31386b10e5238dc71f85ed0db21d3494d8703022e0bf4272826f08621a0aa27c869068a32bca16c16b00f150a63918e3aa2db45b471086231c52512c0158d770a2a15542ad8caf02d650a470e850d23c3088403c8dc30f2e447c8a48511083e07ac71b84b505aa17b48f0542980a6512c015804b0092370c6a192970f2e45240f582e11c6e1c8c71d86d924570cdc38d516d8a2a15542ad843d0a15122601a8e290912512c8b6802b1c4a0024657942900ea50b49158e18a897175c2ec8e1d0096370a915c7972292447c015944b1c76499ca268e1d2456011c6a181cb1c6e1b6417e8706a45700ac6e1804d245607aaa26c02b009601246e18d4303d60b5417091e11c6d499e8a4911f005612d420f8e1d0096370c93381eaa8970d144348797223e00ac2ff86270d621c7471b8e3f289212d426b841f1c3951263a6839d071648a434381fb04dd50b63cb9149223e00aca168e1d0bae107c25a94490e4a38eaa24c72b1c6e4a6c71f542d809601246e1916f1a8550a602b80531c424cb627c8d76a2db12240158017003238946758009034e068c2e885ef0be217b470e8dc31c6e32bc026916d096a44c420f88230f3e1e1c0068e1900ea0154029932ca2db370ca1487c703d6003416a916d1c31507e3a68e3ea4cf) (ReplayFast.packedGroup 6 0x76401480491aaa13e42268d83086605742928a8681df33e40d381a522a63754127840f03b200a40248d55005603bc6c184f91d4605dc686807881df188c077943b061e1e6489c87e924fd01ce01a80bf095224b475e86bb198633e40d381a5081e112c0ec80290056066c737846f288a37540238d551aca094c12487af1b06014c0ae80ef00e61e5c3cc911f106a088420d84a71c9e12fc25b8493091a0c5418992a08f5f069c0d2840f03b200a40158cf9288a37540238d5508de0884727817500f21e5c88f92cb09f23a8a077c05301de05743d780729acb00d405f844b095233e46618e6f08de069c0d2840f03b200a401594451baa398c0238d550abe15342418be308be13e46b28d829cc7069c0d2840f03b244ca6b2c05302ba01cc686c79717df1e8404c492d806a02fc2548cf9034e0694207844b03b200a401580090abe153449684831cde51146ea863b0be207c45f7492d801218ec05f84a919f2069c0d2840f089607640148035073a0e2c2f7915304de3754127892d17df1a043648ec8925b109c191892c8953112c004839d07161794254863b0d8e088c137868124b2460a254c44b044a45440d381a5081e112c0ec8029006a00248a28451285e12a43668d0d1cc63ad40c080790f2e3b6c88f8e831bd211bc02392cb1ac912a601a942f228a11448a8844b095234347318bef00f206040bd8daa97df1e5c8a48e8304be088c6f444a9a85e4514228855f0a9a454424181a7034a103c22581d9005200ac004855b17de33bc6788cf709521e5c88f85111a0a1d34a2487c9022e13925f7d42f228a11442af854d22a2120c0d381a5081e112c0ec8029005600245f78e4326a601e43cb914904460e741c5826f1b921a0c006874d1cf52fbe01a839d071611bc95b8eab0d76088c1378dd1049e2fba95bc46f005600d4a1e86bb1cae12a43cb911f256e4b2c6ee80471ab950f60048035073a0e2c111826f17de1a0c127874d1b8e1cb46f0542fa28a11442af854d22a2120c004844b073a0e2c6598cbf1812335c3968ccf04461d341378682a6a7390c0c08e6aa4ef1ff46d24e5b9aa206046a34bcf993a0e2c1cc822519660c0c16e8bcf18131b3466b444b9cb6103c2af81a50a9a069c2258c0922a6120c9a94c098012396c22586c70c7617942af839d0716153413792f524ed112e2258cab192a396c01a839d034a0e2c1c981a70546332c14086bb1812454c227826f194e093c5df4c09992a157c2a68483196e11bc60486331831112e01a8e5b00121794207855f073a06941c5854d034e112c6738055287a120c86e80750f2a43142d4942f1a0150f62258ce700aa00d40d281a722a650f46d18d0100ea46ac2d4543d9cb64bd4004520f80aa483c2d45353801217941ce81a50716069ca17444b806a396c00485e5081e157c1ce81a5071615340d393530906112ca17c63b0d8e1a0413781d72265112e016840f034a069c9f881d70052011c225805500ea1e5c3ca911f218a16a473b8d5d08de4b2c9248eaa88974fc40d381a5081e075c0148047005a18546fa8d3f08de50b43cb911f2596112c6fe542d80f250eca14c1771ae613e46fe53f1805a4fc46fa94451b7d4fc6016805500ea1e5c3ca9149218a16a46ee825f1ced4d4e8a88e5aa5eb1b1c92c4e5b817e00d40d281a719f2330c7008e5b1cde454c1164e5b80aa00b423780750f2e1e5488f90c5083a169442f82091cb6349a948c1a5008e0bec0c68118a51b339c7048df911a63462897c2a3286d4376016803319e13bb6897867e9dd3181c8d04edb8f2e452412f8e829b4700c40168ce29adf011ca0748dfa18a217c69347ed8ffa36b23e5c1a31b15135606f80e0820f3aac9498e6a817f00d43f680bf0012135467b86c3020d13563f684d50f96157c2a681a7034a13548a98483001217c40eb8da3081e00a46b7863b11bd396e13d94369adf157c2a681a7034a13548a98483006a368c05f86250d8635bc735845f08de31da6b7c0350fda135436181a7034a075c2078029008e157c2a691530906077c6d180091dda352473b90dd0bfa189c2ea8e7b1cb61e5c88f8d6f14da17c40fa81f10d02171c29287069adf05746b74e5b805a50ec692c4f91af5135601a87ed017e3ba426a8edb1a4a1b0c72d4edb806a1fb477484d5017e37443618edb1bba17f42678dc9089a4a3276dc0350d8602fc6e887ed1dd213546d18edb0f2e447c9088dc9089a290419180e49dd300b40d381a30c02015c8d084df269e4a426d1c0350fda02fc00481a703461ac46d1802d1dd21f2c26a860100ae36348d0848f252312446ee8d152862037c14e8dbe89ab18942af85550a9a156c95c84df25ea015402880531d2237e46908d7f09aa49ae19a8232a3c3399c6c68dc88f9700b4312855f034a15340d381a322a6120c22c91e11cce18048d0934f092239dc68f87cb28793ba63f68009006a02fc6d186250abe06942a681a71dd234946e891531cd6120c22f91e188de2cfa692c4df25ea01540288eab1bfa21846924ee9801200d405f87ed1b461ac40d18e5b1dd247846ee85fd099e3724226926aa51b068c935c7fd1b2d47863128009006a1fb405f8da31dd21b543588e5b081e157c0d2854d034e075c8a980290906011c7768e771a9217f486e86270baa39ec3a685f103ea07c438191bd8b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc3d786bb19951ebe25484bf0d62469225fc0070926326403180670aaa156c25f850a8f3b0a0494185a8897f12a400384931932018c65080651956019c65d8c95195e157c2a6885725c2334c66586130d8e18ec4238cb7090611bc52380cd0d5112a600384931932019c65d80651956183c0318ca1192a32bc027801f198612a41408ccb0d86215c2678cd3196e186425f863b10ba333c2ea9302897f32bc64a855f073a0e2c2a68275198e121c12a8c8a895332640328cab195e330c0338cbb0c1e018c027801f04121f343e790c5223e1fa443184a9198e12fc30792ff25c248442ea8ccb196e333c31d861910b912fe2aa855b0a2512a612a86bf056d124e003849300d2328405a81a301c24bf46524493816a32bc1ce839319560a8413f80e11399123601e85e304be446420e444b9cce123c73b42538abe15542a6855b19e6093c95c40ef9a4e09fc70040bf8c764952049c4911a2901ce1ce8393225d00de248827f12b100d630791a0800f094c2498037006a02fc03980ef00121234003809308de33cc3d784a88127399c02b848f092239dc68f863b0d8e1844354829d288237d2003c03704a6124c246849f006a11ac05f807301de00242af839d034a0e2c2aa854d0ab6069c8a9826f24f212a425f92b91d22093c22587e70fd61e841a28075000e024a25fc55f0aaa15342ad81a70346015c24784911bba34bc12780df00ea09ec3ce44a9916a33ca249c1a5034e368c8a990dc891b094c039848d19e600d400480bf01de46842fd860724a63402246c253006e11ac01a80bf00e603bc004846f0926399c25f8035017e01cc077803708de124c25482531cce00243e886c709191f461c5839d04de075c0d281a7134644ca254c009006a1ac435d91a51ced124e129802d006a00dc23580bf00e603bc004839d034a0e2c0d3915304de49e42498b590d76377474880572342169413344938d9a069c0d291530926093c6f444938c662f92129c03708d600d405f807301de00241ce81a50716069c64a8cbb08de32dc8a9826f194e49e41278ccb0d76123c6048bf6806f002401a80bf00e603bc0d281a704a632542548ca722a632dc01b82798c22494a01bccbb006e069c0d18ccb0d76123c30388d309263264419883101be447c43b827b04f21072254c38b073a077c1378253192a00d41278009017e01cc07785e50abe06943e88c9d11fe1b1c3089279230612a4024863522d2046c090892d86de08a247fccbb034a069c665848f17d624f449f929923051f461c5839d03be09bc64a8035049e01cc65d80bf01de00241c981a7034603fc47f8ccb0d76123c4ff8bcf0fa2039247fc38b073a077c1378c95006a093c00480bf00e603bc2f2855f034a069c31d86c70c2249e433f9183081a18d48b48453084e32fc0148941097a335c3a68cce91cb179436384cc8897069c0d186bb11fe0adc91e8d2084a700d405f807301de094c2258cf2916b123c680444b80ae00d40d281a70896338c8a990dd19e201d43cb8799223e20d420e84930b4a34048d087af8922510c66d444b80ae00242f28035073a0e2c0ef803104de01d43cb87950f32447c8c2883526aa33c42498d010d8e49e42548ce7256a183ca188cda84a700d405f807301de00242af839d07161534016844b03be511413782530906399c25fd279091b4d3c73b425384a6112c1c5839d03be09bc577840d07160e740ef826f034a069c246802901d622d2246c38b073a077c137842715d9112e01a80bf00e603bc004855f073a0e2c2aa854d0ab6123413792b900ae00b42f2934f00ea37743ca86c724f246148c184a908951236129802d006a002405f807301de157c0d2854d034e454c241848d0446089c6fc8e4700aa01d43cb87950f321e8486287e9283a16a425f448d84a600b42468bef104d123602b855f0a9a069c0d291530906094c0168035017e01cc0778009091a01d49a787970f321e843f4941d097f088c0eb81a5034e12dc31d86c70c2249e435481f103de09ec014896906b20ad2246c02d091912de2af839d0aaa0e4c2a6855b034e068c15188e489271aec24784a6891b015c11182271be24ad430794311a39112e02b84b684a7112c3ca9185218a1e5c01a824f048a00b400480bf00e603bc2f28253091a4d3c2498ddd0d8e49e48c184a9096f36fc95a860f28623452254c40d0c2206940d381d90052109c31a4493a69e447c122802d0abe06942aa854d0ab6069c8a9848324f239dc20e85a523421244697943104463822246c24f048a157c0d2854d034e37348a9848324f23a442d482231bf1094e01a80bf00e6094c077444b806a093c05f807301de4cc4129c05700aa37e41118dcc81df157c0d2854d034e33e46618e8901de094c127844a84a733e46618e8901de157c0d2854d034e094c225cdd522a6120c22c8b3e862b207420d425381de015c01681a703464d3c03a82671d7a1e5c2d287a1283a349ca1880df053a3802077c057005a06940d381a308de39bc8a98dd5049e01d413387990b4a1fa48d08491093e4a046934073817e00d4004839d034a0e2c0d3840f08960764014802b095233e4661892d1d7a1aec03985ef22a601241378dd51aaa093c077846b04a63a8c0bb80790f2e1e648a487e925f20adc727827b22520c3c19a92871b05094e0d381a5081e) (ReplayFast.packedGroup 6 0x1be003804f1c5233e4693802d00ea1e54862806f1b0601a470082538c1e217a037c0091c52349c67c800711a63af405e812500de1874129827b1d92097e31d86c90d4d094e027802d00ea1e543d2807f09220302049c0bd000e013c1ce83931b4601d43cb914904a6024c10782a084a73a247108253109a3732049c007045a085c0278da3017a01d43ca918504be18048d080931ab2363469884df0d723402049c0090c761aa43588d8d0125097e003822d042e013c6d1800900ea1e548c287972292007c7148dd519f2349c12f826711a648dc73785e11d7a3b146b2d2d71d81356668a92751bb934c67108d1b1c5238cc2fe885d8932468205ec00700da02f4116412d8c1216a4104828b1a3503be7008e09252637d205ec00700da08c41c98067073a0a84072885d00ce01ac036804f025a33e46c18d271c0203bc05e412d80da019c0969439088e283a096c01f001218ec2f880210c36173c033806b00da013c361812d1a32344466d8603005a01d43ca8345218a21a490d86271a6606ae2ea86d91a6104b6035806d0aaa15340d18d2b0f2e1e5488f90c524da339c6b992111bea366c3fe81ab02c6113409689b29a5701e49738cc690bb0e4c0038067073a01b4150806b003e00246f68d1b1c5233ac6bb8603005a4d149738e330f2e1e541a2863b0c36447c86288692422486c70e8e3b10ba38dc2ea86270d621a9a686d28d1bd933f62cd877299e313843948de099c745dc4d84ce183822d5a663cce102c6337a64ad13b1955322e0a3819297ff350c25d8e1c97ef0e2c2a686830d0217b43ad4bef834a069c2e485cb005102f601692e700fe02f43ca48978c1a225a249c27f02d20c5c09791ab040d10461ce838b034e02ac057804304e100de26b87068013104401b800919fa0e741c5827101d2124a5ecc1a5034e0764036802897a7178c01e85b1a35245fa208ce2d006e002467e855f073a06941c5854d034e09c42088cc71b6216c40338bd3016200a424081d91c0a015401b8dd90062068c3fe8075089e0d1475c886909492f4e2d88067006e37640048cfd198e00c46d881a3008a01047398d590bc605bc3fe80790f2e0d1488f886926be3a9c2288eb9284a4a4c76645b1806e37640048cfd073a0e2c1388cc71b6210440d281a703463a343fe85b11c0a07640328029008a010473984591ab2178c07682251ca516c60048cfd073a00dc1c58271198e068c6d887fd1bb200c42af854d034e0184307943100ea00443ca834501624614434848117a6129475c44938abe15340d380af0152011424044118a9a069c00c8411016100de0048cfd034a069c0eb8043092638142d89153005239cc2078e8d00c2183c01b8cc7006650c201bc00919fa069c02181a50b6238b40eb8029081e3a342498e05073a0e4c69582a1006d16c62d88d8717b238b22d8ccc70b6201e40b18db08b63124c70285b11d1a183c027922c97b316c474684931c0a018c02c8d2a8b63013c2498e0500ce01ac6638d2b1b0e16c473980331c5a09fc8cd80751d721e548628207062e089c72945b180d6019c663804f1a56361c2498e05001233f402185b11d72180c8d68e531c5a09fc43686c30f9e1f4c3f48345056e01d4122802f23f20bec6ac45b19b0e34ac702839d07260e6422782271c5a0a84729833d04fe0c5c5ff44938926013c032806d00d234ac6638e8d1b0e12442d8496982d201e22d8c2210446394c75c81690c02471a249c00919fa069c02181a522a6075c014840f034636c43fe822308b1002604885b11a562f644b48cc70b6234ac0488bef1d72002402a820100ce018c113849297df331c016805500ea1e548c28797223e25a42d88d2b034a069c30192111ce6454c03384431d1925a6663802d0b62066c6ec89691d7217645f78e0500aa4d9403a84df1da52fbe2d88d2b0122019400449698b6234ac048896917b33814032800692d337644b48e73198e015401681a300ea1e548c2942b17a7113c91f8e8c92d3331c01694451c5916c666380b5012216c400380e500da4af474645b180fe014470285b11b0e00b49738795017a09fc71645b19c0a01449738795230a4ad47468969218a082c18785b092d318342838ed48b631e548c28051016a02440d285550a9a068c95a8e8d00d6055c27c8507001601ec72980e31b6204b62cd837112d102f60e887a5218a082410380bd0b6204b40074bcf8c064d32508c27f14212f262c481ae977b019ca1b4a878022037a4d1d2c3083926762e98626930b019406f496983461f063e089d292b3123c710493fa1560fb249ec1a301d6036a491c163241d23fe3e888b5892a12447484847924626140e1899c906723cc45e81c5121920c640783e890271f6c40947eb892a34023e8c55f0aaa15342ad8d2f091e34823e0c9c9038627723d7c589275242948b344bfa6ea2f2415b44a9a516220a249ce051b0e3a34729860f235907a6003804f195e32542498c9900ca12a425f8cc704aa1ebc3e88007092632640328cab00c6328425481e9044e32cc18b8c95195e12fc663825507160e7413a839907260cf44fd80cd177a2f6415883f917a507a60038caf0926326403284a9097e013c6638c9504aa1ebc0338cbb1956183c65381e90f824314104827b0d561f463658cd68f5f32ac6578ccb0d6b1ad43ce44bf995e)) (q (ReplayFast.packedGroup 6 0x68c6cf87fd02de117c03c8797223e452493381cb03d638dc16a941f0d0d03be037886d0082256404980ef00ea01e402a8053285234fa077c06f10da010c0208045002e25640498091068a21a466380ef00aa066a077c34510d21e5c88f840f001237b46fa80ef1a7e1b0c31d861b039648ec70685ff0bda384436c85ce833717643cb914903d621341d6834510d21e54862819b094a2f3c93186b7046e0a142604cc79b92370c6df85d70d86180c313486d92b2024c207806f001206940d38bd919f211ac23f8d311afe01d43cb8795223e431467191731b9237d40eb886d0052019c6634d7f834a069c02780550052075c6df4d318126103c5ec8d2b83be08b267cc093081e2f640378009034e33c6058826b04592566049840f00de00240d3802b006600c40178bd912b217bc23f82f9087602c4226826b1ba233c469d49599b9235242f8826b03fe0bec118409380de00240d180930c76256467c802b006600c40178d2b08fe34c2695c1a7016209ac6e48d3b0bde0be421d84d908b933e66958cf90f2e01d403c805700aa01440298d211bf235fc90e8da7066a05ec7234cf98012157c2aa854d0ab6069c88f91491b5a361c8b9846b01620914135884d19f24ae26d6c0090abe15542a6855b034e17bc23f82f9087602c422e84d7048a09ac42692b91bc2015c30085d500ea4a2c97f4d87834634c622c92769a57002431d8011008a010c6c38d2b08d6028c698911f22e6399c6e48d918d8636326c3c043008a00442af85550a9a156c12280a11a62452442692b919f23722698cd310f2e01d2698c1a70346015c02a80511bf2348414e80d49a57010c0208045034634ac3cb807500f2015c02a805302b2399c6a68dcd1bf235fc2eb80ed24fa391a695c009229234ac6a491e11b921ac42ec81eb0d020b842f68e7a9a57452488f80090bae107c25a8cf91a9a37340e581eb1d2a0b5408085ed00f21c1c34083450db21ac44348e990bfe48ea67cc05700ea0d1443487e492b300240d38e2100ae180449e80750f2e0d1488f914910d2256467180b1008a0104a258e1d1a86189c20f81cb0d6212d471b922917ed338e235847f22e638724acc009048a09ac4268dc2927b069c49e44b7909a461c220409380de06940d184b703b225640498ce31d2217f435c8cf92526175c4328869223e0d1420f807500f212d4027805302b235fc0ab83351c8e05d491c8d4c99f300240d281a71cce1034022802911a6013c9a64ce38012069c02b8601234201d43cb8345229221a42478cf90fca39dc671847f109a345612280b08fcb18043f24cf98c02011473b87e58bae4bfa049c1d9001206940d380010056000c0198031005e338c35c88d30fca331c0328029081a47846a4826b281e024c73d48d38abe15542a6855b034e4ae44698e6699c7069c73b88d31bb9331e0d38d1f11a634524acc4b700de00240d38e211c6618043e88d31127b00ac49e47d19c42076403281ab034a069c01580330052103470e44b780de00240d387d100aa180c25b8e211c66220468d887912b2468449ec033006238746e188d388fe222e13580b090f30154008802b286112de3e8805500de02440cd887911160044015804300ea377414284b6911721e47488009034e068c3618d8d1bba09ac6d980b10ffa11fc22c48798c06015400481a705021ae42d4888b0f3a1f3c3e985a70bae091443c83450d3e01d401580b108fe112a3e8c06f001237b46fc8e0900ae1ae46c68dbf0be209ac021823103fe0bf470680938baa47ca037c06f012602f20d5c959234102f6003839d07260194151893c8127024c004863b000e01bc0318065017a06ac3e88e891c02360c42b93dd1d891f4605e806f000e018c02787d10fa60d144158075005a33cc66f860125dd1f4605e806f012606ac004863b000e018c03291f727ba1f446fc8d7f24363a623e8c00700de018c032804f0fa122d691b8e3a8357001c0318065009e09ec06688b51d1237e40d59262916b001c02788b519f23804016860f268122d6003804f0356498c6f686c313bd06ae003804f0fa60d1403a8079005a331a049c0090c76001c037806300ca02f402786c9116a234c049827b019a001c02780bd00de019403186b11d3e16e46718cf919ce06ac30092630db2431468288631a1317543134ce3800e01bc03280bd009e00b403a8795218a08b4671845913a9338e003806f00ca02d400880090346338c3fe89ed229628ec11885870ce60f540ff81af06c21ee451388ab2751338e003806f00c6019405e804f0022002422e8231252234248af867303fe0dbc6718dba9a1314c46718dad24c6366a469c00700de019400f80210012173c2f8822c916b18643e88e8919e637e46bf8e99005a497490d47d1835600b403a8795230a1f446b9905d1b211f462fd92ee8357337c67388571a11024e49e806f817a001c027806f1d1238846908cf300fe4b9c3ca90c50f4a49b46fc809301820a0c0d58e90812734847108cf325ce1e54862926d1bf2024c0d5c0070012187410791f70d923a7a049c8b51a4101be04980bd000e013c037860111a601a4695802d00ea46843ca8345230a21a424887d1009e48dc6998d1b0c0200242f880210c7646c40d592fe9a57180466d936b1a55234e469802d19d6336c02c8ce691a7001c300804f2321) (q (ReplayFast.packedGroup 6 0xa846f6805500de1854004893d00ee1e54862812d0983497c7194073881e00645ec8ded00aa01bc00481a5034e001c014893d24ca075c70e8dc30bc601cc7128473098235dc0b580770f2e447c8a4935522fe1a062358d148983075c1148e250aaa15342ad84c1030e13945ff8d9f0b36164c4d444c19c4a153496f94111a862ffc0bb88d080e737b41c9839909ee13e42288e3b068e35dc19389748033004400380410032350c0218dc3008a3874015806f00e6388426082251c324c2c43c8e2500a64cb2260c01900e638840088007008a38740218dc30bc601046a1802b00de068c6f6805500ea367c3cb87fd223e11449af8e248127185492940738022001c02080191a86010c6e180451c3a00ac004806f00ae21e470c822504f237b471980731102346a00cc011000e010c0208045005601bc00c809309821a04112886d00ae237c42e817512b201dc43c8795230a35624acce77265e347a42ec011000e01040158d5d10ba343a46fce571a3a2176303885c90f312940ba92150f8d21b67338d4d1b9a03b4723485f8f2e1e548a4918508821694303917f1bb91a060088007008a010400c84c10d02156c2a684e50346115c3fe8dab1b4e34e46d98da50976123c63c468180de006404984c10022001c0218041008a00ac0d381a32222037c05080a30d0218cc3fe8da71b661f262478ee88d03185c00485e50d021a0c2e38635044a0e2c1cc8303237e46dc3e447ed8386295a3e4c38b0a9a1d6ca088706898301bc04986170337494c004409381260064004806f04f200446fc802b1c1201cc303885d1a31024e00c800900de09e404940ef8c1e463a049c2010056004403980931a424b84696409380aa01d43ca90c5230a16a495a8e9080330044003806f01de492402a861500860104022802b002e004400c80090bca024c0cd8d3b00ea2f4c3cb8795048a447c86293550b5211ac93c8d5c83370154021802b001201d43cb8795223e43142d4819b26be10746e88eab08d62f4c12292788337010c00485a50bc608246ee818b84f6497a049c055001235246e48e6b01264a5c907908b0f2a39dc73d90c50c76173c36c8e7f0c1a217ca188d1e81df01bc0088007008603bc0c580450056066c11284c102ee01e43cb911f22921f2472192691b8d1f260088007008a0104021838b07320c0c2ad854d09ca00ac00487ed1b92072c9658de108d637a4366874d0f911fb600484a525f200341228e7b1d06190e3669228898339ac6e88e4b01db178c07644a58bc64c9215cc9cf020226c20cdc06f0022001c077819b0082062c6a882b9044a351a15cc011000e010c0208d3b008a35242f1802b00de00240c080790f2e1e6488f91490fd24d548bf846b048a49e400880070082357435d839d07260ae41538d0f050612543198c1e8573069c0d180df04f634e41f382b8833701040c581a30ffa089469c81a30ffa010c6cb80450336390c72585e326be05dca1a42858f3e01e20cdc38b00860e64020830305ba05d40cc8a9e8317004492440ef80de004400380430082011401581a31bea34fc6df85e3285a1e5c88f93051bfa11443fe8d9a812705dc735815d1a4901be03780931c5203bc7378033031638041428e890336183c02a807510f2237c3ca419b8126062c700805500de38a40778e6f006600240cd80751baa1e5c2f8826b03fe447c11882fb05fa35540e58ec0850b024c0c58e0100aa01bc71480ef1cde00cc00481a7050a0044033819b1a4e01d46ea87970f2a09ac88f90c50162490423592c6850b103c049806f034a069c1428dd503ae010c01442859a56062e049806f1c5203bc73781a3050a103c5ec8041008635546ea85e301da129472780531b0649f40ac818b00f23a8c3cb911f26bd1296049806f1c5203bc7378285081e2f640218dd50bc601046aa8033001201d45e98797048a447c8a4841d083e072c0f5846b096a3b0416a80af0bda1c1c34385c70e9a1a0403686d5066f2184074428581de068c22c87ec833703bc73781078bc600cc0d3807517a61e5c122911f0c8602c2077c009034a069c20685ef008a11fc17c843b016209141358dd5006203bc70081d917b200a4744804f00ca01d469387970f2a45248c2917f24ea48dc2f08ebd1d8a38fc6b240ef8062015403a87970f2a4524862917f0b4a178442f82091d82349c13d84d7177a1172049c09300de25644368011008a010402180ef03361b0c1428861094a175c2609293247637746ae85ff01da3b7c72b833723b609ec083881f10461fa43cf8787057201e40f583e302b2451a083d2a709ee041a260c01103462194434911f22920d1420f807500f2014c0ac84c11a6a49f427c8e5a8983130495444a5834637246a485d91cee17f4313886510d245241a2916f00f250ec721815924fa35ea142c6c3008a010c020840f001212946e48d491a3e176402880750f2e0d148a4886903d6189c17085ff0bfa39ec73f82851ced129636180430082103c0048bcf22e611ac07480af048a331c3cb8345229221a44269293247634ec2ff81cb0949331e03a807900a2343c0b78d12979f068c411911f0f3e219403a80792476014402981590bfe3444699833b2425130608081ea894b37746f28de1050b18ec36c85ed2361066e436944b00de010c6e180451c3a25640208d430012) (ReplayFast.packedGroup 6 0x328205ec0190f95008600c81a30042362a037c06101dd008601080190012069c0f4845900de011423f8cf080ff072c170930880df330c65d860103b200240d281a708b210342f7804508fe00a421d80b1009e019426c824504d6326464e8ca7092200e425b4021803200246048019195e01bc010861104cd01be00c806f08a632dc0f480090446089403f80bd19ae148c94d40bd9966329c01e85e3034a0e2c1cc8305199e00343e38821083e072c25a84dd193901fe112801908a632dc0048223194e1794659807f19ae1d3405e88230f0e01cc2528245193a136c32140bd807a178c9aa841f08d612d4927407f9966334c3908cce80df00242f2806f277601bc00485e5099a00646578019004101ce01e85e322fd01be00486cd0032335a010ccbb19964b846554019817a01cc00c806f034a0e2c0d381a3004201fc09681d904463734018819b1d221aec0d58e67020e013c02880291a42037c1128da7237e391c3fe83e70c6626220d5c1d9001206940d3840d08fe00a4058804f00ca091403a8d210f320a0c9b4412d817a01fc0108019001201bc0d38df900aa04b40ef826b11a6089c05880331c8e11ac03a87970f2a447c862841b083a01ec25a85df039904b603f80bd1bf20154039800900de373401880750f2a431413c407f804201cc00c806f001206942aa854d034e068c2078bd924ca0a24014807f089604b46d287fd08a210dc735412d881e2f640d381a50052075c09685550a9a068c01980750f2e1e543cc911f218a1fa42d481ab064650c45de84510b4a09ec2cd841d08d602c41228bd3056a0adc6cb83e3093e211a096c12d1be9112e2aa854d00aa014c6cd8d7309f237f421bc59b0b26243203fc40f00322f6403f805500a2346203fc393081e00645ec839d054201cc0d381a5051200a40eb8bef004201bc00492650c2a494403f412d834e36fc096868117a50a26010806f00124994207801917b201cc1ce8393034e013c035806705420a24a1c807f04d6089c058846b089600cc03a87970f2a447c862841b083a10dc25a85a50c86082470a444b9af637d473b8e430c1246b221bc033083a16942ef82091c190a2630a925e80ff01fc0d5c1a71bba39dc0188bd300ea09143cb80b1223e4d5a03fc1a70d7601fc12280b108d604b42d487cf0fa620d41a284a700ea12540198d1e825b36fc6fa803117aa4d5203fc79d1b7e2f4c6fa402180e60064004806f0bca0e741c98007004206ac0968bd900ce10dc03f82a101ca46cc93c943927e2284c3f58cda825b01cc05e8007009e00240378cf3005a01d43ca90c5025a01946fc82798b5209e4748412d873a0e4c69080e5025a3a4447f82a725c501fe00c8073000e06ac0278021001201bc2f2839d07262f640358067086e0a8407290dd00ea1e5c113807f19ce337c66d849319dd01fe1cc8393067a068c2258df51ae63464202846f00fe22e44f782891451112e260844b1af611cc68844c19c863474239c46f1421112e1c9839906920c5c249833d1a3e11bc51441aba30611ac003802100e60064004806f073a0e4c22581ab17b2019c15080e5141e4bd4a1c41ab800e013c05e807300de002467988e5005a01d43ca8799218a20d40d5444ba30611ac003804f017a01cc0378009089e33cc01680750f2a1e64862883504f206ae0278e910d7616a42538df900ca23fa05ec01900de069405e802d005e06ac86e8da319ba490c1138cf719de11cc0908301089511ce03781ab017a00b40178cdd21ba490c67b8da3044e33bc270844b8e5a34120d5c00900de006405e8031006617940d58dc905f2114c23f8dd1087612d46cb817d0b2601e43cd88430a3d06ae004806f003202f4017803300ae10f403981a5034e068c0eb826b0446089c058847f1a9237d4721860f00b246b468f8d7b00c6369401487fd02f6115c0c488c0817b066c05e8057087a006403781ab0446112c03a8795230a356447f805700ea1e5c88f8009034e468442f8607048a02c4235847f26aa39da225c05700ca01d43ca9185087e015c03a8795230a1e5c88f81a7034a0764014840d087a068c247844b1b661ff422b85230a56149c221811b0b4a357420e816f093a23520d5c057035646420cdc06f0c22066a133d13d001102f6004806f04f202f2096c6110c761b1c1ce839322f61844363863b22f2001a05ec05700ea1e548c290c500e601bc05e812d08e616943038d0104ce088c6ac44738abe15542a6855b2342123c2488d2e8357181c3078e08825b10f46869439066501ce23980731c4201bc09684531c3a00cc0d58613098106ae037812d08a6387401980731c421f4442e8d1b00ca37b4307819b035638ca42ec033001201cc710806f0922468430392531c651f46037812d08a6387401980731c42015c03a8795230a45646f687d125ee346a3e8c0731c42218471986070fa1130602b80750f2a461445a412d801201cc710806f08ae04b4675934f04f238ca096c009003201cc7108057034e24f423f80b1048a09ac6e180750f2e1e548a4918522fe1694221407380e6019c68d840f00322f646f6805500de00240968e2508a22394719934319d624f49a2412d80e6019c68d8393081e00645ec839d054237b402a806f0c2a00240968ceb26861302096c07300d635dc0b58393081e00645ec839d00ce)))) (q (q (ReplayFast.packedGroup 6 0x162468a90b89aab0f546aa4d83858e0cf26bfc1b900c642c26bdcfcd1e960a2c7ee4d77850240626b9c7010609359631585ce9abb184c38d4d5584720a8488580b50d1235545e44d5987b642826aad0a5217135461f090d692b319b44ac4d4d82560cb26a4c125068d351e2c491669a870f0c1a883ec9a7f0eac3a34d3ba3ca36f269ac239077619c43af82fd04e134ce1d48af48cbb1aac7ee465b8d221aac80d45a78cba169c32d4287850e1d8a698c115061134be0f7827299170d8c6454d2d8ce609ca695c3bb2711349e3bd8ff09a4b07d41814d2182220c0a201c66f0805347e2c292ac9a3b1ddc7f14d1b97aa22b2084c7770dad04160a284470a1d00160848005020934662688d15a14a06b23d3c4d10f4e06b2661c1dd1985344e10682289a2342e48608bc88a8b15149da4d0f863e0a3a686c6890da134162608bd49a0304f49554cf98a4a2d721c0c1ef04550a1e1c08287065533de0d282c921ad332e295819681a7034c6654cf38dd6146c7974cf186a62caa677d0b101063242675c701060d339e319827899c70d741a98aa899bf15d41214bef8c662fba66ec4230909336e85581ae99af50540dc4cd386a62e42062c39707120e740624ccf872e0e241824ccb81a200a2663c56d169d330e1648028935315d421189a909c532fe8b283d127c932ee0458083090532de022845e818b43c406283a299670f1c1e18b9099430f146504cafa15a0c42655d39b0259329e0f7822c99430f0c6014c9d85960e8a64cc3a321e208f42e74bf787722fda0fec1fd04e5325649f9166992306e4858806301b131e6022843a981345240f3424388461202044c08904852ffe0fd827297ef09c4176c2ed07452fbe106823097b308f42324bd58f220fb25e7c6330da12ef61e381ae953f0f7c1d14a1183de0ccc18149a98aae12024cec1f70465262611f838292eb08e484e4959877207f449ec23904e123fe35086a30b9d23961e7939891bf00e4845449380aa124a46ac603133920461d58810812b015404a48d3875a4f42468c58121e9230630092fe9173015493d48b580aa46b2440c3d3276d013e2f0804e90f30334074486d8b124afa430c3b9270d217e01c92f890bb00ec98244ad881612b23bfc1d50efd0b160ea82c489a316242684847807a4d520e5c03b0395210e0c390d080bf017c91b47eb87b646ba3e8c3ab21a90bd683b871d0e4a1c8c82f41bb834606ea12fc5f104bd03d617a80f481df17cc07747cf881e2f623e5c3b726f11e6e02591f88d030f5485490a30d011e061ed93f68d03162426881ad0e1a049428645dfa2960be4137455b8b12224c44f90a921461e440d790b905064552268c3d50ec9133610691ee8983162485490a3035a0c6c3b244b78b021652252c2110d46442a23dc84f0b2911ce1ae83f0863f428c3b387630a7e0c7c3ff444b87220e1413844438562225221bc76d22490e662ca915b0ec90e0e1ee8780866f42c43fe4333872e0e1c9b9433185460a9c041935a865f0ee48f3830486230eac8f142b587220e143398274851319ec201427983de08ca133c3c3055a08dc1f4838306220a3212fc04304d607fa0f4c47508f615820e6c5ed05b1066e0198601033613420d5d1852845066e30080330bae146c91a841e825b0cc41be832e81eb03d4959410780aa498a077c04925c902be01e85e3083d024e2f6924e80ff07044ee404f85c207aa010c2d50d0d006603180de801300241ce8393003232bc0278c9900fe024c65d8615015e32ac150827f01de008460540ef892a497c6654021803200840498cbb00fe002402780af195e3264655827f01de103c2238393073a0a840d281a7005203a445b40ef995e3264655827f07260e7415081e924ca32dc65f854d0ab6010464e84e50976306a057c021003232fc03f81e90012024c65d9265196e103c5ec82230082329c64e930b044a32ca049c019009e32640108caf03d206942aa855b034e10f402c8cab03b2024c65b840d008a00a4034850a812710f40d1841308ae362a03fc019009e32640108caf03d2002466186c300fe32ec22e849100b6180417c844125b632da03fc0210032330c65786c3009e32640f48009034e103c03f8bd9195609fc8cd926d196e1f3c23f87e90162091415b407f998632bc0f48011008a32dc22f919b1929013e00c807f00ce32ec0318ca100ca32ac307804f195e0024970844310ae332c4168cd30faa1864199827b04be335a03fc021003232fc0f480090aaa15340d18ca50b36164c05787fd08ae117c20781a3197e1ff42c981a5034e18cc03f8cb7197e32bc0f4854d0ab601040498c9d09ca332c25d86bb192102f61b88228815f06940d3840d008a01fe48680288057029433e40218042103c00c800903d232bc05e8451089a330c65b86c30bae03bc5ec802b0082010c64e8ca700fe333c2f68107015e21949498627199617fc31d91b10db2334a057d11f229245cc039846b048a02ba083c009003202f4010844d196e114466185d7081e03bc5ec802b03d2010464e8043194e01fc66785ed00da076465786c3034a4e440518107199617f4949928910ca12d48a481eb05aa1a1c383874d0b8e1b545fb41078032008405e80ef00da0cda077c44d196e11446618caf0d8632ac301919b2476326443190c5177a09ec27c820900ba) (q (ReplayFast.packedGroup 6 0x49ee258927aa57b14744de52b78ace275a95ad409144d2a7e0d18a9ea56319c471b51f7a3ee26f2956c1db04e1195e2e98656a5574cf424252a98c8a002293ac4b324e94a9e0a38d829453502451452a18c5644e2913c5ed244e1a1294dc5e70bd60c1294cc1250a1531ce2b4856518e54a5e88d8746a5230f5c1ec9128a51b159c2b28b4c80ff272403f89b085e70ee41795287a8122742941c3bb28161d7a1ccc58107314a062bc8480a37b16e48de527f99b624ea92cc3d10f6544f61b78115227907d60eb9258809b07d4026527d814600a293dc2c925a549de2de85cb0d0949d61649314a4d31bfc18252678ad2159c5a952658ad2159c5244c9987723262931c1c311b1497e2b4856516c149660ec8228a4ab02c407552539666070c56c47ed8fda494c56a87ed838a1fb2929c1c114c149462f7843298f317bc63c4cdb87520eac57c47b38b061ecc0d642f7878e336a176c2f705d9493ea0b89d2a49313ec0dc5241872e0e24185523f80c601946c1523d93a6070c4e452398ad2159c5d6438186de0e027e8c28304fe3f4251ec517147917062e085b50e0135ce0eb81dd1ae548de28e851714f937261d58dc91a7d24b60f7892c9ae717342de8d72a1c70c441d590e2a46b42b48b0522f93c60ab44f2522d87860caa8fcc51d23f148a649f81aea4370f148aa8df116e9485628b8baaa3f3145c5574de58b060f1c9eb4ceb9bca33aa8fbc5191479344685190a904720f7468851ef803a004409047d9a7aa1f644404e29837e38a28f3c57722c61d6a8f2c32d23aa369a8f0c6910b12067415f83cf055e45e411b88a50f6a1f7c3b481ad064e0a3a8edc4af0d013b163718ec4a3a70afc8bc51c78bea1c0a8dbc0770f8645fa764c36506d60b4a618c5f103fd2a867648aa1186137f60098dfca3670dbc0fa8228a35b067456f51a99cd622928d3c0b5280514fe29f938a9d1304e474451a587560d2c99b91a1a1a622521fec36b07f9335e2c78cd69ce70f74739519b851640ea550c3e315410b9e1d382e6a3230eac3a4518388da31da29fc3af050f428c143853f20791b7e30f86de9a8f460c6a3518f86e24f6a8c1c7b722df1fec8b75179846e0eb43c6516f8e2a35328adc56d221d353615f834d1a99451e2e0922e9d8b03fc1734d19816a3b1216dc3dd041a0f542c484cd1a320cfa12dd11d0f1a0b6c12d510da21a18ec8e94289877a0a22550cec906ba2a828a2c22104dd44660f89118a1df1a24877513d8a62066289dc3bd074535963178d64a25f09bc31d85f10cf90356012801f01a913ae1a6832c88ef15d42b0847709d5449636e8702a233029c13746e18dc212cc169511187e64ea2753d1111d4e30c2888c359069e312a714c3d51c5143de10683dd1aa943d615f82e4a1df08341ee910aa1bb0f248774329857e0d2c19450d78e7a0b441d150d58b8a172c35250d18046005405550c3804602aa860d0a921463442845c3b51d7941de378856b02024dda3b0c6890ec141ae1d38ed2a0bf0f5c9e14287857e0a1a367c6330d9d41760808b5c9f9b04047c046e78dce216a797c1d703b208aa776c1f1014e09ca774c68f183934363128d0c9dbf0f6c87b4edb87b63b561da83fe850f1c541434ed387923a32760c7151d813b361b98d269d930d641ad8ab09d8b0494386868905553b061e7834f057e06742c484d110da4fb445380b5046a1fec9ce82a09d7b0f649e14eb987ae0d941fd4eb58c2a173a755c38706813a9e1a98c289b7f0f7c6df46d98db2501438d4ea387b610da10ac215045d3a7e10682aa9d330f7410683651d321ee445584d121721c3434492b09d330d941ea8589179206b405a81251d233a441c14e9585460da4748c39709993a361ac83ec9d130b342664e8386ca100273fc5ed1dd939ee10c82a09cef0b341d14e73a152428c3d383971a2139be21785f89cd71fcc1724e6787860fb2688c3d51a21398e15f88a5114e1fcc3fd878b05ce0cb40b087349cb74a949d44e578bce1c0a729cdd90ef5393e1ec84369c970f248804e478752096a638cc7118d6312c28d904f1c871c548434e3f854e0a8c03280d69a4307d46904e3b8b120f540d64e3787761bf4719c5770ebd13061ea84c097930f545e44e2d8862045c8954ce399c62ce2714c3ed2156351a712c3b3237d3886222845c9c3b09343a24e198d1202d41524e158a4612bc708c423225538360ed81d90545382610882a49c0b1cfc8d34e01895e148c2ba842309c50c861e7858909a20c840d64c9d8e7a3272692c0411a4937f600880d89bf32cac3d78ade9beb1b6488387009be30ea41f74ded824a080419e41838f6e1ec40c147a78b120f543d34de98e2a33ca3d3d0a921461e9a6f2c3030bea0c1a54fc2c7153d32fe11b8cbe9bc316149b84ddd8762478a6ecc5790cde1d7a687c3d30fba343a6eac6330461374603181569b9b22946d342878796428c3fb82870ffd096611b82589b93434c1f74dc78d220f4c85e88809b870f4c148c691052136fe2c78153037932fe3498cbe9b670f6c84f4db18ef644826d6c6290da1050e0a193cc85e70e5c17982709b571cec1dc8bf704e2153417e875e9b4f0f2c8614da58876457c022826e8b93170c2e486a49b470ee437d86770eb1346638681251a31366e3b686710d9d362e38a906a9b0f1b341194d1587aa) (ReplayFast.packedGroup 6 0x16a4301820b03a2364c3cb8345223e45cc23192568dcb1cf474090ff1cf118e63558edc88c71b9441c84630c723732309c60300aa082c187873d10ae38e438e87291c7a389c38d84f70c26388a42bc73d0e7617221fdc05900de1cfc2ae873d0742154c2a5873b03ae10342fb83fb111e1b7c71e871d10ad223e9c480550e7a1cec711861310af172471c46138baa1c7471e861923e638d21fdc05500b2180c03785a90c261b0c1fd82fd05f63b746af85d5005e1e76313928b1b250fee02a85a90bee103439f855d0742154c2a581d707f63b8436f8e930f3a4cc4681825f111e3b3a1fdc0550b521cf439d871d07f5184e02c938900aa01bc39e873b0c32184c3ce93311172215c18c871d1186232c12f91c71a0d232e39e873b238e3b42461c5f70e7e1cec17e81ef1da2341c23f868490af016403788570c2522e602a93311a161b0c03a802f1ac60bec12f800b111f235442bd2f310c51e7697987948c274e2430c861b0e7a1cec74d871d1d2e172617e91c687f7471c76e43198d7e235202cc06f044e331470180551c56016475f85a90d761f4c3ce8345048a01d4019802f1ce2355c17d879a80b301bc1138cc51c06016418c861b06464e2422f84f71ce213e476380331b0a225c6d74319844e3a2c1fd9389026a0c6476343fb844e3a2c66281d70b86186476388571b0a0c64025889100c600b40178cfb23d2355a18cce8b198a39c4019889080b3380c715873f073e0e541508d290d5e016430d8e8a80f705648f5406f846225549eb838d0aa60e541cd855903ae17ac75a806f0c56184c316833f0a124f541fd807b06321cf41c6873b073614940c48cea863346345528353155501ee6138c49069e30b2037c1d70bd63ad403d895527ae1cfc39e93890b9e01bc73480331bf6388c092873d06321c3438d84fb02a6051c1878e87030222e446184d10b124e3218ccdfb00aa3a6c92e91c080df0e541cd83190066232c19f806f07360e5419f926f0b9218cc38a89788b934f5470b406f873e0e5471e8e130c1e223c31985c905463b84140806f0d1e257a447c63512f20d544478eef05021b2c77048cb8e7a0e341ca873b0e3613ec0a3830f088237fc0c088cb0c664f4470b4441a432456218cc73d1bee183c2208e810e360c3c18c9246888337dc30791c106331f4c415942280f74fb44aa81d7198a17ac75a8cbd129e32b4307806119620e7c1ca839b0c56184c308833f19aa0a8c666807b06320a043e98c0510561a3c220494f9d6a32f4656873f0e7a173c4a78cd5026b183c030873d026a1c6a4a7ccb1195a1cfc1ca839b0e1a0c6419f8979129e18cc9ed4eb58e7e1cf42078eb4a7bb17dc39e873b27b939663958cd09c9b1c9466a4e1b89ae113499e45c18e761c747268e5d09ae17026f9d3d51cc9255611893f11c9237cc1cf839503ae17ac70d89550c5618b430882a31cb20a040378c118d1e30424aace1b1be61cfc1cf873d072a173ca0782a31cb20a0403789550d1e18cc4af540f8b921b2c732494f873e0e54344828105461c544a753f18e7e1cf40eb840f27da39442f58eb4a7db189411853e58e421c9c7618ea527bb135c38053db8d4a33329ebc39b072a0cf42a98559046235749eb86150a254f5e0eb839b072a0cf411885eb1aba1cfc39e85cf0aa615642078512a7ab0e341ca873b27a30fe43ba4d5d8e7a35729e1d3c31c914f3626d8700a7871cac74b53bb8fda29ac9dbcadf037e2ce29dace650e4a3bba9cec7251d351d0e37186450e854e6e30d86ae9c9b1c943918e4ca7331adc71a538b8d6e388c30d8e34a7131cfc39e81d7081a17dc2e7538791064de63958ed0a6e71f4c415915880df0a0403753718bae175473e49a388da176c4d184aaa68b0edc9a2536b84a245fa52ad36b14aa194c523536b8c9e193452453698c221874116532f879215a499753658ce61b4a65fc0bb197d4d860dc87fc9ccf0d4c733535f8b1a0f6c0dc41838256459c1a68182a6b700cc2ed841e8843178c21051b784a246da90bc0330c02485c91d51818d761e72038d18100e14d5e018807483db00f40f65355a1fa4f1a8c5c57509c510868c58420a6a702941394cd787b6335a9a6c12b079a1eca9a2c76f0eb542be2b78521215d4d0e1598df0a6670db4999532f875612dc1cc885110b242b43c88d3f0e420fb2996c2c706c64d82444c8891a7d4c961da8264a62b0acc1f5530b876e1db4201530586960faa965c5910ef54ade4ef88b38942276237cc9d90aca276c45788b325964adc25089df28262752232c66508c919d633a86f90ebd3a361d38e8ca607164497fc77b0511202611b88091101131699b86f109894bf61ea81b0a4670f4c1cc4bef86d22fba0cdc05703353a2602d923287cb00c41f24d1f86d23a22663c569198d1f8e1e98d1e809f00e4027439d873a0024322838b04e9099e3f182668feb0ec43fa43319c1a0cc218fc3cf063d4be61e793ec989b0f2462650d7834a435a2adc3c50ab545762c0915d0b294bde1d88746a4c7498c47952f58036004405852e78a2e2b7293ac10b24e94b962f9843a8153006c00880a8a5c7188c2e74c7988fe31e296fc581278d0c161c7838506094b6e3ae83f0815b008c00a80aca55b075c95652d78a621172969d15f08b14b2e2b489e0a58f15a45a452c3a81227a295fc59100fd))) (q (ReplayFast.packedGroup 6 0x106e02b802f02ea01da1fdd3611b790e8639e862124550a16765871d1dd5072e38f8e3883571a743488c7c80f732f47498e231d1e017e02a86b480b3493c4ee404b80b2012c110822303ae01ec2fa83191c923a2c02f8e69271218849ce405f83ae012c03d85f5063201640d58e8f04463a2c71186c300be0884724873f0e76104c22c81cb08d611bc342826b19e9072e2eb8033083a207c41188350f3e12ac03c859102b206040ba8e8709da353a0d5c04b044601640eb807b0bea0c647458e230d861cfc2ae873d0a9619140d5848108b239a4236898d18ee46c436841ab80be012c02c81d700f617d418c8e2304463a2c1108e49271217ec4418869068a25a403c8d8102b206040ba8e871a9e135c8a0407b80be012c110822303ae06ac03d81cb0c460c649c485d1050a0e8435e862710ca21a488f834503f239144b48d7c874339c46c2803308da014c9ae428589f2188c036845f227d072e03d86450356017c02c804b0442088c7248e8b1c46072c9c341f98066468a03dc059009608840eb828500f617dc1d041cb90d20d1403c817b1b5101ee14281ab00be012c11083fb0be207e40fb8e551cea38bc768938710ca21a488f83450c26072c4b48079096a356c03d8d8887f70a1402c804b0442075c1d0d3c306331cfc39e840f25c50a1602c804b04461cfc39e81d71d163aec2078623063106ae02f805900960884111873f0e7a075c2fd938903560a147458ebb081e0c662f885ce850b012c111822100b2017c2fd938903ae06ac142873f0e7a17f418c85f10b9e103c22c8e9313261b247504319a6f23952142c0590e7e15741d085530a96075c14286c30bfe388c71e8e2f081e17c436f428580b2012c111873d1c563a2c75d86bb081e17c416c8ebe835706ac36086bd1c5506ae2ae854b0c8a12042fd873f0e7a0a1423681ab133a173c207845913190a167228e710e5639f20d5c55d0a96191424085a50b5e00cc236841d103e208c439879f0caa0a142ff81ab1d2e3974773872f09ee3aba0d5c6eb0dda06aa142ce511d1601e40c081691d4a13e46c241ab8a96156461f8c350337148c271405f80b2012c11082230e7e1cf40eb8cc5196a32f420786230336173a02cc05900be32e40258223198a18041108cb50e7a1cec0d5872b19a233648e3870106024f5425a8c9f0d624a220d5c04b044601646628221196a066e2fa8e58831b187439f84910d5e0a7464d405f8096088c02c8cc5044232d49c486211c990166025822300b21cfc39e805f0bf6182c3038ec71d7e1c6c10686ae80bf012c111822100b2394402b805f0bea17dc7618e710e421cb40198ec71d4a13eca1188251b09017e0258223044201647288057087a1cf42a9855900be39c4019818d1d861c847639423105a1e7c03b88a309f605a46c2418d8066012c11182211ca21cfc39e873b238e1c040f78301096a355c0ba80770f2e447c9ad841b1d7611ac342405f8096088c1108e510e7a1cec9c4862127ca3b1a02cc04b00b24e24310805f0e561cbc3928eb127ba3b9a02fc04b00b24e2431082210b82398202cc60100ae012c110805f1c8a063402c923a831b00cc49c405f80be012c110818d033606ac757828502d2363c39284fb1dcd0a1602b92170d624f5477541ab80ae1cf439d85f503560c0414285b70f2e447c38084b50c250a160cd817502d2354c69b84fb0e4a358a0d5c73d0e76471a0c6c05f1cfa06340ac818102ea05a47368d4b1afa136c8a0418d8c02508c142882c823f0c0412f405f8096088402f872b1c89017e025822100be01be43186010355017e300923b0e5601663588df2809701bc02c83191bde012c6fb805f1bf61f94432911f06320164656804b1bee01bc02f8dfb033637fc42b8e0f039635040238613096a063417d811f01e635d402b8869068a16dc0b18d9c80bf017c6ff88571c1e13dc38e8e1280bf103c39f855d0742154c2a581d70e46384c36f85f507f5012e18c806f00b2012c6fd8553081a075c2fb854b0e7e15741d086df1c26215c38e8e0e80974e240258319195a01bc6f78059044e10f402b805f1bfe11743619295091e382c30c87231c250fee3948e0e80bf215c70785d500ae4e2402591f31182382c43188690c3246141a28e1300be01d403c8d75005e05646a082fb09b247aa18cc3fb10c6431403783191962016442b8cd10e3a1ca466a8cc108c60c3c19c920d1945118e39e84f721fe32f49838ccc87f701bc18c8cb100b2180c36188571a12334218cc3fb26e60fec86288630fa60d143e6911f00b2180c037873d0e76118c18c85c9271217dc206873f0aba0e842a9854b03ae16a42ea8e971d5e1b7c3918ee68633215c18c8e1f1c4e492c71c4319a6e2015430186390066107c2db923b25260c6428d86b11d5a3a1c2448ea88c7339f43948e6c8c27175c92b446387f6431443187d3068a0164301806f10ae118c9c485a900aa174c2ea8e971da24cc422682f91a0d16a631386c32715118e037885707f6431443187d3068a01649b886030c4e18e43618e1e87f701bc39e873b0b9201bc02c83fb0c26118c43483450c720154037805907f6184c43191850b52041c13d8e790dca456473446e58e7e4e6a31cc0331b25118e9b880550b52180c105830f020e09ec18c86270d6218e438e86e500661014083827d00aa) (q (ReplayFast.packedGroup 6 0xa041288bc312560a1202fc04b00be381c6ed81d18502182402a933f26ad017e35d855d0a96074475a85e90c5e12048c1805e83a3012c49a895304a20a046e041cb8096389c6f78dc51c6a32c4717860900aa18dc2ee833d0a0e38f40e5871503a2082c4bb87cd0e1e216a0e5c73d0e760d8472b81ca867b012c6e2803100aa389c2a985590a1a35e46ae816b061e4f4c03b432780960e7c1ca84f709f20a8c1938def1b8a38f46d08d7907f632c2193c39b072a13e41a38553067a0c9c9b08d9c864f118c1938db91dc23354018892288c713e42a9839526c235b2193c1cf064e33346da83fb8062225a193c60d00ba0c9c10587d5050225344a58eb50e1e174431785b30d16301219ec39b072a0d1c0258ddf1b82379c6b882810d760c9c4a58c05050b18bc75a405f809637dc73a8cb91b9639e4128805e80f704d4206804b0e7e0e7c39e838d072a01ec36586cd0c5618bc15182710b9e263c49a89530d3a0cec71a407b80f60a14231839f072a0a8c02581ab1bbe33347058ee1006222420d5c1ab1822302a19dc04b1bbe094476743398d9a33f203dcdfb0e7e1cec65e8e2300aa01ec2f286cd259219fc7498245230101ee711804b1b9e1cfc747825100f61b2c8e142859aba0ce41428dfb1b0236a40258dcf0e760d9465e8e230eea00c40b186cb241e3a4a142cd5d06720c3c2a9839526c211046ce4135826a3b2c19e8ea10676012c6f582251c2e33648ac8031105a1e7c6c9413586760a141d08e17009637ac2ec833d1d4204d430c8ee528423902142c33d1d42336477783fb1c2e0a141878440850b0cf4750804b1bd600c430085d909b611041429423230e45fa142c2450c4a0a140258deb006218042ec8407039e1cec3889423104e20ac8a4885b10d207ac324881d05aa3b643588e7e89b71cec38a8c5287f70cf47508e41081a18040258deb0c4a1cf41fd881d050a1ae435f8ee5039a3b621fdc04b1bd6015c0188938867b154c1ca83fb067a13e475b433d867a154c2ac85150a1a0cf4777872326b23b2a19ec553072a141c1fd433b8676399419e8d5d1dde1c843938eeb18763ada19ece6500961cf41c6873b07363b2c2e4872b276a3adc775871b1bea16d426d433b86763a8419e8ecb0b924ed427b8eb6867b0cf40ec833b1d420c64732804b1bd6336401883950736179c2f48eeb1d0a00343e3882124963adc27b84f906810cee206833d03b239940258deb0e7e0e7c39e838d07360cec76586170b9e179c2f2929b1dd63b64720827105be09445e3433b887a0cf4732804b1bd63364018873d0aa60e541cd85590bb20cec6ca83410fca1e5c8a488a30f5607aa19dc33d06764ed219ec30f1cca012c6f58cd9072a0e6c70b833f067a141c75092470fa60d141f284fb1d6d30ee025873d071a1cec1cd85e71a12395a26dd1f509b60c0a3d5c04b1bd61cec16a82df05ba3bac3d58d66986f303c61b8c3a84eb103413a8271010644ca692c40d07ba08e416390db19ee069c1ce8d25005248fc73d4e61872e0e2418144bf849e12fa728ce5115e93976206809d24f917c620685f105b10c56019831500e91e763ce8c769cb311ac24e879d18f939569298b4e9ca32b340e18aea9c9b2b340e08a589c930ddc1f64e458fc642948b24e1386c64c7a6ffc3491ce537ce16387a6987f15a461f4dd3874e374a207d0a92146425c20793c69ba70d5c1f64dcd87c23d126c7c3ab0e1536262a585530b3d355e05a8d56922f0f5c48b4d858b0222026becf5b233641526bdc3d9221535d684690410502415a6b1d0390516414a6afc5172811356e1da93509aaf3f446bd4d53876a417a48bc35f2695244637592f690130f4c40448b9876e4d42441c0cf01d110362068883122d103620688b91221352e3c487489a8314742ca48f98096374c6e584b91bc5103647c85270819327e1cf8c9e9a6f012c1374d2981be03a2685c0cf1b7d34269e683028b770ecc2dd4ceb83fe08ca660c3b51dbd32d62eb803d2225220e44188f89187033c4614ca3878e4d0a64fc04b04e1326e1ea915c9893012c1cf838d04e130fe1d58782947329042518a38986b1d741f64c2da53e21420c1c10103052f5638a800a913f0ef4338875886fb0d6437683ab221e4ddc44f837d17a9309e2bb8aab8eda19c49ff4aa5a1fa42e24cec6711279264e869893a931b0dac20045bb86be4bb2238c3ab21c10cce199886088ab0f4c8ae440f824a1c34287440d881a115447c440d881e103422b85bb08e223e24bcd0fd0621257e2c5850a92ab0f346a3494f87b64c3a483c39104dd23561ec919691970f849fb4421807a1082461c3e1216122e6250890688ab103c206863308a9170e2cb85990ac116ee2e185bb0c6907561b192a683a7074c0ea878c916b0ac48aa488fa1461f8a441c40f081a50ca42bc3c907d920962ee91b6903f0704536463f8c7618fc15347e580a61f922d8c057006216c240ec5d90c4d1f96018816900ed12f637e932c891b11bc24644bb89763dd425c8f7c897712f425d8ff48f3b128c2508c748e4b17749b546e58ade166a36fc40107f20edc3b946b58bb2230231cc60f1169107e01e841e8c1715cc9a245c99cca1cbc76545a98b5210722e0c6030d861e722dbc281020d16a640e8d9289db01549a044ab866e3682231c73f2385016e02d849124e5) (ReplayFast.packedGroup 6 0xe62134c6ed06b22222131c26304d20e8a2d4c60f23250c9e01985a8852f020c020829682471864890863b024507360e6863b0de61a12162c15d064d04ce93691ab025d03c60788313058a1eb409945e78aca1652206c5710b3d021e31e808708d10a5e20682968b9f103466b45c9881a32622d9c40d250514462068cc289ef10348f344ed881a3402069c40d01a5031620680c48663103419842d9881a0b620e6c40d0399136e20693c8899f103447f44c5881a505225cc40d226112ae2069412890710343304463881a502a220c40d2721107e20691c8883310348d843a1881a458a091c40d02450e5620685ce80531034014433da43e016a19dc5690b020e642ca8375252d0ce62b485811a950cde2b584c4864f00c402980768633223c449418da1fa1342000c001031904d620681f51ac9000639d813500020e341ca83190c5e4f4218cc40d00961cfc39e81f50b9e185c114420b86a238a20e7c5e5039d01ee025807b1b8a33b412b8e2e839f1b3433f418d8002012c119405f80aa4d5a01dce4d15e900860258dc48003012c000805f004217646e24021831a0004010803b00be37bc0e78869068a015402593571b89073e30193990c4d06360008cb080bf017c0008e2a807737bc01d8e2308821cf418790ff0e2a38f201dc553072a0c8c2554021800200842a983951b420cdc2a98395243a0cd49b040218002017c01093991c55008602f80011c5638d40108e23009637142ec91f300ae32c2010c04b1b8a073c71a8e2b0bfa17640ec873b0632207465888652292008401881eb1c3e17cc2f78e391c5e1b4431b8c8313221b9a010c04b1b8a20744329149223e176439d803d222611b4717861303d617b425a8c0f1c710006010803b00be04d4025820b064e0cec000902f1bae376c6e78be70ba623043688863045a461402d83391a2d0006025833d0bb208b41d0886510c645248c2884d000200c465e91f324e6063466643a18d861ad440e871307423a6a19ecebb198a3a2c2ee85b086770c9c01d873f0e7617bc17c867f0d0a1b2419d8cc519f63a2c9a78ebe8677103419d86b100961cf449a8be50cc208b42fd8211103a2efc432869d22924dd4681433b80960cf2193c03b00961cfc39d83270bde0be433f86b10d920cec19ecca91b9e33949a78dde8677093c67d8c971b1a33d2193c04b064e0cec6ed8ebb1b223a3a19dc32700f6011402582510d82375c6e785d300ae47cc94a833b0922345c11683398e7e187414e86ae864f012c65482511991082e02f9225041501ee025832700f6376a193c251049e33fa142c281005a13b201dc04b073e0e3413782f9193d008602f804b0076375c73885e3004209146628bd30b62015474592251c05008602f803b1ce2012c6eb85e3007a008409a873f0e7a152c39d8559050a3a94193868508d6211c411878703d60b543818ec309c612e416a873d0e761c2464086ed1d850c9e02f8ea50096375c2f1803d0a961cec2ac85ed28323b0c28888230f0e303c0f542858e7e1cec14286b10d7619fc8818ebe850b0e542a98daf26c21ff40258dd7007a1cec19382851d7d0c9e364910d11862902142c4f9198a1f24745403b826a008401d85d70d86012c1cf855d071a152c39d8285090609bc34186c9064e00cc2e083390bfa1f242678cf5244a33a219cc04b1bbe12346814327864e3332142c13500be008401d86c30e7e082c142832714463332193c04b195200f42eb873f0e7617f49498cb510ca11ac88f9149083e01cc0f582450d0a17b43778cd0850b04d402f80210076082c0ec85d70d86012c2ae85530a9615640198285064e1b246ef92930f92219443492b9223e0d1418c925700ea17b447c805309f235c2193c04b0e7e154c5208d990ffa230c8dc81ab1bbd0a1609a805f04161b0c39f8d8d050a290419391b9053a03a2193d22518fa3a4c24a81ab1a46033c3fe8da8850b10343618d8d006607642eb86c9050a4a4c4328869223e45241a2841f03d645c403c80750202014c9128d231b02353c0418041052d0a169128e928417012c11641cb8062170201dc04b1b9617643618cb9006217046c681cb1bed008602f804b073e15741c6854b0e7609c424080211b9639c473a81cf0bba09445f48be3126e191c1168cb9074200c4740884d0bfe1c3ca1340218a961574240805f0096008401d85f9064e103414286bf00961cfc39e846d18ee082c4c586d11bc6173c30c871d1bcd0a16025839f071a09c41424327881a152c2ae84810e7e1cf42fd85cf08da262a01dc05f0042152c2ae848100960e7c1c68271064e00ec2ff860308da2f8c1288de707423702193c04b073e0e34138805f050b375c128846d17c500ee35f85db041611b4025873b0c4e444c432803b223e34f420c82ff096a1a1a105c6bf0bb600f412893108043012c39d8ddb1d761b0c01e85e304160a1491d8865223e452420f81eb096a0082142c5ff0c06002c1d08e068417103475d804b0e7e1cf42fc8ed1041617ec30185cf03b2381a105c04b1bb6178c01e923b10ca447c8a4841f0dde07aa02fc22500bd072e9128e6880f70954672405f826a1cfc1cf839500f6017c30a83230d9645ea02fc32700960e7c1c68553072a152c39d8339054609c40e5805f1d9e0cec3608935050a2f9a02fc04b0d76017c6568ca91992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17142de85cd0e361c0c2968949069e1c5483483f5212514b62de85cd017a1d042968703039e066c2afc5cd07ae171438d81d90e2a424c6ba83f50d963cba296c0bd0e82073c0cd83d907ae172c2e285bd0b9a1a9c38d87030b9616f43a0867f0a5a24ac4ae864d17a914b60ec87151ae90fde2b492f68523066c1ed88d8817b066c1ed88d9033602f41ec88e0817b066c1eb829107ee02f42968e4512f514b601383d7003e0f6c0ab85cd0b8a1c6c1e0852d118e1c540958fb08a5b067415f91791a8e2312148c3f7033a066c1eb83c10522180c29685cd0b7a157a301c5bd0b9a25cc2afc60b0ede3d94383429191d2066c1eb83c105223e6c0cd855d87ea07d2296c94723a62602148c19d0522474c29643f78b12066c1eb83c1114a0fdc4b287150ed21a744b543f783360f5c1e083f70aba23b43fc88a50b121c543b48d4d0d3a23322aec19b07ae1574452858903360f04818455d8b7a17344c0860b0ede154e383852f0b410fde4528589033a0fdc9d888ec87ef250c1fb897c8a5b250c0e088c4852325f40e088c884b71a246be828305023d52121c2bf1011073e371819b070a07640eb8243039e24bc37789410aee1d6c1fa8228839f1b8c121819b070a073c12d875e839f090c2e6819b07ae171438d86450dc60e140e7875b04b715dc47486ef1211073e1ed83d707b21b8c30581cf0782172c2e2876d07ea473c2c0829112fe2594490894b055e22041d6819d046e096c45242918b02075c38a93b111521f84148834f1cbe14b2148c1d9129225c411b82af1ac60a42296c715075a0d3c97c904b048e409a0e7c92712fa256c0e7896e87ef08dc1d692f88487066c49183db07ae0f641fb8242881b1bb448f43f78dda23a2121c973125226044b081cf875a06742c4823725f1066e2de85cd07ee1cec2a5838d0aba4284381855f081a0fe41ff877300021ac429681cf0d0a154c0cd8243133212744d2419ba1420fdc39d85bd0b9a1c0c2af838d07fe10343b986b1039e1a14000855d0a9615640cd455387ee42842de85cd0e761c0c2af838d07fe10343b986b1039e0fe429685690d0a00042ae854b0ab216042a9819ba4ee066c8b445538dda0ec439d8685000215742a585530ca6090c4b345538dda1d2444990a3207a0d944b2419ba4ee11fc0cd41cf8e76172c0ec81d71bc6383c71c824f04a2341c7689277039e11ac23f8ec31cfa180c65a452d8b7a173439d87030b8a25b41b2871b12fa1c54773440d87ee0e341ff855f214216f42e683f70e761c0c2ae854b0b961dc4000867f0a5a103447c89af0902108c36086851c7114b62de85cd0e761c0c2a9854b1da214b434248f98b7a173439d870303ae19344bb8de304a238e22afd0a10b7a17341fb873b0e06172c4918e391dd6157c3b8867f128a1b04768455fa14216f42e683f70e761c0c49189471dd6000449789430ee615a42c08633221e3cbc4498365214640f449843f787ee0edc2af836b07f1228e1b581f48abf0fdc00b8025003e076c0ee83b70746001c058930b0a9a0024322875f0abe17142de85cd0e0e22ec864842325011cc63598766881b10344d7864f13311036329864d13290fde20683f7114610041d9873091af416412890348e6316f400b80270b9a075c05e91c50e061cc449188d711f23e141288f8a91f323e41288fcb02de3c6a47ccfe302de3c82398c1d720b21cc481a48a387fe0fde20681db03ba0fdc1d183f707f2228c0d18017003e009c05e8365238a055c8bb88bc9147075c6cb8d9f0e63094446e468591f21bb4451440d801243c420683f787ee07d2206c0bd11fe10041d985cb0b7a005c01385cd02321cc438188e9117a263c1b289ab081a1a147cc816f1e5926ae47688bd003e009c0ab88d902563c1c0b78f6a8e631cc445d474b819e0a82398c40107660e942de81d90b9a18943818365121a23a44c789ab123223b42b4874b0a3a2264821878b0e6126ae2e585bd03b2075c79a9059211240d48218031241e19fc363908e91ff0ecc2de81d9002e009c2e681d704520fdc8e2870303ae23fa05ec1d903ae02f24c8c25711b9263e37689189317076c0ee83b5255a4aa41d1497792e21bb44d7496d92de1bb44d6484b8cf60ef4956417fa4c624320b8c17102e605f40bf8ef682e3212c79181711df1212e425816f1f19059e0b3896d02c605bc7b4496d82ce3be40ad8f0482cf05cc0be81671de105ee0bd81631f71254e406858b23b524fe15687e307e6225249cc3c9266e434c6e94937820223a249ac1251c7520c63c688308cc319841f84923925e1bb44a348d7918e1bb446b48ffa40623a217bc2f707e1095e12b8fc5049e3f6a12bc25704aa3efa47cc9730dde26aa451c6eb12d913ae15f84ea912307c411448638dfa4c5a42dd401148120b61069156904f29544fe8a050c96281a410c9c5094227023eac5910faa2b1455f47d58942128c55e47cd93e212744f747ad94a61274526433180960e7c64f826f0d920cc200dc01b002202aa3d5c3db27f11e2649f81ac881b1634206478787c246ba232c24108c91c761f080cf03691c4632986468e1342ac8b246f386ba24ea373c2ad11291a2e259814b0a1919863ae85948c8f0eac9d383ee8c3b16042b28789266d17c611c85f08c3308e489685f1854243b42f8826e8c1b0eec3ad45f98792) (ReplayFast.packedGroup 6 0x3c5401888970c1e0184970901900be18443cb87952292431439282090316002a44bd00f0bb2072c78a48638d7217f40ec87c910d6189c7fe805310d23ec41a2829700f23dfc0bb84f92011212e397900890831cbc7f7482d89b231e23d4cae3266e2b721c1c1a508820e72167c239070508661ee82390542086439d83bd059e110430cc1a51ced0b3e1de873b07ba08e41ce82cf0c311e761ac83fe84c70eac3da90a9215a20348c886c107dd012e02582628e03149443146a99cb21e72353c1a31aa11a961578cbe8d17163c34544bd877612f233ac5790ce907b62f181ec88f3162497e40c587220312043c479010d19a63348bd88c170d3c7314267902a099a2e5c1c31bc90ca61d383288abf0f4c6f042ed80960bb22a9c3cd1a990e7e1b78d20818b0e7c062440d87ae10da1ffcc350b290cc61de867b2675076e46e81db03bb157c0ee41db87fe23740ed8331076a0e4a198c3930607005c01388e120da0f64198890883b70ffc46e855303b2076c1c2830311c10ffe46e83ff081a172c47941dd877a1c040ee45cb8562244a206c8dd081a157e1de89368abb0294696440d800a23741ff88f283bb076c0ee80dd063d0ffe1da92ad0aba0ffc36688ba87ff0ed4956855d0ce219cc3228edb07fe24642e583d711da263448c85bd0b9a1c0c9d4840d0abd172e45290ad11f615b43a483af131a23a22aec3b50aba154e01588ae87270014479431f8e7644ea134c26912750a065e48283217106ce34e901a81ab435480d90d503b203741c281b307b60f6405e802b01aa3d346ab88b6836703743ba402b8b9616f40ed81d704de00ac956419b8752237206ec55d11e6037418f81b307260e142ae88af0e76172c00b802703ba075c01281f50aa61d141ef917d033615cc2c6884b255a11a43a6828106e60c2c08d815f0dc9154e2ae817e863f03742ae88af063e1d140bfc17f12860fee2b9937a863f06cc2ae81f506920c7c2b9877a863f0e142ae831f0f524ab218fc5cb0b8a1a9c06e88e1036615740ec877b1022237481b83a9046e2254406937b063e250c1ef88ec85031634140859a81bb03742ae88f30b96171445787450d4e2384408891305623f7206ec5cb0b8a076435280dd054a02d44898903214e236214fcd571081037600f802501be172c2e286a501b90a062e285bd03b2075c299860a83670a7c7f181d91faa22bc2e585c503661d14353901b0502251a0d9c29f0b96171400f802503661aa406f80dc83670a7c0d983dd11ad0a7e0d9855d115e0a7c3a28942853f23cc2e585c50d52244c470890305621a4c82a41b387f622bc1c2829f0aa61d142e585c50d4e41542e683df0e36416c0ec903b03ae40947908031112e3edc0d9882c8aa715742de85cd02fe15cc3ad81f506de154a1fdc8af0aba0a7c2e285bd03b2075c0fa8369045a18d41fd874502fe250629985a087f70fec074482d83b2096c4a343fb8b961714354801f0b9a009406f81b30e360fec4168947056225024a3c95d0d1e255a1fdc1d903ae40cc81f8f331f7a0fec848429f82b2172c2e281d903ae3f547e58fe31e2e00c4907901b01d20a7c354494391e623640df88bc8abb250c2ae873b128b262c05e4943876e0ffc96783d70b9a171438d85cb0d4e204487288ec92831a744d046ad85621ab485d49378ce24ab2494c3bd133924261ec898a90833d247a682811e9500de1dd803690670f741a3482d930e1a444a8481191c21a4448940dd9226238446c80dd12051ea647989131206001433d849f11f51da69de880c867b124419e4701a5524ab228fc36110590d0e0ec81db03360c0e86a82a2800b0c0c90483c91232001445e835d075624243b48cf3037e1c5446c940711d90c0e48c8005117a0f8c4198291121909a640690a9214623e2002c34311da09a438a800484d30d0c2e285cd0e350016134834311da0d4c48c83c302b20f8c0ee81d7204e24dc16a8701096a1494257811520c20c241818f910dc60ee400288dd0f52210428f8bd10ad2498c408825108e1147e25a851e8e0324642de85cd12121c0449449378b7a173438188e9131e41a2498c52f0ade4732134c91907560d0c47683c306a609a4092814111b224c44869209121224ce9d5831092630f8c93185830f1109a648c834311da24c4486856906de23a449985150e2a09a2498c9310a520dbc499c34311da0d4c48c88e9131e0afc9bb892f81fe06421a1c3691232501c46c8147125e23a4495890d131e0eac0ec83430e1a134445290ad0e8e24c62b1937a925f07640ee81d706c6360c1c28303022a35ca495c56903860eac1ac8993221d24a63759068924f149c2d04923857e41da490c58322cd247e2b48d3e87d30ab41f448ff8a3a502247ccbc91c3242e246bc8bd11b21ebc47648cd91ba22f447082ad08e6232640690a30fc6240a463c5170bcd23168568c509147160c28e87f98ad216523b4c90921c624623a5d0b7035d1d160ec81db07c21d2a342c2370d22343a33fc5190bcd182e31a822c8c0715a46e4452d917a24dc48442918a3a4cba0e7c3c921d63b4a0cdc19b12562544159895c8337066c49982b11289066e15682af130d02f6451819b07ae0f64296894b12620a4405e8741039e16f42e687030aba0ec40ec81d720b2410c46b8281154a1d12296c0bd0e82073c0cd83d907ae)) (q (ReplayFast.packedGroup 6 0x1f4a02dc04b201e013c7e482271fde016c7fe887b04463f4a02dc0350096403c921804f1f92089c8048fef089e0204396901c809f012c807804f1ffa030c02f404f806a012c80792432012015c018818b1fa6013c7d8816b00ee1e5c3ca9149230a4bbc21f86072032016c2488f4e80b70a747f080bf0e4a002a027c18b1fa6076401a804b201e490c8048057009e11ac018804901e608940348fef00520f9403e87970f2a1e643d091490f4a20d402d8f4f0922420c06084a70b4a3f84157917e80b7076414b8fe105ae3d02027c05f006a012c8079243201201243468ffd01de407402782251fdd013e2f0803107ca0b7c565404b80c23f4c0278ffd00e23f24025822100ca01a47f78f4f1f62016c8ce896880e301847e9804f1ffa36447f0406180c2061c211812f0f2a4314083827b00e200d4024818b1f920bec3cd8fe1274249b409091ef249a3d3a0c3c03501de4074394900909b2457c099412f825e04ce0c58fc8825f01c4030803505f604bc211811d02b201e2097c03501de457c097901c80e33f847f7862502663d04118802d009e3ff402b84df1f92012c03280691e9e3ec40b4807082674fb4099804f80da013a099cffd1fde04cc02580691f6205a40c381cd201104ce312823280973f840278ffd006a36dc2fb82211fde04cc80c81891e8200b4a1f800b05b21cac80e80ef1ade1b74025867305361aaa0c4cffd03123ec40b4884b039b180401a882d123a002a0c4c0350092061c80484d9031245aa0c3c0610c4a145422e41339096015c01a84d923e64d3c2e98f4118f2002a027c061009e406435b85fd089a40243118035026601e43978729068a3fbc80e902110d20bfc27086870c4e1d342e9800a8267076401a8049030205ac7f78fb101e6210c19a8029043e44e4069940c809f01842269009006a04cc270804e826701842269009009e061c7f78fe1006a01246db85f301de11ac099800b05b211fc8a784750db63d042828fb100a6137c2448fc90ce635ba099c5d30d7a08847e4803104a204cc392418783a2018601a8081203a1cac01a8081203a01847e4933d025f136409740619fde00d4040901d0baa01240c58fd31fc23c54018806109b210d49d7846b00161c9435f825102671f148a4887310ca19642d7862680c33c540188fe1006a40240998fb100a605ac26f882500c104ce42181870b1e4a3c26992250a1104be394900880bf062c7e94035806a3f82027c729203900d601a8f7f1e2a00bc027805f1ffa3c547e98055201e17042e9807500161e5486285b7020e406413d861b0589017e78a804f1fa600d48078f7f005e4b842e090190baa174c80e800b05e24082027c035201e013c02f9018809f04cc0058035201e013c7e4812f1e9e3dfc1108fef039a3ff419181d1889a212a0e6c6010952106a099c04f1f9200d48078133203208847f7872b20420bc480e4133806a403c02fcf7f005e013c7e485fd0d72017c1a288690f92189c7fe85d5203a08847f7872f1c36402202fc04f1f923dfc03c817504423fba027c12f1e9e00d48078f7f0072017c2ec8fd31e2a079400585ef026621948a49375109a013c7a08245203a11fc63c81cd10c64062099d00f0266017c7e9900f03a2188c14e82c58c761aba0f2cf1500be3f4c807803903be1afc39287c722920d14432881d058a17f47d8901924d64872099c6b51ff904be78a812f1f92017c7e98035201e3dfc01c805122e2137c0998797068a3d04005914910d217bc23f8c79109a013c122901d039a074680c85fd0d722072099c12f1f923dfc01c87250f8e0d148b8412f9efe04bc0178f14825f3c5401a900f1efe01c40ba8fef04424b547e9407182663f4c038812f1ffa11341108841201104be0978795230a016a038c12f0f2a46140998fd3244a016c7fe40359efe01c47a78fe1006a3ff478a802f01863f4c02f8fc922a201ac7d88493039500d67bf80711e9e124478a802f006a3f4c1128fef0836420c3cb85a5229208941118fef26463f22038c07100c6019c0328fb11e2a3ff47e9818b1f9218e40e5c2271fdd01c62f48f7f00e23f241118fd303a240242298fe1044e3c547f7802f0396483c80c92c9204107468a88ffd00e23f2478a82231fa63dfc0bb802f09dd01c67bf818b1fa63f8401c85e903a20be480484531e2a08947f781cb05ba0c9c26b8433087211ac0228f41049e07943e287c70f460d1403843279efe3fbc16e8f1503be407418488df1372015c0c784f91ff90be67bf818b1fa6074417c8f150a2a05dc4de822503310be628a8f7f03a23f8401c844f1e2a3ff40bb805700f21f2441287972032002c8a4829d0d8e08940cc8fef136e2714157885e83a33f8430b81d9007217a40e8900905f2113c78a80eb1ffa05dc02b87c9104a237c80c800b203a18ec3638c7908fe0e8433e42f983a240247f08f15007205dc075807905f21e5c00591490e4907467f084531e2a03ac17c80c300163ff42ee82510b61072e0c081752012490c7bf418b9fc2017e78a818b201e017c7fb85e300aa07441938bd3203211ac236824524f2002a0c5c05f1fee178c0e5405f8062017c80785d90b8101867a082f90015017e018805500be3ff422780611e9e09fc8b887970f2a452486287250412002c2d282f926523d02030c05f1ffa0c8c0e8901880bf) (q (ReplayFast.packedGroup 6 0x1c1448543238a361e0445f431784a2236a181d09500f90be684a803684a30944178c57300590b861ae82df875624ea16ec35d21c50b5e3758dc8850b42a43dc880d115624ec39393c684a3149c12882850b421dc447a428592360a14162c57100590a162c4819d0816102447e8915120a15b414242518b12246c12882c50ac600b2162c19d0816102440288011126229469f871f09a10a5e05a80e8850b0f5483a910084a3094448d428188ce02fa128d209121606742c4825084eb101420586eb0ad646541884253875634fc390893a84a315ac202840b08121bac8378542849f0ecc8da422b898e14e426541f383e618bc119421f8dee00da10cc6e325ed082628e8aac840f0f2411b83a9106107e61ee820d054609a41cb834905b507d63d48ad083cb42a4851828083bb146499b8337113a14f4405867e83b70d4c1aa834f1539076637586ef1855075e1d4931483a315a495293b0804f00f401341cd87ba0d949b141cb87ae13349d2820d072e1c343b082a283370f241d5932f0ad20fb4393872d21664b7a0c5c673222901b640690a307921604398806c83132c4c5318101168500160028218830f00141c1417f800a0a5a091c005024505b60028d248267001413a412f800a397208fc0050b9d041e00285b281db001427b40dd800a13b2069c00501a5035600284da8187001426740c1800a131205fc005097102f600284aa815f00142414095800a118a049c005088101f600283a0806f00141ca4029800a00a2015c1c12699009e05785e326110096304828480430454298801f99be155c708401787a642fa002c1d903ae00ac00280bd076a091495681db1b423f8c4a2890907ea08ac366881101a900160158021012600144798393121a07740cd88bd06ba0fb440690a3002e066c45e835d07da203485185810ece23343448e0c802f07749d888cd07ba23b2002c8f3002e009c01280050e76077400f80b1006e03741a18d9f1fc643c43a883bb02323dc4857852c806f15cc2de85cd0ed648049c7866f080615443ab80370901007e002807d003e001c0ee873b03ae037487883431fc63ce43aa89908127024c04a88f280fb1dac03e409587f60012049c8f3005600840fa834906de024c48688e9074e1da41f6409386d223b203ec1dd002e075c0128fe31f96076c12782511e86405c33780b0805701f401581dd017a23ca015c02b115d020629786e4805701f447980bd076a00ac181827b0102007c0128d28810307640eb8081017a0f6c4a283b51db6312401586cd04590206479807d87c60e4c1f1802102fe077446e819b115e1d1447082ad280e23b41a9874511c223241f54021804202f403e4021879223cc0ee8245078217142de81d9002e009c2e6894521420ed41fc8365238a1c0c0ed871b1a8a38e40108def1c7a0b84192896480fb0f2447940778b1a480203ac2ad046e0f143f1869d217901c6384915480df08dc6e14061a14642a42c48061035901b62b4864680c34eb4268405f895e1484286405b83e624f201ac16d02d23c3a016c527240d00360fd851080173f8478a802d1fee00cc0058869068a00d4006845900c2117a025c0432395002e006900f0d8601bc005805b2012012c7e9800d201e00b47fb929320323c5401985d70c4e18047fe805f00ea1e5c88f92111e8201b4074800d201e00b47fb80351e2a00cc02f80750f2e447c8b985270f5a1b24810406d80da0a7490e8083280e037a037c05b20120034807802d1fee3c5401985d70d7e189c3008ffd03f2208c3cf806180ea017e02984f91f61016e006802d006a145422f404b9e2a00b47fb8033001a403c2eb85c0806b408478a802d1fee003480780330096447c8b9846f1e82468c005805f08d6184c2eb805b203217f43138869068a45c47a78083006a3f24021888a806b45240168ff7001a403c2eb81eb0dde40743a6803480b700b47fb8f150066012c88f800d201e468c005805f00b63ff419186c901d2290202fc00d201e1b0c7f0405b9fc20034807802d1fee3c542eb806f1181013e3a6809280973f844328797005a3fdc78a8033001a403c2eb929322e240647a7832311823ff201ad11f2292211c057807308d612d41229226801b3c540068fd30266072c0068fd300aa00b47fb8033006a1f4c1a2882b009500d60068fd300aa00b47fb8033006a206c41191850f3e012e04a8077201205a47d884f922b23ff201ac0351f9200347e98055005a3fdc019804f1ffa016c7d884f92012492c80e805f0b4a176c104804b0015017e0168ff7083a2174236846f1efe002c08f8f4080b700347e98055005a3fdc0198317264216b41038609083a09ec80c80bf08da002a027c00d1fa601540168ff70066467c00691591fa5012e13d800d1fa602fc6bb8fe0806b017c006c02d1fee3c5401982251fde3f841118fc900961e5c88f9149015e1c94039800d096a002c12280352039012e0258f7f005a3fdc78a8033044a3fbc7f082231f9207648b887e51e9e3ec414b848d1e81012e0168ff71e2a08947f7822301da3f2201ac643204100b678a804b201e016c7d8802d1ffa01ac8a8402d806a012c807804f1f92089c7f7805b1f62088c7e99243201206040eb80611e9e0a5c7a0802d09dd01860278fc90096403c01a82231fa6490c80482271fde06047f082532672) (ReplayFast.packedGroup 6 0x17a421d474d9456289450589e90176172a3a2ca4f093a2922320c641011611a20edc74d03b61d123a8c517175d1d360ed835d06b22a6a3a2caa306b6309239bd1ff18661bac61747318a3a26ca397c5170e53292c7228a148e43145c516471f8792213c68288588e1327cc99b89e68e074c044df46e58a8e4c7236ec6470b02165442c8791281228940cd8a2e8db714d480546bd8b0216544278851215242b45e4868d93e627ac18889f68cb3145c4f946478a2e14744e146438bf248cc50646278c4e00a231dc5690aca294231cc3c91ba5077608081dc885f10bc8c54627883e4aea30dc70d0bf1184e0a38e128c1f0dbc0f7937c8b6f05142db46098ce243b2303c51d0a2e2b0a300c2cd063d17f628b8c848bc707bc49445e186ae14641ff45d78b1e0f8485881b90296034a2e9c517173517362b2856717551716295810480b301642c8807f0f82174c4f085cd139e0db42e245cd8b9a0f542c1859100b21f0403f932506e227449d88715057e0d3c45384d70ff6049419582010bae4fb447245d78dde276c29281968bab09944e845d380b2174c4e785910f8201fc1b686f9076a099484f89d1071e0e449d888a5215a07bc43087432139174e02c859100fe1f041da82650b9f07444e845cd80b227222e2d0a11f360e3c1c88d2a8b8348c482445bd93ce07444f445b7827600a22d9c6eb0b5f0d548c445ad93ca07044db45a5888e115a2cec6ef0aaf4ec438a834f210d150e18c93368a7b14ac83d80288a73127451a42e3869a248a02cc58f05c60f849fb90b103720344060859100b20ed411c89d903e209bc053852d893a275a171d4070b1e0b8c1da83db037242841fc8125069227344e889cf057e0f2c26bc71523ae4ec2171d24f036e02d49fb8391070a0504a0389cd13a627441a993b10b0222b43c884d713be0b8c29589d485c74ec445287f313a60d4c927852d06de273c0e883a7057e2784338827103be24bc171452d832e493a26bc6910562135c2214511876e0992184ce61270a0c2227bc1ef21be09cc3a68cce810f021c2b044f38c220a92277c04703fd0b063d3884e85030b1c10d88328153067c1608206803f337466f801f01520a02276c75d096d078e0f081e3098d139633b8667006d0b9e377810105cd1386299939489bf205c82744c7898e133a26dc3b108e913661d8858108e9135e1bc801689a7161486e425183de4272007c251001d133e12888388993094440344c784a21e12262c0b5024a4b02261ce3f228912e61b5827889570d4464a4327864e1d1a23dc51d08f512a6739884e89271a742034491816a2352246d1e3091343f49d8448387920ac484c888089030d741ff447f87920ea43f182ad213101b6158806d116911d68f1911b118d11be406884f11260fb43fc872d123d118e371928486430f540ce90a921460c843ff444d858e0d8416d4441875640f41f98e66887f077c175443587221e9a219c7b5114a134471d870d024a245a215c3d706be37ca20ec3b701d9106e1af8e24881701f470044098e3e1d1a1fdc3c721c5094612883fa86ff0f6c2c7837f129d06f62c780c103790946482840904a2145424e88b111fa23dc28b890b095e108c7088457022604342238029025e119c8b4440984a2147445f4407846e005a202cc2d0b290f962a987fb07c90dfe0bf81b886f7189439b431ba2c20ab48d0425184a2243c18d856912361594485856711fa24142508915017a23da18dc251121e16042058409063623d4202891b06f6236c0ce83d510064bac455889d03821d9c45f837f11c64fd420d437f8d3a24121bdc8b111ea09444878581080e10242c783db120a42c444180b5083a238a18dc8b104a2243c2c0837f11b6102c204842b0bf24bac1bd831b06ba22fa18dc58f0282432c6b4831b11dd10ae128890f0b02101c20481c5110622fc47181b7016a241420ec69d0fc620bc24d440584a2243c2c0840b081210141ed83d711b623bc0ce880311564ec2202c41d0eda24541288405121d1076203841d033a3a7475988db09e613e40dc441d876e094448785810816102440192eb1156107421981c1117e16ac2154433883a236ca03842b8e2a23ba20ec251121e16043b284d1079e236ca0388ee8837443c475440589422412201c0cb018e00a20a7c0cb029d0dfe2058409033a070c975437b881610242ca837f109e0dec402437f881610241ff837f25d50fee128890e8457040411543e5914e13421d0d0b9092a2f221cac7710b410e4e2b9876f0b3908ae377822a80bf162c02f4383817e00a421884e486871bf487343238ae24732186c50b0c3e0c3218bc573062d094612888f6862f1dac2ce42f1901a41aa13ac527005a47c42d0425184a20c5c492831706461014205858d05e21c144d3899b0ad609d418886eb0a2a146c44c8383119d0c5e1788343062d0e0e41f8141125e13221a1c8b10b1a230c191840708120f242c2834312c61f8c34e88a7115222b43fd878f0f22126c05a91af25820f7c09289830e2a0d4c196812d06ee09fc1f543439162163438288c30646501c1a188a50fc6413c4a64343a15a0c44485433788565042192c35321c50c8e47a82510646236c3d5891a8647094446d88f5080a102c3f588b1019e241447183250ad60c8c37584c3111e20ea193c6e30e9219144d443258b1a)))) (q (q (ReplayFast.packedGroup 6 0x4cc33984868577008415d82ff27b2008417f82bb00fa01642d883b50b56227c24586710a261be42ec8a3d256916c601082ff0f0216c217fc2bb0042263415d807d00420ed402c82ff0ce2227c28987850916176217fc02105763b541ed805905fd0cee30a8508853f0f3c14f42ff8d0e191c31d858106761654510884f10a2416485681e505fd176635786ce8577008415d83b500fa09943c0876d0c7601642ec909f07821c0c8ae940914561a7450545d980420aec03e87810eda16c602c89c907aa18ec4f087030e5218748ae8a090d3a287a19dc9b7143228540ee8a0885ff1c244fb42bb804201f41da82bb06d607bc85083911b0e09c215dc07d0042191c3b6863b00b20cec2c08595109e428c35883e3048a164434385b114423f7c80382ff057614d438987e90c661d4c433900d252620747fa915f1f8d16c68ae90b907a627921fac2f520e10cee010807d0eda01641ed90a10d0e199a17fd2330676286214fc3d31415079e348845480fb00841da807d05fe00841da807d1d7201641228401053e44a411082251e2e3f2c8088fff0bb216c208cc9e514161ebc4db407d80fa008408c83b503cd04663ae802100fa216c1fa80db00420dac1b8858f0372052c6fe8133023219ec343875283cf0fe41ed80da80fb1d7442d802100b216444a786f90b021aac334877321ce01f438181e680fb108c03e429f8d560a7c33c475380b23804333c2b9023a199a33cca170942284a333ca211ef90bfe8dd80da8233380470a82ff0231189e1da86711b36089c13845ed8bda0c2a2aad3b1154d144e89087590aee5012261c3710461035e11c8679041e035c061431f8b6e065206bd0d70c4d018e400911504720f6471f83b504e21dcc882910321ce36ac87f8707044212bc46a919901ae130c0338063063e155428944c387b208e41da82d3220a130c6bd44f18042253c068858f07b206e411c83b50b221dcc39d804b0cce19dc25784ff09e2369422b8a38809708e41da804a8ccf1d4c3338ed6906f08e488c85d69067018c89b48018ce6477a208c64508211eb63778bb88e9b02fc0cc42ed85da09ba390d0a307a61d9238bc5b9220d01f6291807c8e0308ec047407d80fa18b6222862d08b51b765c08c5116ed1af61cb823d06821c5c01b4643a3b2142a2f5c231045217ac9644133876a163c4a78d7f0372052c6fe841f026516fe11693692271006e909801b0b7d012e88a804b04e1178e536851916bd16fe861815683e307c48a645b59ee63bcc78581791e1d169e2da85be8ab306948a144a7951209ca224c5590dc20e8a210d0a91c750df61d78b3c804300844e94277a3160c0489542538a2e2cda0f6c5e30eed05b64cb80bb1469027e2bb870080430df401082391076027c3398250813f027c41d828906fa008402c8dbd1b76436c42d816d0a56402c2c085170e5e1c842208a5082db027c41d828906fa008402c8dbd1b76436c37c86dd0a461082098c6b105aa09140f78633056e3f2c80887e70bb23022082c1311ff1027e010837d077201642c892cb1a761ddc95889290c1207ec0828579013e34d40b681ab0c8e20cc51e41ab8df24a1a082c3b90c1219c495886f900b2104486d8801250d008641d837d020a008428a86f900b206ac2c081e78b2a213c85489d9139a45944e441ab8ce6163c6978251072233ba098d14903d9041601085150df201643ae92cb0512216c291852b0d56190c36e901b280e160435e85950262214442c835d215a1e441f8868d04a60a0c50c407385aa09140f78fcb03ce01cc2ec8ff908a64042010c37d00b220ec25381ab0ce6041413b84af022a008464592851476283c37b869d1c8a406c87f8bd113d909de02c81051002402a082c1ab06fa129c41d80590b221ddc95881050e0609dc0a38363032d09de37c94090e99041687386f50af24ac402c8141100209dc386850f27c2041422441ab894e164402c883b06fa1dec80586ab2036145c0d585a70e5f045470a45a7942a1a7452544a786fa20ec210872f0b221ddc02c92b10c8e1d04122846b0d6219cc80185a710ea20dc37c83c9094e457434e89cc8e5f0df441d92cb084311ac16a8059048a402c95e86470a2e380421184211c291c0e3978658890f147438142778df217e2082c1410dca4f843398105090e20fc13b4449a1ce1bec33987ad089209dc6fe80d90872027c88b4277a4ea0ee40598627072209da3d6c673006e44fc00887ac907f027c06c483b8a5a276241cc3b9142120d60878e10885f1bfc217406b895e1424035922088430c047fc84211f9520ce93a853c90632ebc1888bb4905f4ec462c482d89422d9a415c51716c120961a98b2e9047501c593481ba80e2bf2083c579020d205e28b8b549023145c5a1437d93a6273c4ec89d5102201641be89e1094212744ef80bd13ad0df637c837d01fe3854296481180b227642bf89cf074e1be4400880786b2200e1e483fe9003145c4ed47f98a2e0ffa3f2ce8d162d1f4e2b48b3c8f83159459b430d8282163c1868bd08f5b10e484a47858b2214d43c247a986e6076c7f847a5874e2c523d1d40716411e7e37789ce8f2f01240c8479586e6076c6934785823a47dc15c8f768c4f189c04f802885730ae44ed476183123e023aec75d09421274523475d949a128c521475786de339a3aac45d08ae) (q (ReplayFast.packedGroup 6 0x315c28e92672811192e5a58e4515b112ee0c281530c961b9c0a9818507a615a436e83db0b1e501c0dc894f0e0e052c3f1869d080622948ae90ad0a2a4bdc37180eb06fe011425d84e916991b9e0c28b030e06054c0c283d30e123a8c6448ac124ce1b9a384c7090ac61c4c7228bad15562db2389cc8915562faa384c3d31696391434e847714f11c0e0c281530e06192e5488c150afe15a43a0851d0b2a50244278851180242a485190ad0c9638ec2688c51024a1c3448b8bfc8e07054c0c2870307b6163ca0381b9129e052c20183d30ad21c1c34e915d01d602843364707957a23fc62a470382a6061436ec3d30ad21b7453c8ba90dcf1a7423b46dd87a615a47228abd0a3a1ebc30492330f663154428870d024a42b448b8c51187906160c286d3893a2c120c2c18502a612745ad86d30a3a122a369c581093a159c2ca884f21461b4ca0393b1164d1b4e2b385810b2a2144856884f21464ec462886d315a64cac56846d3a4661c3492c8125164e245c58b46cf8a3a145c545466d8a3a2962334c51d14cd199e28e8a568cbf1474540464ba15a501c99586dc8c87147453d41fd8cda07f231dcae322c22b3220ec09301d50a0e28e8a7684b7213c0f2d0a30fc62b6a0c2c18503ca127428e8ab483cb054c1418185093a2c04751876d0ace16442c083d30b2a457442786890da61b5432f81e50a6a107430b825b016a265c56b41e5a09a07945d146298c861422141ce59030b054c24e863b030a1db41db82830aee148c890865f083a111431486d50d12048c28781251a2a2b6a141c1530ace127431d81850eda181c58283d322ba1a2431986d4830b128c24e856702a61f5460f899f17661ebc28e858107a6265c3d980b9016e3174919859522ba0a0c09281270e1a1c4c38788510d2e245c41e8c47030a32342918fd88c77128c24e85671d461f5428e94072812317219bc577066d18e628e8517156d1876924900a8b6b145c54a429185222d4a26bc3cf09ad0b9e1ae82e682e305c42da461587724f02037c2af00dd093e1eb824e82cb0ea484d403582ca00d2304c1c1114517660e2863886fb0e9c1be45bd877a182228fc3dd0a3d0e761b5868685db43ec11c83d9073a0ed417642678752099a2d8c3590fe916ae1e38788881f1604207451398922fda239c0b5002d0cbe1de86710ebd054e243815308e60cbc0e281c314f10cbe19784730a2513c62b484f08ab315a42ac432f88e60cba17bc35d01760ab417b42e1893a159c28e85830b2a21643c882e116b515ee24e8ada8ab30eac1ff4473890e054c24e8473038a070c53d4473893a2c142458487093a054c23944c7a28e1c1a239c3c90ace2b6c28e835d08ee265c25b828325b5054e2438153098e11cc0a98513890e0f2493385390a262af42c084808a2714e493383c90afe1204289453987562d4a289c57f07922a4456083ab111e11ba278c3ab09031474240447382a6121c23984c7838a2992239c153065f2d2c24384a114ca2d441e4857f16061a7423f835d08ee2bbc86e928d25621e920a9c487093a0cbc0a9849d090e122c1488b5a82a712742438153065f071453341538916121c24e83c90ace130c28e84b710b21e446e984b710b21e44a048473160a2c5c59382ad02a60cbc57844c38946129624e8b588917127453342a98552317a244c48922c1121e20b8b3288ef14748ae4449877602543ad4417893a2cd220acb3b09422cd2208c41118ce127463644118942128c63242eb8c964642115c357074e43720c2c22b082e1054263403d875a0d6c377810104561cd439c82eb030a00f420a85ff10d50cbe33882c704a207bc1b08391047a0cbc1a0871901290c6e2bf8b7a85ff0f141568df085a3392c58542bb86a64ec41f98132853f03040dc413387521b9a06bc3ab063503563c8844281a7024c86f40a78e2a2a8a031ca4d0d22284a02cca430ca627fa025c5391465009666d837d178900860108025270200840128d5b004200948458021004a4c4c02c8021004a018c02580d5076a08e433982711892062c053876d07b2035c0698e3f053e0a746aa85bc81a712bc0d1858f01a60e8c1688559238e11da06bc6f90c8e4a1a06ac3b50316029c1ec881901ae2352025c021004a016402594071d321f32025c021004a4c4c010802521f60164010802500c604cc3b680b505fe0344025866308d21b246bd858f076a0aec11c83d9089249942c885d7094a088400a80d5229a1cf41bf804507461584959857b09d2145429192b485ff499414f85bd07aa121c4cb41338eda20643449265090e457451483cf093a28aa031c021004a422c01080250b2204cc3ae806321f50aee0048411073904ce0d18021004a0ed441b84f080fb273472289d8804b008401283b504ca0164010807d057600943c08133023218cc89492d6826728ec5078e4513d9046631984c2804b008403e82bb184e016409980252656046417f87311c8a28ac3d789c085ff046414f856924664b0c38a8e45145504ce0108d53004a008403e82bb184e016408c829f0ad204cc2de8e450a3a270214fc9f7138e1ebc51741338b0216544289233215a1c5450d8c51145d0096a03802107b60ed41fc805900420aec2c7829f0df20f6c1da813322ba33bc648823b04de088495a85231fb23f3c79e80251e1d04ce01083db00fa) (ReplayFast.packedGroup 6 0x17b232bc2ad078a1c42321ce7314f511062c484408c7715a48c844c98a3a0d743304219a15a0862260c51d08090fa685583a9078a0fa2245c3611b0510261598ae087e70ac457b42eb87722a7a170c35b14390ade1dc82391a6e1a9a148c39707120c1a0dec77f0991066e2508b16830b1b5436886710eed0416082818482a70eac1e48581265e066c237880f214642b420492de82a31da47334105820a1302094c4a1169504160a9803d025204140de829107c2033c0da8151029636fc2c882eb05c20fca0dec1290b2204140a9803d05d61dec56c8291037a1e54424928d091506f61488129020a16443bd8153007a0bac87b863b101a213c0de928d1666212415b463b82a604a42c8803d05d60f542c085dfa152428c0d781ad09a21d9c05a81250e1a1a2474f4291825216440a9803d05d60a4459941bd8b063502082c1530b2200f409482eb020a06f40678dbf07e72ccc5928aef06ba0ea49d883f310ad122e28e9409164906f6082859102a600f409482eb15b2177c373880d16662bbc1d486f2820b16440a9803d02520bac08285bd0c32028404d81bd0bbd04160a9810507c2033c0da814b02a2088a082d2670b0216440a9803d02520bac0828d40837b0f8406781bc85d7220c72a4105909e04a42c8877702a600f408282eb0f51061601e8a64825304a401e86dc8253054c01e848b025200f40c24129807a04a453245f5918a2142094c1530252220c26045df807a2b643d78b24898300f44eb4129807a2d2c0948ad924ce0f5428e8477092a265a245c88313ad11ee1d8848c85d7344456c42e1a25a024c1de91050be1088e04980e4807b00f42fa41cb86ca072a01ec03d0b1e230c0a94131812616f2076c5810792120201ec03d091501fe3518e08807b00f495f807f026203b41114131826201fc01e84a313e907b61ee91b48253393c0a9407f807a164403f8129007a00840a98851215a04c43ae8e4f0c7504c62c8803d004201fc0a981ed0e5204c20f6c84f0b2200f403f81532152160c8b38e9913a104a62b3851d096d01ce06480cd005100f60f6803d0fda01cc3988129044621643c88ae115aa1d6c1f882b3159904a63f685830d52160c4278859025242a43c891671642328c57442b7878e374c5738ca3163901ce01e81ed02a60b8423d82450b221fb413d877b0f2a3f8c26082eb109248dc805853500e61f143f484a3056d13063f68851044716042b3822285d7159c856871915aa0bac570447b8b0616443f6877b01da11ec2608ff088f7213c85490a322ce3f8c47c90b9044a404435c8b2c85c3054c01e87ed21ee15ea111c4a30cbe16520f6c03d03da1d740f68731007a1fb4098c51d0f5e2c841ae813083db054c2c8803d0fda041401e87ed0e6207b42b385810c86213c42c90a30f221c4c2ec8ad483db054c01e87ed0e6207b417085bd014219c42c1856704462564958843b08f613042ca849d0c0d130642784c106ba2c8223dcfeb08da3f92111c1530ce224a43a08583048a1ac42b3827b03b63fac7eb82b70fce21c423d82450d6242a485188f92172088c31b86571fd10b862c887771fe20b842ef884e85c3160c2b38595093a0b8410445dfa15238ec0b48f1683db054c398803d06e60d242c887ed020a1d641a4851d026104160f681048263160c2b3802b0b2a21643c88b2110ae0ea457441059fc60b54358827b048a08e40f783b902620adc1288fcb0bbe04143f347318e6215ea3aec7590eb70d7456a47598fda14742c085670b2a21643c88ad507920fb43a9c3a915991cc601e87ed0a3a054c2c185670b2a1ca642786e7a14642a410688f88c331cec1ee8239077a16f400280a10136033430c8028895312a42ca41838382160c0c14129909e42a48b38b2c807b00f409486e68e33128c5dd41298382160c01e815301da213c854916702521c26596848989422c9a094c1c11d3103b60e085830d5100f62448153007a0704076403d82a6122401e80ed9c9e2b8a01ec5830912159c6a081530e12160c35883d9109e214442990a9214643043f9883d0f621e2c8b38e3b11f20e2412081290e322ba4597851d0eda4b741b58b0f042200f40768b288e333a640a947098b060f6411c90c10e11190e2ca849d0c851c4e9d88b828e13159c23d46a98ace3502244c15309121aa428e85670b0250242ca8851215a45846288ae926562b9a244c6a907b208e428e8489109e12748608ada8913159c25b41858e1229920a9c4891606054c0c284890e263a8c36ec6dd16951c4e0c2815309122d4c5a587e3114a42b41ed8c5121422c520c2c185091229920c2c489030a1c260e08ad88e0f070456744898912130a373c4a315c1189e6a481b08beb12744ec448982a6122475186e70915131e3b683b7113e19c461382710bea0bf426386268e07390c9d846e78d520612244c6e7030a122c381849d16b62bc42448b268e070704a03857a8dcf122c0a9818500421aa41ed858f1afe06e40a5841c8d5307042bd41e583ca224a0c1c519030512ee1e991d2886f0e4421b4185830a12ec4eb464b8d561dcc80d44bb89761aac0c2864b182a128460c464b8c96159435486dd89422d42354cabd190e3214348851d200a148c354464b87a6192c34e84770fa9192e1e98abd190e1a4423b44bb830a2c0c25d818502a6192c75194071582))) (q (ReplayFast.packedGroup 6 0x6e4092871523c9090e32d868504861c764a780c7023e028c0754719869a1e12121cb1b235a1c6412186a50e39090e1d68a7f152e2aa42c482428cb7196c441865d824629ac38c8b1b0cba1c7656f83d521722cac8b788a68cbb1a3c6708bb08cb7196c5f6849f17e9196e34283b720be1a943558b09055e38c45958da7114a12ec27544f38c161d92275c75b1881110e11b82af002e02d460987d882471a140918d590885048e22184eb0f02110c275860f024604f6067813d0e3913ae221888314d6110c34283db09e62cac3528715079e163c3b181b9114e04943fd84eb163513ce535868516361aac1ad86a506ca3fb2091c123180e1dec32d44498f8a2dca221caf50892110c3ca8123173a4fd45be8691055e4fd432e444988861e543ee836f27ea183c2bc81230ef6075c22686651896112438a821110da08c405a84f288871e540918443173a0edc3eb935116f91f5e1db8b89055e0dc47eb905f069e2e42221c795088622e434245118a6226a2221c44316362cac8f08b0888871e5428884428f2b2b7c38c8a6b0f271ebc595478586b630a238cc6850d8b0edc82f46a58d223ba2342c1231671110e0918443180d12ae1bb879288871a9463543e9878606fc255412396c6048c57a42d98dfa3802091c123056634cc5ab83c9220222b43c8835d2795085658483e915bd048e2218883024504f609e813703db04bc07041d7877636c2091c795056634cc1e4812317624404456879119a60faa091c7950792110c1f1860f0af20acc69983dd17624404456879107d60d240eb8b8903da4414881877b0776048c89082d922ad07b63ca844314fe0f243078bb10d1e4404454887f115a1e440eb8b89114a44741dd83e30e761dec10a8ee303d9110e2218d3319e20acc9e5880d21461c6485182b30d0a392c62d4443a80e29ac3ca860f16fa1a4411b844317121e143eb887d042b0d8c1dd857905660f8c3bd91210c8a19943628e47089218940ef821488872df46998785101a110a309c70d0c251e561f182b31a6606a41e387f510324eec3ca88ad0f220fac41f88418fd233c241fc3c703ae2c6a40ccd3321362d5a205c4650556086c20592248feb198458447dd96121a945ab475d91062c2238cce4b18390816630823b0cbd0726307837b0392081213ece45188904d613c823d0dea04d2102c5ed16361d5c5a241c985aa1d74753827d19420e9c5958b09057e1c54143880d20d60fac0e487bb230a2d5c230869d0fc6161445388a90ff61e3c422832b040a09fc977849a84fb067465083a716562c2415f82870e2a162440693c725f20fac453827d0e311d762f68369028e20621bdc5ed0eba1f743fa877f16562c6c1dd8cf10e2a134445387fb0f160dbc1bd82bd073e20642db8837819203a240cc1970a562d121bdc3c3065a48b40928201032e08c428a837a8feb2bd416a8ea70e272cac3bf871507920e9c0ce858909a24be445288a7115a1fcc3fd8791108a0fac092871311a603fc3778cf903211f762f6860f0eba1f7458d87e986c60b1c3f3c14709991f7616a84ef828e0da4106941b031e08a431784ee8ebb1d745844337805202fc19b475d8eba2bd43edccf10fab04cc3e8c80d21461f8c5ab47cd817e06423e2ce4517e91ec6063865f031d1d763ae940715bd1d7657a866181e22d5a1f4cb5706b20fa48b2461585621de43304473a196500c2be84728c1f1d745a7410b86de183c08586148f4b026c2db81968f2b392c5ab475d8eba2d8a3c4c6910b120a5c00b4785a146392c5d8477f91962b7a3aec49f16ad1d6634882b120a910d61cb843484471c740678137027a088a167c20d1a3e0b3c1b487588eb7127c6224759819a032444880288c1f08e430747438f22075e1ac81d688870d64221465f82160444014460f8c1e034a329c391071e0dbc695453f869e14fa2f6c05d14d617b43b885a10a4e298a313c3b114b1017653089b100ba299218cc237055a4fca02eca6b0bda0174904831914b60f249a48a6f14d20c4444990a314ce1614827876721de297a18cd209269229bc5348311051b224c12ed0a30cbd01762f68a6b00ba405452d805d00ee299c5378a590632458202eca590752299c3888a6f22c2224c85490a3079201742c2904f14b61d9c9e38a5f0d121c341ee820d15760a8c05a8a57072e189a078c237055a035e2c4874280bb0f1452b8a59033a16243298237055a035c8b087d11126226c85490a30fba1ffc3ed93c704ba1c3c04880e7016a11e4146805d01e113161a98da7115a1e4445487e1114e1fec38a844306f20ddc6e184c506591d0e34e80bb002d03561d3835901a91cc6850839104a10c7618e84788e5307bc1b590a108961d0c18247198ff648b22d8c3c7033a0afc2d845c9913e068c338873b1b460bcc37a82510722172431586d6853f163c14f4713a5f20afc9f340d581aa22b2388c58b24011bce1b291d08dbb16241e3871506a621b49e380b5114e22b415287fb0f220804724832a83db08d40f64657850e20322b6c56d0cad099e8b280bb0f72099a36ad11120d51ae668d93c68d530d2c52f46a784024ee233bc00b2002401c391900c853708e4107829b21ae024a02dc3bd0cee016a300c23907ba1802351caa706a62ab2330c6ab0d22415232fc7e314cd17b65328a6d093e299a253c4a7072e) (q (ReplayFast.packedGroup 6 0x1ffc8568e1c82f3400c78981771ef505d67bb8f6702d63bca02dc013150d00ee01d93a100b504c6098817903023bf2098cf9502ea3ca202dc03b077a1cec02d8187034604c411c8dcd019e0f8464e85f1054233dc10780928263061c02d813102b200ec10581c91db5085e0508bfe841700ec02d8187041617241058b090d562ce43ac8b62841700ec02d81ef030e1dec33881f184a234bc225823b01420a7a0c3c05b030e26340c3805b007604c40ac81c9877a07bc1b584f7061202840f882c9039107c61b58d2b072242820e4c1c90235061e56f8131030e05649dd8792839338dc37e84f710c2024c16584e5042e4ee20c3c05b0076061c99581c8830f1cec00290db019a061a0e4c13102b24eec2068ade80b7016c0e48e4f0c1d072602d81c90c1e2c6c3b6803b113e309c09881590db2047438c81310076309c82e8b2b0e2a082c7c841c98076016c1de905e80b700ec0e4813102b207c430c8b2b00b64eec12f8b1a80b716f411c83bd1b9a033c1f086a105420a6c02d841883e307240988159154207c41b9877b165608749dd87a8843b00ec11c8dcd220a43fc6c541f180760ef400280c9019a061c300809303e200a20e4cb39163600ec09881c9194208741d38b09048e15dc19786e316562d5c38a860b0fc5091e09881c916120d5c1d38b2b16ba0afc17382870fe108760988357074e07245b18b090562225440690a31b4e2caa0e4cb3902620724a0393b683932c6c58483c902621f446e9413180764e8412385ed231e00ec1238255039217b449492b122be49d40988b450a5616920eac39106c6051c93a81d50d7a087420f41358ce209441b781350665095601d85ed048e072449481df0c323a9c11182550aee2ce4123803b065e1b8c1748b9117622e242c2827c85d32cac58d8589048e00ec19786e304fb0e9c38a90f511424f1a12ac03b0bda072411182470c323a9c49481df16722b7c58d83a70b122cac5ae8715057e1bbc8d493c683932ce40e48b4e848f091c9d0803a848f091c2f68f9b0076091c2f682550ca6427a12ac03b077a091c2f680eb26a20ba401d83bd04ca0dc487c83c10896077c5b18b2b0d4a1c543b188a70f1622943f984eb04aa09f43718e3285d300ec1de826b26a2026c1b88cc104522614074427d8e2a09543778b5c84ab0afc1a782e927be1cd2123c03b25fe183a105c437098d048e0db927508050176211931880772bd412a8159024600ec1dd805d1bb21b8c3378e372616091c6718c7100760174091866f261609540ac824719c60eec6ec86e31c6e082c5958b5d0a364db4446879102661d72105c12300ba4c2c12a8247276e082c21a827c8417048c02e930b04aa05641238ce3276e082a123c12300ba4c2c59c940700ba048c9858255276e0ea4123825506ba2b7c1e483ed101a1b9c5844247848e095657a825500760eec53593f724ea06dc1c7839f0805095602e81232616095459c42f187aa08dc34e80bb0f1a0c74149425582460174985803b077609549dd8dd90dea1bec371866f15be2d5c0788b090fd2030c4208b2b0da21c54312939709a1095601d805d024619bc1dd8dd9261611242778ab1049231ac1788c4b0e2a232c93a81b70016301c20180b523da1a742af80a31e7e095480944ef889200ec0d48a6b04921dfc3ed8b08886b00ec09183bb00ba084e6ec86f50df619bc06184650da218ac0834061a15210d40308bc9042602d409792bb00511126091805d26162ce401d8123077601746ec86f50df6112459587db15be2c2406186dc889300ec5358adf0fd210365848e4516ad017602e8af486f71db49ec405d8076048c02e876d1319017602e8b3885e308dc4418c0680bb0dec0ac805d280e338c44187d516110926a01813f029e0d8c3d8405d967201740ac837a80bb017412493bb1bf109f65be87af1805082e13d847f075210341058bb08493017412493bb16120d7413e424980ba091e3e882ad07520d7444a403b80762bd210ac0c9281907b6166810d272500ee01d8123231e2c6c59c81ed042a3a9c01d8713161108563ed81ed83da00ec09184ef161107b6a038b390cc22b7a01dc123048e3a8c0f68b73042a2f5c5e6930b0bda00ec4aa41ed8492048c123930b076e1db47518b1b079e17b41d6906d0e2a2c2411b81ed15bd097e4aa8ade84930854595424795ea2c6c59c8247042a2cac671875d075a195c0994247967208549dd8ce306e63f5c1238cb3235a0eb459582bf0ffe0bc2123c2490496091c79d8feb04be3f02206cc03127e316a10ac123081a08542248d0b277511262248b38890b0f542ef4449842a342c10a8aa104f9095e048848504ad09f61068d3304d22b7a10ac215280e4eea0a4c3df029e05240da42159672501c584821504fa2e2210ac215089112163cd84848aa70f64760412382462d8a0f6c2bf033a1fbc2a941238d0a048c1db935103d9090e051809d0a79048e0f68685076e048c1b88edf07f20f041218bc116e6162485d88ab0f722fd405d81b10cb704940cb852b0ff9090e1db8b091dbe0abc11b878915bd07b634281ed1ab207b43429313024600ec34281ed06d6090c5358b2b06aa1c5458482af0d2217062e0904a84871a1499581ed8cba220c1214149829207b2121c6850246090c5468bcd178200ec1ed83d30d8a2f5c15f834d0b1e) (ReplayFast.packedGroup 6 0x172a1a1cb5922ca02ec85485cb101a159417f8b5f06862bda1c8c061094213c427b8105013e12841c88b5489e3018427884a109ef205c04f866889e312841c88b5507e30b645a043918aca079a1c7cadb15c615fc61f4333802e086657080e589422b6a042c3c51be20fc41ae8a7080c32bec042801700c203941d98569159e08641328afd27520c7645290ad0e510866567836d076615a418e811515ca1d3c84f8afd071e4ea4183821911490c763a78b0715ca11ec57e431b8a4a4332179c5912665093e295819881cb005c072824e858307bc2ae424f80c215a40a98afe80c302140308b0d06f6177a030c01700c2039656781c315fd0186042806101ca2c32030c017159e2c3404289cd013e075c2c185952812213c1dd927515fa0b1c1b1839f00c20c720ebc565160d048e2c881d681cb027c28b8b0681a7075463080d281134c2c0824085810a2bea030c3d500c1021600b8123010a296c383810526162b3c1998b0d07ae0b1c1af82c10c11021600b812314b61c1c18d8591159e02143b985bb0665021628e8105010a0d0c33d90e706624d4c179839105fa13c419940858e7613dc71b86450cca0ccc004824f0112021407244f78a3a0ccc1eb82c706be13c62c18b070582179a199c7af15f90c6e0828a5b0cf22b3c2d6831b0c12213c215831b0a3a15a40158a0a86374c2c50c4123802e27340828aff0b224eec091831b04aa2a6218dc4f1159d048e2c893bb06362bfc9d0866f1c6e0f24091833314e62a542b2915d0b96125454943338cde38dc5728b0707520cca18dc59109ee1df49dd8aff14b60c6c278c583078e13c4586431b97020d747f8831b09e20f0c1b08b7889ef04142c893bb09ee029433d8d2e89ef164414d84f68bbf2c2c2508b0489ef13dc57f45c995ca0acc58544f78246172427b85830bce21643c88ae519462c2a2e4cb7f09422dea2dec575084612bc70093e9085e1bdc17cc0af05f116d62b48d8e824714742da40178246005c6ac8afa802f048c00b8afe824716f43c081228b7b16f409183db0b1e04140dc8d7f02961722091c123002e2c422dec123139d13260fb926885532acc55789111509048e00b84c90b7a36cc93a8383024614ac00882a90b9304bc07545bd8992005c6d989d284bf1f8c12f455f864e2cda264c0170abe356426445a5a3f62bda264ca61020a164426483bb053647e420a8dd90dc62cd43f188a70f1615e43d144c9820a164459e8777082a132457585a5166e2cd43f188a5215a0fdc3718e011661169628e85810b661e8a2afc0170abd15e61aa936c8abf35644e9447393c2272c4ea83b107ee478c3718e0113b5112681e8b2684bf36145ac4017802e2bec12f801705772c5c2508b1c84bf005c12f855f162e112458b93a115ce1a741568237057611cc587455f802e097c08283c5162e157c3378a5d038a11fc34e8ae708ee02942b28b1919ba2c4a2afc57f078a297458f81c509e1112624e8b1481db029433992ab0ab9005e12f801701da0c763698b0281db03b41248afd160a0f8c2c8831d161a0eec14d8b070a2e131c25086e31bb22c2a18ed3b1114a42b41d5848d123e18ec58386e30c8a144458040ed863a296c0e283e30b220a6c583856501da0ea4572844903ad0c7652d81c5063913de61184a1183513be1938b00802f005c12f4129898604a2275cb5f09422d52272c51d23b90b5e5a9849d16b504de1f1835d0d45005e00b8249026e0b5a263c3530e051036577849d15e10fbe592849d164d0b5e1c1840d0a5610d457882bb164d04de00b836f026e03a2144c2ad05ad005e08283ef07c6164400b877b10920a242728436802f041400b844907dd005e08283ef0cde38dc2c084e514b2299c156823705761a7400b84c714bd13962c0844b838a112c2b28af308fe2d52225c1c5078a120423b83a90d3a2bc21f7c10508960fbc05284e514de29b42c08881114a42b431d86451a5d139622583c5038a160412884f110590fbe21b8cdb07e607141f7444b87c616443bb844b020a13261dc823d8ce64d949a386d7047a4912263c0b50291112e66d844b07de0ab457c866d265d112e0e2940714b20aec52f43ef8b020f141f7880d21461f8c12843f3855a0fca224c671014a34ba12cc3a9055a096221bca67094229b221ac49d167d10361dc812327ee02840fd890682130ee41f185910ce64d1c11e840d0d5e1844084440d8eee4d9209bc0c70196197c075812f026e063a1c1c123022205040c8425f84be2732199c56501d90c7612a8b0c84bf097c4e7427d8ad22c7a12fc25f063a09f44ec84a113aa1d5c4ef427d863a276413e89ca86131be41e283330b020c242ca82ad109e223c4ff43338a2e027c197431d80420f8c927831c85d30f14174432f949611fc500431d878a0f8c37c831d05d30ba415689ca85d31604174431d8b22191c14d810486131be43c183a913950ba63c184c9075226d2173c7571681075e2bc867b03ad0a6e1dd86fd1ca62122143c57f09e1097e12f82870042272a143c9d907c6493c13ec237055a15fc34e82bb002e469c4e8425f93c21be40a942558ad2054a128ca6709e22d6a123ccdb24be1e0a107c20d1f364d441c4820e843b14943a6420f86e20f6408c85eb0545082e1e89382830f0afc1d6880f030e1fcc87a41c98aea0e0a0c3c80d101e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec5ad810507e2160c0ea821684a3147407141fd8b060f440d787b91156097a031c105010a018400b802100c64c2c03e81c1136a271c1d889c101da4cac4dd41f39c8a2d6a031c02100c607044e289b5055e08dc06b89c080c707cc2c880db0ee6192c0318f5083e704140f982d910b507ce0ea81f31c8a208428c8a4a80c702ec03141f387a2265c05d8063193504260428061002e04240fe821f03e5093e12387fc843f1ff41b6824683e72b6410c930b15c6008410f81f315b507f60fe836d15ae091e295824f01d603a411dc17f032d085e2ca884f2146097a0fecad903fa085c28b89f3043f1cbc4f64217842e4c2c12180210b02278c2ca83b110a211d485689f325ee12bc292811508c5085e9858ae283fb2b640fe872f10b507f625b865903ce2b82084c08500c2005c10c8109042e04149858ae3265607f210bc1050a2a48dc2de828283fb04140fe8a570b022b4c2d786e3041338043fe41fd94ae160456e85b315a507ee9958b948213086433381052616090c2c0810883e71f8c45290ad13c637744f9413594e22a0c26c8a7c8213096c2ca4085821207ec0308085020a0ccc104813503fa127417340d386c60b1c1dc927503de07cc1cf80d283fb070c2b3849d03fa054c5fc41fd8ada0b5a09ac1350386159c24e84f703f9082608481fb00c202141998217041208ec08283d1038614e410f90a9048d087e08a880d07da0d240f7883904f207cc69886630c56087a123c105038645943ab8c74847b44a4314423b8a72070c03083d10b0608ec8549165169508ee40682ff08de2fc2104c20900c1085e082809f04134a340e182091c8a17f2104c1c307a2265c05d8b4a83f70214243416d893a2cca084c085002e07ec042801700c20ccc0b68209021248e40a9420995c6042608481fb8af6494a084c105013e042490a849d0ea10426082809f0b9a16042ca884f10b2428c3c88135021105b600b8ad481db06743f188a5115222ac3f087b905e1038e7228ac6810b021400b80e30386164491e93bb03f62cc2071c0ed010a0ccc030859101c61ddc10b816d048e082408a852519150826104823a842f0ee411e802082db0f442c1816d03fa085c8b28250848f0f4413382470a2a0b042578575022a1cbc27386e305d231fc6e482ad17c90ba68b287b5215242b44068d3f05fe2fa2160c2c122ca205a160ccdb07a2160c854880d05fe11bc28b8bfa84cf06742b48b5b165e099c57c424799b6172c38580bb055a2bc211dc3d10b06497c12385cb0b2a0ab405d885117f232bc5f94217a152203417f866c82db160c2b48a6f16b60bdc57c40e38b220a6c0b681d501c60826722881683ab15947228b5481c7172c05a81d503fa029407141d580420c220b6c5910536160c0b693a1041207540fe42098aca112c53441fd8b06172c2ca80bb10b21e4417f8af082db00840b681d58d9e03c4303416d85d2159419740ed810a0ccc03082c101da05b43978b3082db018417c8e45041103b62c88777063e49d40b6823b077219cc9a380a5042e03b420f936503fa075493885c48477160c722823a82db0bf4639851702d90c7e17e8c730b221ddc1e8858323f2179c4cb884f0176428c11d90b90d124d92160c3d10b220a6c17e85650a2e0b0217ece4518d10be63e983d10583265c05d8b34850f1474530423b98de31a426d8bde82db0f440b640858666018400b808481db03b4010410985fe1f8c5b740858b22021456a810927762b8c121823b095e045429292850dc6079469f423b95ba07941884109821212bc56a808504760454292872f250a1b8c14382c100410a1e1e28287055a2daa143c603174d090e2b48ae2847715d42578ad5010a08ec28a8283085e380421186f727d20be211dc23b05820f1412182ad071d090e5388b75050e2dba11dc3c5004248bc1c741098486021456a82fd0476042414482ff101e42b423f88308513145c5b8423ba4ea0d0c14483b90ce64d1c2ae80ed263208ec8a9861b0b890a261a185d306860f142bf8baf16de0a245da42fd804248bc17e921a8487021456a82432742008217ec80f215a1a32121d23706860f141218bb914fa0a1c5d74243878a090c2ca857f14f60b745da424390a22164856879106220bfc5ba41fba4ea03ac1b78242810b16441dd866f1bb238dc37184a5010a48f49dd8add0aca145c2638adb15a61f8c1b188a50ffa20f429584ca810b12943378e37010a12dc1dd8dd90cde38dc2da85810bd64d1c2ae80ed04760c040fd82fd0a560c7a2f5c5d30a2e2dc423f8bae8ba70f148ae84ed0d3a0ab45b745b5878a0084917858125ce13b63a98782810b12943378e37246e021425bc56515b9021604293a1096e21643c882ff15990216010922f09da0212252c3bb1bb21b8c3378e37173616042e9856507a612943b385b508aa2294453923d107a1e2c5cb852b09960d241b1936d171d132e93a8199032e03fc08881450b6e132c09784670826445a2daca750fda11da252c69d17310e462528b50868715a42b28bb88667005c199841503862b8420a81c301c90cce0308333068610541c885ad84aa2d9a1c8c391056212841e885150b0609445ad88170ad23724257811508c604a21c8c2b1094216d45ad43438666018420a8391068613c628e851714da027c5af434396b20d0c05d8b510ace) (ReplayFast.packedGroup 6 0x1361f093f7002b041400a82d5007a01340108014809b08e4015c0a521bd009e8ae8399132e34643d94015820a009c0158015009a14542de8a62809b139400ac0150b22009c0268063005602bc3bb82d5043e402c01e809d0a46160c2ca884f21520f548ae83991c762f24344870d024a02d415592251ffe1264563932f155902be00a8591004e0134031802b015e087c1af82d5007a160c25440af8b22018c10f809da812297a00ac0150056295a031d30b05350136015804d013a005416a803d026a160c2ca8851215a018c154809d0b06165442783d519b60ffc38f83491ce6297a04ec5690aca2b22031c04d0056087c00a8a570b06165442790a3215238ec5e484d1217204943868917092a0422026c02705aa084c01e402b8a3a018c04e804d265e1ebc16a803d16420f7457582d5005600f204ec0630f5e0274031804d004e0b5401e8591020e06f414d80af2016148c96341bd8aca1ebc0ddc44d1651041e3d783d50b06265c8ae8481016a1a2466d83a908ca19bc57482a50436041a04ec04d0b22027414d8b3c813b018c1ea804d004e0b5401e8b3d0f8219bc3d9915d07320494344870d08ca2c84140810680c7018c026809c821f147c569409d802a4cbc56a4063809a005404e859105362e7c1218062813b12dc56a8063879216043a98480805715a42c18595109e428c268870f10a242b401583b125ee0ce437486490139013628e932b05aa00f41ec804d00c6160c2b48595109e428c26890b910a242b4015870f164e2ba434a83b107ee1ba404ed0a3215206741ea90c11c7642e42688235024e18140e981bd0ffd018e995804d0ad2005447f8ad2809b4cac026802726161ebc597404d804e4c2c00a82430a3a50240fd4027820a0274013806304a218e416a803d011e3c5c43c804d021e3e040bb8a6280c7094404e8591004e0b5401e86db095e12d48058dbb1b7a11ac78b80e9019a03ac097927b09ea13e423e8fff00c63fe204ec02705aa00f408b809d0a2a06ec1338606837712c441a409d85aa00f4013811704a203a404e83dd041a0534245409d9e2e402c00a82d5007a148c04e81bb08a611447fc8fff00661f242d4901b053a3f520ddd011059236ec6de812527fa06ec116823305320a5417741bb85f60c047f8872b203d0276120809d07aa1eca04ec581037616542508108811f08fc0648467013a023a08bc0e901d60334097404d825e00a421881170099099e25085e28483159427541bba8122e4a013c1bb096a0b5412082670a2a12bc42d84231ff209dc0138fca84cf09040dd900b0a46216a120c24103771644127877b05aa00f4323900b03760f74106851f09f6122a0ddc4e5037509062c8824f015f0a6c3bb407f876601fc12080af018a0a8415386a108321bfc0fb8e6e818b0e5c26480c484830ecc3659067054a0e5c1208617253600da109c3bb0425096e1b08e9084a31644127877a802b0054127c2d5262600f20ddc5810df2165408484a113bd042642790a3105e15940844095877619bc6ec86fb0dea030c23282a50da2185c04a4015802a029e16a88830079005616a803d020a175c1338283002a145412784e4802b164416a803d0b1e0f8485885d7280e06ec0688015043e1ddc30e800b138e054c0534015820a0b5401e8591077619bc14d8dd90df61bd40618465012a094400a8639084e4fa200ac591020a19bc16a803d05360eec6ec86fb0dea030c232809504a217ec3a086b1002a11ac13d9003200a096c31b865510de21dc34f848f1ff611144de42839042099e95b851d0b220b5401e810504ce175c2c783e1037200843bb900b09f23ffc1418575022e10c429191270dc61bfc37b80c32036160416085690b2a214485692f7123e2baa160c48f18fd0a0e082925f0b02165442890ad004211ca133c2d5007a163c1f090b101a206eca0385d70a3a04141dd8dd905aa00f437d86f50186119404a85fb0dc6164414d866f0e821ac400a846b04f6094480190050c6e096c32a886f10ee1a7c2478ffb088a28c42638a2684b7176c2ee8ff322a63f0a128cdad0a69093e2578e2c843f15a4537408589422d6a031c057062900f6042806308d6159c01e84c3043e160c1bd874f049e1274224831d16b5093e24e8b5b15e2160c8b088932146112210fc0170af5085e24e8109964e205ca0440e395d2357c57940d7959a2b8c56e847b15a5018e0428061002e0424031836d01c6035c10b874f164a4ea445587b91696196c105421786da093c98583b30042272c4f083b113b203b42ea40d7843e00844ef89cb055e08dc06b89d881c7021403180610212038c10b836d06f60f44123831b24be03a405a8811132d085e03e810881c70214031810900c20bcc07181fd9c8a2d62071c09f03aa079c40b84a109e1018e0848085002e018c07181c1020a07f4985932b14de297c2b493a9114a42b410b8a690ffa12bc2118523064e09dc2ae8626842f234424686450e62189a0fec1c1103e07ce2508a6681c701840428109020a07f4985825107a2160c0f980e30ad2265c2ca80bb04b6213a0f9c3d10b0607cc2b489970b2a00ac05d8217109d096e851842b0aa9085e2158b2683fb01840fe821704a3391433442178ad20f442c189970b2a02ec42790a30856155401590bb18b907f60fe80bb042e13dc128421783fa)) (q (ReplayFast.packedGroup 6 0x163c0a0850b0aea0c3403380d9084632ea059c525095e163c0a0850b07c202cc186806701a204f2045c58f0282488c29284af0a16068c39d857709fa04fc6df81ed061a019c0458336827f163c0a0922303461494257850b0aee1cec27e861f0e36171c234808b036d007e298801e827b02fc708410f801e041e0db80cb018e02fc0834109824a03f2083c1410a4a064207ec34f057e135a048c8c51149003e007809101fa1e044e9409191960f2404841039396276423f89cc81fb03f4007c8cb160e2bcc0078b5508fe1e0459b40fd8f02220c2b2800f01fa2bfc59a869d04a6115207ed3f70782220c048c017001e0e9c2c08565007f0d643fc400f807e003c41d403f8f02501c0078883007a00fc1f7840d0ed20242064c49d15dd02461d680c9093a2cd45828091164d03261d68b0316662c94048c2ad0696225201fcb15093a2c5a007c00f13b61e0401f40798b9e278201fc00f007e145c9fb8385280e00f44e789d100f207444f040799bb21b8c2ab403f91960322007c781001e04f400b803f166e2cf459a854315fd00fea03800f027a005c01f80790fc62d545ad8af1164e0ab48d24079915a02443c88af300f22ca2048c8a5115a42b43c8933715f22cbc03cc34b026500fe00b8b0d160e4cdc44990a30211003e09e803d001e432ca01814f027e153c2a880b5007e19bc2a29281025e1e6c16680fd06d2433c9218232807f10541e4804d11521f842ef807907e600fa03ccb5900de2bc201fc69d09421692007c581027a005c0d481590192041c59b8aeb11e22cd40e38b2115fe08dc3f1869d0f761efc1e788a511521e6425d87e10f1e15040cf81a101d203ac05a80910526126c1018079166210f4007863308b207840818413007d041e09e80c90cde03a405a80cb020e043c57982ad160d043e1f38017074e050c1568ae915e20afc3f188a50fe6043c5764143802e0e9c57e82bf021222943f98b01021f18cc36885bf03be1bbc1724109a7622bf2083c3c90b02005c083810915d2124c5934109874e0d2c32b83ea820f005c1d38afd06961da41f540c9882a005c1e4804d115a1e4406483f30b9103261d390f2809b097c1688b04807b093c01e80c9249e013201ec2d5019200f4127804d0b22220c9dd40e382520e42064c2d501c6005c44180c881c70b5401e836f020e0664064887901c5041e29587fd0099038e41b865e8193013416a824f247a232c00b40c58ee63e6a057c2d50079027682f8b2c80ff417c574406385fe204c12c404d85aa00f403f8063009a027456683a9015e090c0a98ae2815f005425e815115a5027603f8015009a4fd456a407f80fe02740618014813b031404e80af04aa0ea40a88b2e813b031404e801500c60324084815315f103264248e37097a1b2436e8ae8818b0054031807f27ea160c08a836f01862bac59083cd0a4a027c0ca8b3d024a06b43da8b31215a38548b08b3281870dbc163820d1a3e050c8d980290192262204ec01506de018c2c181150a4a027c0ca8125013a0f1c66d909721522034061934308de2d9a061d0a919b611bc57c409d802a4fd4031809f095e149408a87d3013a2cf41d880c3250a1042061c6e30e8e1084449409d97c2128c5ed8e1517b901fe03f80af00c60274854880d24fe00543f480c30ad22092061c063015e01fc04e90a9109e160c2ca8cdb0509027600a836f022a425c0928525032501fe00a806300fe44f4518407f802a1fa403184af0a4a038c1b780af022a0ecc1ec92dd013a158c2b4926709ce2cbc38a86f710da02d403f409d8766018c25780150a4a041c071836f022a02741d880c511264bdc3a486e30c8a34c418384e9250a07dc165914b01862f3a04ec0150fd2018c292836f015e045408787b911560272062c01506de018c08a80c4821f24d40c940c587b20ecc85190a9218223e410880c4820f02bc0848583020e165400a836f00c604543f4851513f61c5490581250329041e00a87e9277e27ea071c063002a44f442d40c5818a1bdc14840af802a027c03140959bfe213a031c04d00c6025425b8015051250243f48b68812b018c09a806315e6159400a83d50732184c0714063815e013404a84b7020e4b9c026801500c62b541d485f902a21c340874107809a025425b8ae1020e2b5415992e7009a074a04ac1bd03f60ea404a8517037502560de81fb075202540ddc151037502560de81fb078e0ea42c180af0aca179c2e583ff109e02d41a480950e3e39cc10b8b2483f702bc00a80630f8207ea031c3bb06da018a0dec213078e00540de8b5f2686203485193b109a2184c59442138426041c59b42138aca00549fa81fb802a094c1ea839928121ecc3868b21024a384a0dec5650a2e0f1c1d485830b2a1c2c2e583ff0f66216415980b5069204943c88e911cce2cb2057c0af24be00540de93f502a62baa0decaf9015f013405781bc83a716041e484ec815f074c92f801503f64fd41d88583015e11d459b40af8b06165442890ad07621d2497b884f215206741e3870b0b96156484b824b016a04943ff825b062602ba0fdc5830b2a21643c8884f215200549fa8b3d0752172c84b80b5024a096c7338b2e83a7497c00a882b27ea054c12941bd95c6136456e41358a2e2bca084c56915f1041e9fa8014815f1bac594409da76228ba031c76d25b9) (q (ReplayFast.packedGroup 6 0x4c6c887803e800711ac00140c5903e2b8205fc16702e902a60e1871e80b30e9c02c408982b2022204ec1c1124102660ac8104812f1624142407f855a02a2025c2ad040d000e00782230352029400f8741048a05642c887790d56012c59d81c7166a2bfc3de86930f423d1c04c8003012d012e00f800f0022088c1d785690dda1d1c44990a30099007e0078591003e00fc0258e5516662d441118b031b0a003c11180d51605012e0078043167a070c5718223161a2d9c59e85910c29010e981800e807f0044025401f801e0b54008925302462cf40e18ae28023088c00b400f801e2bc400780c900fe003c4e5801115d9004e07e8ae8802303a40758083017d003e021883b00fe004c008809d076214c42b483271126428c021803f003e19ac3a0800f007a273c03c84d106ce0f5c3868e01028e44941a0409d813a010c41d409d8086004401f930b13c1010e03f80130a6204f401f4011807e1644062801113be0044459401393aa00fc009807f007a3e6c1b8876d16262d240e88b230a4a4982009c03f0b220314008c03f06e201fc01e83b70aee417c8df80110f36149425781991ade138a007c07f001e14c4009803f007a0dc431982330f36117a007c00f15ad004e00789c9001e2b8401f807f007a16447cd8371002614c40cc81130ee61b7c1db857707ae0f640218010802700fc1b88f9b00fe003c01e85910ee61b7c1db83d707b2004400980d6802308cc114861722720074008806900ca036407086350cea4bd2021cd6f18621d7a009c3b70cea07fc00980110086135203fc09d15e601fc0d0809d007e00f45738af9266e224c85193a909a22ba4386836707ae09940a38eaa80ff02740db803f076e00fc04e81350dde155c03f41b7807a2b9a0d0c00f013a2b320c6cc8f221e310a04ec09d13b60684295818d007a027401f89cf00f20d9c930418d813a06dc28b818c836f02744ef809d1165068604e89d4831b00f401f89cf0eda0edc3cf85571d7227420b6c13b028e0b4a04ec03f013a145409ec0e901d60dc409e414f81d603a409ec23b0331035e2518ba0813b00fc04e837101ae04f40a383d720be332c1c383410e1a053c0c68b48829f00fc1b8813d07ae051c82f838706821c341d280d7013a068209ec09d007e035c0b6813d075a160c1b8925f001e1bb43a38893113a42a4405859501d202d432d847881af00fc1b8809d029e003c01e80d7028e0f5c82f820f070e0d0438681f5159e224c2c0872081af003c06b418d831a31420d0c03d163e063e58c818d23c505b604e803d163e0ec458c848d161d053e04e803f02871644062413d96c21674597409d807e463c01f83b7028604f401f8b5f0dde155c04e413d827a050c01f83b7029e05b482f8b2882db0eb42c1819d057e20249a88b06829f00fc1db905f0dde155c244413d801e00fc1db813d096e0d9c0a391bf19962b3c57087fd03cd04f601e800f027a05b40a78bb682db1674569413d827a2e2a0a7c4a1175d050e01e82ba827b12845c241398d22110a081c147219d03b62c0880280b30f0c982403f80b200fc4e940d9832e063c2988120807f016459a805902da0364007805915aa00fc05a80ed007a2c4457583ad16622f24854884f0f6a42b41ea858302061f4c59e8997266e14542af41038342231c59b40ed80b200fc0078ad501b22cec05a90a71669036602c8aeb02062bfc11b800f15aa0f4459a80d9007a2c441d6803f016a1f8c34e80ed11522c843f08369052603ac10080a3046208a431781fe8207036401e80590b262cc408b8b111a3e2c849d881d1069e229c59e878b017a4db43778b3681b3016420a40b3827207b202cc059007e02cc0e18583016a0f1c0d790a9101a00f406c849d0fc9036601e8e8d162902ce007814f00b300fc05a800f007a016491e80b30b060f1c0d790a9101a03641d4893b06b2273a059c1b700b300fc08180590b0602d41e381af21522034059813d15ca3914578413d85fe41ac03040b38b0602d41e381af2152203401e80b301b33a3457340b38b060f1c0d790a9101a00f47468583078e06bc854880d07521ee445580d9011f42e434481f880b3040c0078acd0286003c01e8ad1011e02cc02c41038b02003c0e18adb027a070c01e800f00961644728803f016a0c6456785930ffa040c57181d117de2b4a081c117038619bc0d08add189a1c3438a8ad3027614ac9f083dd059a0d1c2879281053a113c368403f81d220ec07489d301d2272c074800f247a06dc1d48581007a1be408189cf007e276c36a815306b241ac29284af13a2278486e880d0d02051c344840f0a06102a01fc03d139e1be41e383a9007d06de00789c8835b42a485183a0834314c4211862d0aea19bc1818510833f39145a0419580c2391458b4193a4ce054c5a9414f8af62b620a1cacf08fe2b6a047c00f011e2b5c05fc525017d00960d38024827f24ac5b340bf8846385422b8447017d04f60e1800f15c200f402585911ca22b6c1e491010e8622b2087c3c70b061e7206cce67161d02ce00792e6811742a48518bc9217212545aa4059801e12dc1d38581100d012e58881c315a100962ba856108ce0722007c7810166003c087808b24ce00f4012858f0282488c386874500964b7c45290ad0e9214b402c408b801e022c059c00f021e06dc0598525095e) (ReplayFast.packedGroup 6 0x87c2028a6e804f018c030804b06fa02e400885910eee342c805820d0a462b5c1ea80270fa60d5c1344063809602e4001821f01b9018602585810172000c92f809500c21652025c0b900560044025930b00c6025c10c40638116012e05c80111a16012c08780b9005600440318091074e176440690a3011e02f456b4091805600442c08ad501c2121442740638172164408780110056026c3bd820d1fc610541d3835704d21024566404b821e004405c802b0136012c04888830b02004425b8add159a165408083ad06b61bbc42887f300c50246025808b9d320042025c0b90022342c087804b096e025456a404b8b02012c1d385d90122022c406404b80962cda087c0110172000c0878a691a16295c0918135800600ac533801101362964094c16514da02f453141239d322982087c0b90006159404a86c514c102e605c85690b02101205cc9e1017206aa076c5911d9902e605c80e5876e3af400840dd812a298205cc6f9012a274a030c06114c102de1ab86a880c710fc031409587920e9c00885f901da457438683490d124dfa048c3d50022159428c867f012a0ffa044c7f30099018e1b28d12809b38547628e0080970f540088565041a009a008c04d0122012c008801702322c32026c04d0122022402585de809b024404c804b0022005c2c08063074e0d5c1e485d9101e2054856880b0cfe2c1c0268b0d0ad2156428a84ee809b012c0488011002e018c2ec8581102a202c33f8b07101a428c02680b701310246025800f14b5018e0258afe80c321643c885d9166e077459e404b80c2026400880170122012c044871d0132160437c80630172165428a89d90fc6229485689d501ca278205cc84f214602e2025c09100c21604008801700960e9c1ab90dd0d3a0544411404b8096037404c85810a3a03862ca87d3017a2cc2025c58101ba19fc59b804b16a90376427885921461e443f185d9166902e63f189d88123018435580910a3a02e45ac869d200a148c5a340b98d22043a048c0610b02097c455880b0cfe13aa031c9e103ba276a030c011002e003c03080910fc6501c2aa406180c200440078063001e10da03fc4a1027901f62b483af0dda0a343a340639d4629ba030c011002e01840078581074e299c34e81ce80c32984007c00f007f000c010401180222b3c00880af15a2018408c803e80c300440578ad1007e1604008806115aa0e9c1ab90dd0d3a2b6a030c01100fa000c091821880971a74115403f802201f40018a56802301f4008804b007e0374030404b8096004403e802b00c62c3403f80b7817a2c0203fc0110bbd018e0eb83d500c2160c5868b07160a04d42508aff01122c2a025c011007e01f2008ce45002201f4057813f01c22c5a008c07d000602bc722812914ce2d6c0158e450b060674985866f27422c5c4808b3515e20e9c1ab801121ba01fc02580b9016e1a6c34b82c303c6095c03141299c8a01f4094813d0d5607f4348851d021f043c63d413f9c8a04f2094ce45027a07540fe812916a904f60018a66826b0e9c2f041298a32079a091cae30112295a03ec07d139104662b485810981043e291900481cb0ebc1934071856201c2071ca5d03822b42070cadb01bb17d430440d987b620a206bca6115aa2c840c18b3680db01b453740d5846e1e3204dc0a50cf60ef48764097819e0522042c0030b224eec1278ad080db0704571405d814a0bb2021c0af14b900fe0018a5a8057000c08240118b060f1c1ac81c32451000e015800f01d6029400880031ab62cca001c00f000600fc07580a504462b6407480b503862fbc436871516490046015800f000600fc07580a51696026c0748b030fc622948568011130a037c0338042802303ac04d80a1014a03a400880cb01ba314402e8b53169a3a8c28b86ef1666131ca038b24808718cc11692d725a500ae021802b001e356c20b40438056010c0078003007e03ac04d80e9130a046420b402b8086003c07580a101d202d4015807300da127493a8b1680db010c2c0856701d202d41d3849d15b60f240e185cb012e06ba015c3e30b020f242bd81c3035e42a4057880d1d1a00aa021c00f0086330420b405d8a621f32021c00f000600fc07580a101d2100c111859107c618cc0c294070a5649c4345403f801e4e8421a8b408057003c01f8011032a2b42001c02b0286000a015c00f0006038c052867b06e24bea002c6e30dde1d7c2bb8b3680071054015800500062b84021813e8007010c002800f04462c2c00185910ef22d6435581b2808700140218390800b00ac001806d00ba15a40428003005601b402e83a7001e00142b385830b224bfc06a4005801e08e419885670b062d2c11c8331074e429c34780b521ba00141a58b2480bb0174071800f078e160c05284a116b6098c3a5405d801e038c1d3867b021e128440b805d18f503562418b0280db000c06a80d7094201b458240d7894612840218b4a81ab003c11180e4805700ac00185ad163a003c1c883b9014a19ec87680ae8057128c0cd80d5005602ba036c06d16b500ae001800f047200ac0c940d5801e04a4052867b094234bc58b40c9887a4a62001c00301c5009624f8b04803f00940e44003882a1644235801f0e821de400181c315c22b6c1e49101114a42b406486ab0eb22b3a064c3ab0ad21d24322800f014a)))) (q (q (ReplayFast.packedGroup 6 0x48c573811d1f99048e091871515d206fc386835d021e2bdc356851f15c9048e05983c7037e0d748718af90ae6146c2c48c4d27d61b8c3068ae68233048c57980e115d606fc1e380b306ba046466d895307d904660ac80b30ed60462091c0e115d606fc1e380b30b160d74871831715f1046652c810f81c22bac0df83c70166162c7b2920115e60b7457c40e181661dc47b280b30ee20384084ca5912822bb2070c0b30ee205640848af90b120382084c711016503865798a590e821bac99a8ae90b762b9c08e868727dd037637686eb179502de41387cb01ba02dc32780e0800f04240d2838b034601cc066800720be01040978dd101fa45dc69c8ca502ba35aa084c37107b20e2c1fc41059f123f6c0b78f1e80771b0435d86c320f1000e001803a81fb000c2f640ed80060cf2073c0031345039600191ac81c7000c74440e18006294a06ec0031489035e0018c4e819f000c5d240c980062b7a062c00318c502f60018a6a8173000c55c40b78006280a059c00315e902be0018b448153000c5a740a780062d7204ec00313b9026e0018b568133000c51f4097800630e204ac717221102460df8ad2811302247bc86c31ee1022e510808a811f2cec0df8ae081170ae47d040899e6e3dc47b684bf1ef1021659e81bf15c501fe11c912f21d901f645587b911521e3c2c380bb0d3a082c064849a80f3179495140378e7a1cfc01b406d83de0ee486f820525d1018e0018b2a80c3000c5b2405d80062d8a02cc003161101360018b0916562d9429f8b1a8097000c59c4043893e2bc201fc0b3022d00f65a187fd21c500ae9d08cc6804f000c58d40219a22203200bc5891779005600a8b870dd62e3200ac6ed0f59004e00983f505ea418c393908080271b8c42a82f520e61cb4832401187860ebc1f584710a76061a007c20d1d29001615884c48007004400181c3038a003c0098a571106296c002825d101900160088003038a003c0e18a570026220c52d80a714ba501c05b8a5f005604cc02c8a59056200145364013801e0044a0b8002800b029433982b501ce3bb4063829e80070044001800f0026005400280170042220c07140218056017401e4017802a00144418011002e07042c08015000a00ac0e88c5115a6224c8518117029a072a00bc005002a220c52b83d50b0200540e88c5114be224c851876521721c3434481cc800b00541ec80110b224afc0d18005139e00f411c90fb2702144c4008104800b004495f82d50009005600880150382008401380170109009e013803f280e074457e403f83a2314444990a30fc6208a013c011002a1c1c00881c103ca3142010c011015e4afc002c741280e001200aca5b00fa010a009c00f0022164492793bb0026220c57f401380061d0400780110b224eec92780a716220df40158a61280e2c841a682bf05c62cdc59a87e3114a1fcc0268b30800b01e44e740038022000c4f080151679000e009800326161db404c802b1f3626c2001c013002216444e9800300560a1c9dd866f014e501c2c78b111642155c07e8005024a0e140dc40138026278459e8011002b000c03680a7163e501c06c8109165d004e20a92b70026220c015809b007a00441db8003018a038c82f802103e5004e3628015002e004c0138b2c80271b1400a801700262bf4013c10901b1004e0138d8511521f844a780d9016a04940378012804f4e8401540158d8a000c057802b0022038c00a802183822b4c00881c10a3a155c37186ef04122b7200ac003002201fc062400d84720ee415b800d04dd0046008803d007e0052008c02700220084025888315a1012e010801100c6009c0158b1700c22c7c13e800314ba239c0258b1101122b9c1d883d5033a160428e860908ee11d41cc87b3132e0ce442786990d2a1c3c09384970ca2133c2568804811302940c5404b80420184025406380420aea030c021004e000c52e802b0022026c5738061163a4c2c588835d07522c5c42b8151101a06b45878d0b15a10186010819a809709f40a98b1e804f273c010c04b0042009c030851d000600ac1d7856900220224533910f1a16224c0d68a5680c3000c28e8a6e8043009c28e80270042000c0158011013619b41d6806101123a640454021801e009c0318021107619b41d6851d0113139452f82bf27620d3c452808914c5018e0728061804e012c0308003050e1474008802b0136000c336812914cd018600184e48097003c013851d1361009e025802701720044030808b1106018a030c02b00220184985888304310186045801100c20afc1a6808f07c2033c0da812509ad023e008802b01362b3456a83ad02a101860308565011600ac5908b29079217644068b272146440459680bd1645018604585810b2a21643c885d911fe2c82025c0270172012c03087af02322cba030c3d50b06000c0088a5f043e29bc2ca915d132e0ebc42780a90d1202d41908a61046a419a025c0b90056009c025806126161ebc38440618172009c02580b9000606a42c180270056076c0768061101a213c2ec80e101ad018685481ad013a2c9a025c02b0022026c0018a5f14b20eb4025855314c1012e00180110056026c52c83ad0b0602a409a85e714d1009e05c804b004e0182045c0030022220c52b40618b0200ac001801100c2025c031c11915c5009e045802680c3) (q (ReplayFast.packedGroup 6 0xb43c38573243a1b444ef882700760412067c33500d202e42eb9138818b146c51b40c1884e15c423e81e9253a0302037c335044a014422e809909fe141422f806f08fa03ac04e40998346484c3e7406f813a03ac112805108ba141405c833500d244e465b88c30006089419a8069226e055c01180b1047203a490e829907460ed413686d100ba1de40374051a44a0cd40348201024a0d2404c87fd00a21c3456b8a6316461624655916681330cd403480b92272163c06288c30131031680a89d48173089419a806904023884311862100a2163c28485470b1e166c0574051824a0d240ab87fd01f214242be858b019e02e406b91670f6e1fec09c812c8073146c525402f805e3e4c7b08f27030e40aa017c02f1e3a408c7ac8031018900be36180391e323e0c7a98051005e038c43590290bfe141c8164039831200e40188ef883131b0c0f587c722920d14432881d0d6a17fc0c491711e4a141c79541899ebe141c7b14187807203165659170812f035c0628329012d003e1ee800e830b331c8874175813a000c7cd877302ea12e40ba8f9b0d9a1cc20bad32500060ed41b891bf274201cc663804c81f71dc44a040f782ea2c72066c529032102362c3809a810f012c031809b0756137a03fc71500c501961b7892d04f201949504073800e0182004c08d0745001e001809c8003060c3b883d927f20ed411c90fb000209bc11093a100fe0a8a000d20921f60dc4989811d076a060c3b883d927f20574052800718f2061c2f280090002149c22f400987b205749fc81830ee20ed498990fb06e2482408e80a5000e061c2dc8645001203f411c83a30dc23b2407b86450012060c05f85970b32021a003d0fb06e2029407e80a124124c4c08e8239076a060c80a815d07b209c4624822105460a843208007019a01cc1d1913701f606120c3c0fd202a191433e80090e7e18fc31e8e0510661b840c2c5c3017d060e2008371124e0f640c183fd202a1ff47b2876083070f641fe8f650239060637681678dde2d820b2cf6b02c63bfa0afc11d02be3eea0aec16502ba4cac1ec836507f247441c38167099a1f9c07e920909f604740b841758dda1bbc649416782ca15c41ec820d06ca3a0c82f838927c6440c118802d259105967418365041a000c1ec83f907124f8c11886cb0ee505862b9800282bb0d940ae40eda08e41140768f5682bb0f748df8387041a0cfa0accef51ee205f47c340b393c2276c05989d080df01bc35986b720f9054e343811d057228847c741398e2a035a012c13900061ac43bc8883004905461dc8273094e09ba09cc00300c2220c35887410ee63b6c04d804300b216141d8864d0271052e24f813382662b620a1cadb037e2cd209fc547261904f677c8efb0e463c0209ad209005a10e2099c1bf166502fe0b380be826306047d640bf817e04c40ae81771f5904c678781611e0501be842806f20fd04a62a492cc824f1524962411f8dca4dea08cc51b0165040658e810116bd043e1e486b881c3162c294839281bb203425785210d01009635580590eb2012a002c0af01ba038401280051645038606e8b41000202bc1ef91af016a4b4401282b11c96161445683191b8e1e4411a8379112a010c53182eb06ae2c4a06ec0af00be2cc2065c3511645031e2d091f10b3500161e2800480df1afc82a405f8f02405435886ab00be18941ed90a10fd6031c3d58025023e032c9048c3700dd032e2938cb701d501be343811d0d2206247ce405f8fd6032c9af814b083a1e041ed90a1241204743f590150d621aac01283d30d22501c05a87ab26be038438684fb0ec60c8c45388a901fa017c3c587e102621ccc03780dd17f10386348811d0d0e038438a8043055e01bc20390510fbe14dc2c281d9215a0632070c68720a6002c7988f9f211a0abc0b780dd151d017e3f188a90fc201bc0214045808a03aa012c025021240545804025a02a0384087802501fa017c40d8119093e305a08cc5852669043e0878571202a00b4606410fa02a2c140708025202a296c2c293351035038607087ab202a2c32084c58d0e09038680a86b104ea2c02059c3550211009680a858d004a13845804025804a40545814025a02a009202fd0151609010e021810f15f22bc457580b300be2b344e5901515ca1f8c45290ad06220382087c0b300be2b3408790151395043e572811900862bac1e480b300be2b343b58af7000a043a091c6eb0ad6222208ccaf102462be4059805f159a272c80a8ae500862bac2c687e3114a42b418881188247017c56680b30b1a15cc2cf411995e615bc2cf410fa80e2ba2021c04315d9042638a83cf0dd615e467984ab1109010e02f8acd01661634293939515de04243b880428213249c059404380862bda02fc0b300be03869048af280bf02cc084810f15ee1dac57c80e115d6017c52c893306222ba44498147214614a49bd84d10e1a1b92087c10f00be2964059857126f50426059810900bf02cc576852700be2bac07080b315ee162c9ca810f80862bba02fc1bf06ba017c57387af15d2043c57b86ad089a2b92087c1bf06ba0f1c0598119021e14843b58af321c62be202fc58906ae0e9c0df83c70166374c1f485ab21ba203457481250d1242a48518bc909a202d4386805f15e6048c49c8af90ed62bdc2418e9f15c9048e25a81bf02b2) (ReplayFast.packedGroup 6 0x2a42d8836f004d01fe0a7809c80a300dc0258353006e012c04e888300b20ab41e1830f010d004601b804b0dda004201bc0d700c6014402c83cb006e0d3c1aa8027017a001c0ba8db300c2010c05c80e5019208dc9d488a511561e343dc8313013a0a5c23c4037813a01fc06483db01ae000c039809b0b0a024c0ba80bd214200da049c0d700c6014402c8043017208dc8508027009a14ec97c407f81ae018c04982bf004e001c03083770b1206a481e88a5215a478c053807f019e02f4292809680ff035c031805100b2162404982bf004e40f445587b9114e1fec03f812d08f202d413f828b06d626348248fb32096170436585070d6203b2049c0730b1206740d480d700c6014402c83cb00fe40f445288a70ff60cb406780bd02ea010c05c80d480a301cc02880931126428c06b8063209e026a028c07307b2035c031837506ee0e9405c83f902ea0d2405e80510192033c06540938126010c87d834902ea02f406b806300fe0f3c02880c9019e4ea42c488a711561fec3dc812d0362080424840938126032406b8781017a4c4c01b409387b2035c031819d012602f484f8027057e0d3c376910f22ea14dc9d492f9114a0934735409383524c4c04980d7a80e0f5c064809d02ba01646a98043046e0d9482f838701360f4405d869d0fc622a445587e10f720a4c6f6820a81a3391404d40cf80c604ac064403780fe026c03180270dda16141d7803680671b0401940cb80fe0cb48ea93a8818b0504294819681833c2c7f3816b1f4d02e61d88042816f1f8c04d40b393b60fec4f040af93a6162c01692010dca2784386897909a1007e292801e815b14a408f406d86de01b2019c03301cd01e6363807881434e3c001405f80be009204cc0a10f4901c62b580a680d7016406480710135007602d801d0235007e257806b244204ec00f4097822a0db40cc4095800e1dda049c0630192009c03f83e48113168c09a408182fe05c203dc35d05c100ee01d89d280ef06640b880fc80eb115c0024023805a001200ec023003a037a037c45f000901a60b0857301390146441809c807b1174002403980b2026c03a8042806f0f3c279402f817e03f2002c0af005e2d2400287fd15ae00e43b7876b16622d1c2c4803716260e9c1ac932721b900de01b800515ae02bc0178b4900720f542c4876b0ede2cc43fe803d16460d4c38a800b278e043c04a88a706ee0ea43fd832b15da08041c0403d806e001456b80af005e2d2401c83d50b121dac5a3876f16621ff41b1844d160242ec2418691056222a41bc83a90fc20a3c3538aec806f001456b80af005e2d2401c876b168e298c01b92f1101900de0028ad7015e00bc5a480390ed62d1c3fe876f16620d743568b010f5e2c8c1ea8dd3006d00e6057802f169215cc9e7400593aa00bc5a480af000a01dc5a3402f805e2cc405780390ffa2b5c01e8521168615ac0348b2300a2443c589841b033e2c02034c0af007a14a4531803915ae1ff43d7405180721ff4057803d0a52298c56b87af164600bc5988365005e2cc401c87fd015e00f42948a6315ae1ebc59183d70a422d0c44990ad0f4e10cc15e8b1306b641da01ec02f166202bc01e80af0b164e549d1403d872a2d1a01cc02f166202bca038b230f02298c9e2802f166202bc9af8125023100be01789d4806f1134589402f805e2c8c057940715ae1ff42c5803714c60f243a090d906ba24ec06e803c806f00bc59180af0a52040a017c0af005e1ff480a8b01006e298c4988b430e2a0d4c2b581230a7e14541c18b12806f0c3c065874121b202bc38a8cf3278900be057874121b2110456b9015160200bc5318d43101a428c3f18b40805f0f0c0578931064a2d0a006c125040201a419a8225001a050409d802f01d603a4049812f243a020c0148cb70ffa0dc41b7809726f6162c09f80c70a9615342b9823d0da246f41df8295053205b41d1402f801a050419a8201024a0d2404e937b0b1602042b1857306e20dbc4e98a210792006c44990a30fee00bc4f493fb13cd00be2c4903d13a1006e69f89e0801b089419a8069017244e4110805108be00341cd873b071a00dc2f78425085210b42f98c490036175c89a8157061602b403d82b91402281c4fc86f11ac1006e112805108be02e40068037085a0cd403491390bae0894028845f0172003401b8425085a17bc19a806902ae008c6249254801b01bc112805108ba141400d833500d200340ab80232426026422f80b9227200b49ca80eb241203a48a780b105320a54289800106e5006e19a8069001a44d4909806f044a014422e850508be088401693950b4248242b9914f25ca006c139802f06d61dc405b82b914423e62017c0b9044a014422e800d066a01a40ab919900de14149ca802d08be484c2d185d10442482497280fd226a44dc89c834906e60b541859241005e0e141d282a70072031434484d3007706fc4e4400d866a089402880b900d244e40068cb70bad0036028822508be117428284ff066a026403780c100d202e489c85070442049401d80fd202a117c13d802d0f0e16842eb92090ae6034402480890ee20dcc00692270cee02cc0b9817d0279022607e89df0d06054415c8159027a02240be86c31f2500ee028822508be117428284ff066a026403780c101fa01a405c9139202a088413980cf0092))) (q (ReplayFast.packedGroup 6 0x2d6a03dc1070792026c03180030756023487191e3010e0d241ae8137112601eca038642811b026c5aa408787560f2487191e306ba04dc2ad940714f501ee5498c2105ba306a032cf7d02fa3e5a01bd2f52426496c0ab401b80ba034200ac0eb002a000c01d4015802a000c030808d01260044075807b02a50056001837301d6501c01d4011800603f403680b680070014032809b01c6000c0cc81970022141c319806f00924b940094011807a115c02480988007038c04d8065020a02b400180a30c661c5c03787970875000e082801b01da019406e809b020a02b4386836f0022000c07540118e6e005401b8010803702b438680650136037407689d913b6161405789eb26aa1a32001c065020a000c1b780cb00fe142c21e80ad0e1a009c2b180e30136037400d80ed09ba434407480b5010e2b541e48ae31a7e224c85187650b0a2b6a043c70d0692158c2c484d1114a229c45490ad0f161e3c0848d3f16b6021c230849b1a1a1cca084cb3d1666456c588410580ca0034071809b0c660414037410780ba2cd2081c9d713b2127c4ef40fb83022c643758b1e81f3296c0df8ace81e31a1c07b8efe806300c439287c326ad036e02e8050818b12bc00b40ab82de056c783402f832200ba01dc03b1361013e03f85b70a02013a04cc5e90111013e02581a721d1005e03f8021002e0cea00dc02b004e0144034804b003603c436685a7004203ec0158051004e01a402580f10136006c07c86cd0b4e008422b8103009e1a0c03c807f032e026405590fb018502ae075802b08ae065c09d80c50206032489480db0e02224429e4099827600ac0bf80990082137413580ab04520c14a06912881e3009c04d801b01f200ac037401b805606440cc800d01e2006c013804b013604168af822c81ff01fc061401b81e2026c013914f008a31e4025925122be00ac0cc834900a201a42b180cb00fe189422786cd0a121a0c386815106e2274c5108733110e42b400d40f1805606640288027009601a403786cd0bca169c078863481f7009c04d802b01f203c403740f98092453a078c6cd06e202ea066d0c70025000e0668002815f02bc00140ed81f6000a073c95f000503969028002818b031400140e3858a000a070d2d900050006000800281bb4e3c00140d782be000a06ac183000502b6056800281a7038400140898112000a068c9270005033e0948002819704fc00140c9824e000a063c1090005030e063800281834dbc00140bd8de6000a05dc275000502de9ca8002805b00b400140a99b12000a053d1fd0005028e9688002813b4744001409ba412000a04bc5a3000502568e6800281274804001408d8e0a000a043d123000501fe2c5800280e7148400140718a5e000a036c527000501ae2b7800280cb14cc00140638ed6000a030c58d000501763b8800280b31dbc00140518b42000a026c59f0005012e2b880028047000c07e85710045010e22d8004807f3e940be8fb4807300e40be817a807303040b48130806f0eac376818e805714a40014027a6f6000a00bc017221100960758c7900dd008631a80178c620012008c167163d00260048560801f141c009400795ba06fc59b4003804a005c04e80070086000c0698037002e0094163800f0192026c9dd80211c8a0d2416d8058800700dc04e8003000e010c01283b9002e003c030804b00ba004403681ef277645340354025804e003c01b804b004a02f49dd83570043005c00780c9013602740018061000e010c01b804b1c8a0b7c0108058804b009c04e802b00b2026c0018061000e010c3f18025114900ae00b809d000e0b3c0214017806e025400b4025a15a4e840c24017806e012c04e800300c2018c00780c906a60f1c04380370096027400180610756018c04d800f0192161c1f480bd06a6001c021802500b202ec158805d002e0dbc0328f5c804b00dc025809d000601841d580630136003c064858707d202f400380430216005e013809d00060184031800f0192001c021802b1cb5004604d809d000e010c052849f0151003ea03809b013a220c02c87e3114a42b4012805d006e012c00180610756001c021800f03de157466387490c8a07c2007c09d1106000c0308007008600ac0264007813a003c013801100c6001c061800f004e004403180070492032401b80170095001e01b800700c200440318245009600fc9dd8883013600e402c80b50fc605244529235015100fe01b804b007e220c02c847f013500fe01b800f004e0044031804b019200fc156844d00b100fe01b80071a39003e01b804b00a20324007801780b203c404d400f806e005c02893bb0022018c0648147007e224c85190b90d12003a01fc037002e01449dd809d000601840088063266e4584053803f01510146008940700c5005e01b809d00960f2400b80bd1ba620348518051110602dc02c4051806e012c00b80bd0792374c40690a32152004403180c9179242e406880b50d122aec02c4017806e012c1ac803700960274001806107920ea41f6880d101e42a48569337014e041c0648297002d0046039803700960ea402880c9002202f404683e88023004401b804b00a203242928933014d004601b804b06a6027403f809306de03ac07480270146020c00885b7055a064402c80ff022e4e7c0868070812700dc02580510192) (q (ReplayFast.packedGroup 5 0x1402880e3005a026c03b806918f2003403786cd00f2007c341400b800a01ec07480eb00163c3c007805300aa3eb47e7817f001a038c03b400f801601ec0078f0f200600cc7f98045006201247e1400b801e01ec021800b005205ac01c8faf006a00f47d5822700ae00c47d140358016010c014816b001e3ebc0198fa900f602fc07580e90106005c03380df0082001400480e3013602c408e915f12e900a6075804300f6002c05f804101d2020c00b800500123c0c01a8f0b0052019c06f80e3013602c408e82fb12e900a603d800b0196039a005c07b007e002c014403f808601ec02380eb01d205fc0bc804b02ee0324065803f01c23c3407294468017010c03d804701d603a40bf8179009605dc283800b000a113c3918f10809703a4075807b001a05fc0078ef31ede00cc02a8f75006201147b680498bee0222007c07b1fb203a40758f090086003c0bb817f02b1010e0028009004100fe789846d1e19005e015804300be036401f8069001203f400280c701d60dfc03d80db008e0e741b5801701ee01940784043800a01b4a038061018600fc2a38883000a08f40218dd4808f03a404080ea8087001400483730c6603ac65380e9196e098201fc00500da0252014c03d00ea17a40148045012d00ae0258029805a0012013c63300090056004808514dd004605080db15aa2b8c1e480db000a000c1d5809b15ba1bac18888931132428c3c5802700fe00b4008835d0a3633cc39c85790e1a189404886e502aa053403185850fc61d9c07c868907ba0854014851f196e0052013c3c9000a000c871835d0043038c07e401fa16a442a00bc10114d9004e07d80ab02c9003e01f816302d63f62004c02b0012000c0538069004d002601580870012000c00783710056005c010861709660314114916d0331003e0078371048d003e001808c80130dc4004807100250026004802b032e0664069868701e60484024800f00850026004802b032e0664079809900fe038c0238113003d011e0908049008e010c912822e802700ac0cc819702220264037809f01c6013c06640098056065c0a38199013e010c283801301ea13fc0a2809900fe01ac08a8113043a069c0518009076a4ecc11940a38056027c02192910461027e0158197028e066407780490026027c08a871701460f649b340a3a1f233aa04fc0490e2e10ea04cc54b004d021e1b6814f010d02360718102810f000c013804b020501c604f811500e206641b6808700061dd200fc04f003d021e03580c080c7018c03dc06d0009018e028800314ce018c03d805d02862cd41d5835d0136501c5aa8de9164d01ee03d806380c6) (ReplayFast.packedGroup 4 0xc000802b0205000e000800513a2000405e89d30002000c4d880010006002400380bd280e0f2404d803b00160d7400080b280170b7456e4007800200244f0400580fe0004002805d013a0024026806b073a000c054854d06d6033c06b808a800b01fc000800b06a60024001800501fa271c05b85150e2a048c03989c2800b000400489e10136002c1a9830f000e146c0028122801700044e9400980fe024a003c00113b500169578001800a002401080050002006c00b800b0136001c002800100c60034344807f00da038c01680dd01960044099854b0a9a00540df858708c242e499a88a500fa2c848568aff0212478c86d80b8800303ac007800d000a1aac0ae910521fe000400b800900f6032c03f80e3006e1432006c0e901d6020c00b800d01be001400980e325e9004e07580a5013603a40758083002e003406f806700b600140368754801f002c00b8012801b003c0064013811e050c00280e30295003e013800d0da2026c002806d00490036006800901aa008c000815d01360164075800b002e4c4c08e8687002600ac01b400d81760012005c00b000a01b4068809b001a1b34012400d800a01b404d80e30016005c004800f01d2003400e802e801f0014036800b005a01a40718683000203fa006c0e901d6020c00b801902fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38982 : (runProg 6 (evenMask 217) (s38982,get4 s38982 0) p38982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h36 h40 h60 h63 h64 h68 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7468 u80 80),(R u1 Z3 1)⟩,⟨Z936,(R Z4806 u8 8),Z936,Z936⟩,⟨(R (R Z1657 u80 80) u88 88),Z5523,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6426,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,Z7840,(R u1 Z206 1)⟩,⟨Z1155,Z4933,Z1155,Z1155⟩,⟨(R Z1971 u104 104),(R Z5772 u36 36),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2783,Z6564,Z2783,Z2783⟩⟩,⟨⟨Z475,(R (R (R Z4157 u14 14) u78 78) u103 103),Z475,Z475⟩,⟨Z1353,(R (R (R Z5105 u14 14) u36 36) u78 78),Z1353,Z1353⟩,⟨(R u107 Z2231 107),Z6086,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R Z2993 u124 124),(R Z6762 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z585,Z4506,Z585,Z585⟩,⟨(R u29 Z1477 29),Z5233,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6260,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3319,(R (R Z7201 u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R (R Z7488 u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R Z4831 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1737,(R Z5564 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2616 113),(R Z6458 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3880,Z285,Z285⟩,⟨(R Z1195 u88 88),Z4986,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2038 40),(R Z5966 u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2817,(R Z6600 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z510 u78 78),Z4206,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1376,(R (R Z5127 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u107 Z2269 107),Z6134,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u60 Z3056 60),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4634 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5268 u36 36),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6304 u80 80) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3373,(R Z7291 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,Z7630,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R (R Z4864 u8 8) u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1788 u36 36),Z5620,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2719 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4052 u14 14) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1260 29),Z5027,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,(R Z6004 u68 68),Z2156,Z2156⟩,⟨(R u40 Z2856 40),Z6662,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u107 Z545 107),Z4342,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1409,(R (R (R (R Z5149 u14 14) u36 36) u78 78) u103 103),Z1409,Z1409⟩,⟨(R u45 Z2310 45),Z6184,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R Z6944 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z784,(R (R Z4743 u8 8) u103 103),Z784,Z784⟩,⟨Z1553,Z5426,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6352,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,(R Z7400 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,Z7716,(R u1 Z104 1)⟩,⟨Z1127,(R (R Z4910 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u45 Z1873 45),(R (R Z5709 u36 36) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,Z6528,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4134 u14 14) u78 78),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1327,(R (R Z5069 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2182,(R Z6042 u80 80),Z2182,Z2182⟩,⟨(R u113 Z2939 113),Z6696,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z569,Z4414,Z569,Z569⟩,⟨(R u84 Z1441 84),(R (R Z5176 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2328 109),Z6224,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7152,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z900,(R (R (R Z4766 u8 8) u14 14) u78 78),Z900,Z900⟩,⟨(R u93 Z1593 93),Z5460,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6390,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,(R (R Z7432 u80 80) u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R Z7472 u80 80),(R u1 Z11 1)⟩,⟨(R Z959 u20 20),(R Z4813 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5542 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6434,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7847 u64 64),(R u65 Z232 65)⟩,⟨Z1165,Z4957,Z1165,Z1165⟩,⟨Z1975,(R Z5794 u103 103),Z1975,Z1975⟩,⟨Z2787,Z6578,Z2787,Z2787⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4162 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1357,(R (R Z5110 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u107 Z2236 107),Z6094,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2997,(R (R (R Z6781 u68 68) u80 80) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z595,Z4540,Z595,Z595⟩,⟨(R u93 Z1486 93),Z5242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6276,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3331,(R Z7233 u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7532,(R u65 Z34 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z4840 u8 8),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1752,Z5593,Z1752,Z1752⟩,⟨Z2660,(R Z6470 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z294 u78 78),Z3884,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1199 u88 88),Z4997,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R (R Z2055 u8 8) u36 36) 40),(R Z5976 u68 68),(R u40 (R (R Z2055 u8 8) u36 36) 40),(R u40 (R (R Z2055 u8 8) u36 36) 40)⟩,⟨(R Z2836 u103 103),Z6636,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z517,Z4246,Z517,Z517⟩,⟨Z1381,(R (R Z5131 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u107 Z2275 107),Z6148,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u60 Z3066 60),(R Z6865 u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z724,Z4654,Z724,Z724⟩,⟨(R u29 Z1502 29),(R Z5277 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),(R Z6316 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3413,(R Z7297 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7639 u88 88),(R u65 Z70 65)⟩,⟨Z1098,(R Z4874 u8 8),Z1098,Z1098⟩,⟨(R u107 Z1811 107),(R Z5653 u36 36),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2743,Z6500,Z2743,Z2743⟩⟩,⟨⟨Z329,Z4074,Z329,Z329⟩,⟨(R u93 Z1286 93),Z5040,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,(R Z6012 u68 68),Z2161,Z2161⟩,⟨Z2868,(R Z6670 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z550,Z4370,Z550,Z550⟩,⟨Z1413,(R (R (R Z5155 u14 14) u36 36) u78 78),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6194,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7069 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R (R Z4751 u8 8) u14 14) u78 78),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5434,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R Z7409 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,Z7730,(R u65 Z128 65)⟩,⟨Z1139,(R (R Z4914 u14 14) u78 78),Z1139,Z1139⟩,⟨(R Z1920 u103 103),(R Z5725 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,Z6536,Z2770,Z2770⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4138 u14 14) u78 78),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1331,(R (R Z5090 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2186,Z6052,Z2186,Z2186⟩,⟨(R u60 Z2957 60),(R Z6706 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z573,Z4436,Z573,Z573⟩,⟨(R u84 Z1447 84),Z5210,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2332 45),(R Z6233 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7181,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4772 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1627,(R Z5471 u36 36),Z1627,Z1627⟩,⟨(R u113 Z2551 113),(R Z6398 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,(R Z7438 u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R Z7478 u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R u84 Z969 84),(R Z4817 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5547 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6442,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3868,(R Z7851 u64 64),Z247⟩,⟨Z1172,Z4970,Z1172,Z1172⟩,⟨(R u40 Z1984 40),Z5843,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2796 63),Z6586,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z499,(R (R Z4172 u14 14) u78 78),Z499,Z499⟩,⟨Z1362,(R (R Z5116 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u107 Z2240 107),Z6106,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u60 Z3003 60),(R (R Z6787 u68 68) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4575 u36 36),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1490 93),Z5253,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6286,Z2435,Z2435⟩,⟨Z3339,Z7246,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,Z7559,(R u1 Z38 1)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z4849 u8 8) u36 36),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨(R u84 Z2670 84),(R Z6477 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z3979 u8 8) u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1210,Z5007,Z1210,Z1210⟩,⟨(R u109 Z2116 109),(R (R Z5984 u68 68) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,Z6648,Z2840,Z2840⟩⟩,⟨⟨(R Z534 u43 43),Z4322,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨Z1385,(R (R (R Z5138 u14 14) u36 36) u78 78),Z1385,Z1385⟩,⟨Z2283,Z6158,Z2283,Z2283⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6879 u68 68),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z750,(R (R (R Z4733 u8 8) u14 14) u78 78),Z750,Z750⟩,⟨(R u29 Z1509 29),(R Z5287 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z6330 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3434,(R Z7305 u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z7682 u88 88),(R u1 Z89 1)⟩,⟨Z1108,(R Z4887 u8 8),Z1108,Z1108⟩,⟨Z1852,(R Z5668 u36 36),Z1852,Z1852⟩,⟨Z2752,Z6512,Z2752,Z2752⟩⟩,⟨⟨Z340,Z4094,Z340,Z340⟩,⟨(R u93 Z1299 93),(R (R Z5060 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,(R Z6020 u68 68),Z2170,Z2170⟩,⟨(R (R Z2889 u88 88) u104 104),Z6680,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u107 Z556 107),Z4378,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,(R (R Z5161 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z6206,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3197,(R (R Z7081 u64 64) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4756 u8 8) u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5441,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6374,Z2522,Z2522⟩,⟨Z3503,(R Z7419 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3811,Z7820,(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1143 u88 88),Z4922,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1940 40),Z5733,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2775,Z6548,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4145 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1337,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1337,Z1337⟩,⟨(R u107 Z2219 107),Z6062,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2965,(R Z6748 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z577,Z4454,Z577,Z577⟩,⟨(R u84 Z1456 84),Z5215,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2357 109),Z6240,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3310,(R (R Z7190 u80 80) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4776 u8 8) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1631 u64 64),Z5479,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2555 113),Z6406,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,(R (R Z7443 u64 64) u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7484 u80 80),(R u65 Z23 65)⟩,⟨Z979,(R Z4824 u8 8),Z979,Z979⟩,⟨(R Z1733 u36 36),Z5555,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2612 113),(R Z6450 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3876,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1191,Z4977,Z1191,Z1191⟩,⟨Z1996,(R Z5958 u68 68),Z1996,Z1996⟩,⟨(R u63 Z2804 63),Z6594,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4182 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1369,(R (R Z5120 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2255,Z6118,Z2255,Z2255⟩,⟨(R u107 Z3045 107),(R Z6799 u68 68),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4614,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1494 93),(R Z5260 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,(R Z6296 u80 80),Z2473,Z2473⟩,⟨Z3353,Z7284,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,(R Z7576 u88 88),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R (R Z4859 u8 8) u36 36),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,(R Z5612 u36 36),Z1762,Z1762⟩,⟨(R Z2705 u61 61),(R Z6484 u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z317,(R Z4013 u8 8),Z317,Z317⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5016 u36 36),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2150,(R Z5992 u68 68),Z2150,Z2150⟩,⟨Z2847,Z6654,Z2847,Z2847⟩⟩,⟨⟨Z541,Z4334,Z541,Z541⟩,⟨Z1396,(R (R Z5143 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R Z6174 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6934 u80 80) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4738 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z5296,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6344 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,Z7346,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R (R Z7686 u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1116,(R (R Z4906 u14 14) u78 78),Z1116,Z1116⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5680 u103 103),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2757,Z6520,Z2757,Z2757⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4122 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1315,(R (R Z5064 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2177,(R (R Z6028 u64 64) u68 68),Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R Z6688 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R Z4392 u103 103),Z565,Z565⟩,⟨(R u60 Z1426 60),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),Z6214,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z7111 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z4760 u8 8) u14 14) u78 78) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5450,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6382,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R (R Z7427 u80 80) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3821,Z7833,(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R Z1147 u88 88),Z4928,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1960,(R (R Z5761 u36 36) u103 103),Z1960,Z1960⟩,⟨Z2779,Z6556,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4152 u14 14) u36 36) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R (R Z5100 u14 14) u78 78),Z1345,Z1345⟩,⟨(R u107 Z2224 107),Z6078,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2989,(R Z6757 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z581,(R Z4476 u36 36),Z581,Z581⟩,⟨(R u29 Z1470 29),Z5223,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),(R Z6248 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3314 u127 127),(R Z7196 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u84 Z925 84),(R Z4800 u8 8),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5486 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2574,Z6414,Z2574,Z2574⟩,⟨Z3574,(R (R Z7452 u64 64) u80 80),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7469 u80 80),(R u1 Z4 1)⟩,⟨Z953,(R Z4808 u8 8),Z953,Z953⟩,⟨(R (R Z1658 u80 80) u88 88),Z5527,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z6428,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7844,(R u65 Z221 65)⟩,⟨Z1158,Z4935,Z1158,Z1158⟩,⟨(R Z1972 u104 104),(R Z5784 u36 36),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2784,(R Z6566 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z479,(R (R (R Z4158 u14 14) u78 78) u103 103),Z479,Z479⟩,⟨Z1354,(R (R Z5106 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u107 Z2232 107),Z6088,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2994 u124 124),(R (R Z6764 u68 68) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z588,Z4507,Z588,Z588⟩,⟨(R (R u29 Z1483 29) u61 61),Z5235,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z6270,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z7208,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7505 u88 88),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),(R Z4836 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1749,Z5568,Z1749,Z1749⟩,⟨(R u113 Z2617 113),(R Z6460 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z3881,Z286,Z286⟩,⟨(R Z1196 u88 88),Z4991,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2044 40),(R Z5968 u68 68),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2820,Z6630,Z2820,Z2820⟩⟩,⟨⟨(R Z511 u78 78),(R Z4222 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1377,(R (R (R Z5128 u14 14) u36 36) u78 78),Z1377,Z1377⟩,⟨(R u107 Z2270 107),Z6136,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u60 Z3060 60),(R Z6832 u68 68),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4636 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5269 u36 36) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6306 u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3375,(R Z7293 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R Z7631 u64 64),(R u65 Z67 65)⟩,⟨Z1091,(R (R Z4868 u8 8) u103 103),Z1091,Z1091⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5625 u103 103),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2731,Z6494,Z2731,Z2731⟩⟩,⟨⟨(R Z324 u8 8),Z4056,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u29 Z1261 29),(R Z5029 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2157,(R Z6006 u68 68),Z2157,Z2157⟩,⟨(R u40 Z2859 40),Z6664,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z546,Z4350,Z546,Z546⟩,⟨Z1410,(R (R (R Z5150 u14 14) u36 36) u78 78),Z1410,Z1410⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6186 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6945 u64 64) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z787,(R Z4744 u8 8),Z787,Z787⟩,⟨(R u29 Z1554 29),Z5427,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z6354 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,(R Z7404 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,Z7720,(R u65 Z125 65)⟩,⟨Z1128,(R (R (R Z4911 u14 14) u36 36) u78 78),Z1128,Z1128⟩,⟨(R u45 Z1879 45),(R Z5712 u36 36),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2764,(R Z6530 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4135 u14 14) u78 78),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1328,(R (R Z5071 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2183,Z6046,Z2183,Z2183⟩,⟨Z2946,(R Z6698 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z570,Z4415,Z570,Z570⟩,⟨Z1442,(R (R Z5183 u14 14) u78 78),Z1442,Z1442⟩,⟨Z2329,Z6228,Z2329,Z2329⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7156,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z901,(R Z4769 u8 8),Z901,Z901⟩,⟨Z1606,(R Z5464 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6392,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3542,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R (R Z7473 u64 64) u80 80),(R u1 Z12 1)⟩,⟨(R Z960 u20 20),(R Z4814 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5543 u36 36) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6436,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7848 u64 64),(R u65 Z233 65)⟩,⟨Z1167,Z4959,Z1167,Z1167⟩,⟨(R Z1976 u104 104),Z5798,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2789 63),Z6580,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z488,(R (R Z4163 u14 14) u78 78),Z488,Z488⟩,⟨Z1358,(R (R Z5111 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u107 Z2237 107),Z6096,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2998 u124 124),(R (R Z6782 u68 68) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z601,(R Z4554 u36 36),Z601,Z601⟩,⟨(R u93 Z1487 93),Z5243,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6278,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3333,(R (R Z7237 u64 64) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7546,Z35⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4841 u8 8) u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨(R u84 Z2661 84),(R Z6472 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z295 u78 78),Z3885,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1200,(R Z5002 u36 36),Z1200,Z1200⟩,⟨(R u40 (R (R Z2056 u8 8) u36 36) 40),(R Z5978 u68 68),(R u40 (R (R Z2056 u8 8) u36 36) 40),(R u40 (R (R Z2056 u8 8) u36 36) 40)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6638,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z518,Z4314,Z518,Z518⟩,⟨Z1382,(R (R Z5133 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u107 Z2277 107),Z6150,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u60 Z3067 60),(R Z6867 u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z729,Z4666,Z729,Z729⟩,⟨(R u29 Z1504 29),Z5278,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),(R Z6322 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R Z7298 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7641 u88 88),(R u65 Z71 65)⟩,⟨Z1099,(R (R Z4876 u8 8) u103 103),Z1099,Z1099⟩,⟨(R Z1814 u103 103),Z5658,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2748,Z6506,Z2748,Z2748⟩⟩,⟨⟨Z331,(R Z4084 u36 36),Z331,Z331⟩,⟨(R u93 Z1287 93),Z5047,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,(R Z6014 u68 68),Z2162,Z2162⟩,⟨Z2871,(R Z6672 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z551 107),Z4374,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1414,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6196,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),(R (R Z7070 u80 80) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4753 u8 8) u14 14) u78 78),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1564 29),Z5436,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6364,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R (R Z7410 u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R Z7732 u64 64),(R u65 Z129 65)⟩,⟨Z1140,(R (R Z4916 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1924,(R Z5727 u103 103),Z1924,Z1924⟩,⟨Z2772,Z6542,Z2772,Z2772⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z4139 u14 14) u78 78),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1333,(R (R Z5091 u14 14) u78 78),Z1333,Z1333⟩,⟨Z2187,(R Z6054 u88 88),Z2187,Z2187⟩,⟨(R u60 Z2958 60),(R Z6708 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z574,(R Z4438 u103 103),Z574,Z574⟩,⟨(R u84 Z1450 84),(R Z5212 u36 36),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2335 45),(R Z6234 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3304,Z7185,Z3304,Z3304⟩⟩,⟨⟨(R Z907 u20 20),(R Z4773 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1628 u64 64),(R Z5473 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),(R Z6400 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3550,(R Z7439 u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7479 u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R (R Z4818 u8 8) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1712,(R Z5549 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6444,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3873,(R Z7852 u64 64),(R (R Z268 u8 8) u14 14)⟩,⟨Z1174,(R Z4971 u103 103),Z1174,Z1174⟩,⟨(R u40 Z1985 40),Z5848,(R u40 Z1985 40),(R u40 Z1985 40)⟩,⟨Z2797,Z6588,Z2797,Z2797⟩⟩,⟨⟨Z500,(R (R Z4174 u14 14) u78 78),Z500,Z500⟩,⟨Z1363,(R (R (R Z5117 u14 14) u36 36) u78 78),Z1363,Z1363⟩,⟨(R u107 Z2241 107),(R Z6110 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6788 u68 68) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4576 u36 36),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),Z5254,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u40 Z2453 40),(R Z6290 u64 64),(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3341,Z7272,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R Z7563 u64 64),(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z4850 u8 8),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1759,Z5606,Z1759,Z1759⟩,⟨(R u84 Z2673 84),(R Z6478 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z3980 u8 8) u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1216,Z5010,Z1216,Z1216⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z5986 u68 68),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u40 Z2843 40),(R Z6649 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z536 u43 43),Z4326,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1391,(R (R Z5139 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2286,Z6162,Z2286,Z2286⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6880 u64 64) u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z767,(R Z4734 u8 8),Z767,Z767⟩,⟨(R u93 Z1527 93),(R Z5288 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6334 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,(R Z7332 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R Z7683 u88 88),(R u1 Z90 1)⟩,⟨Z1109,(R Z4894 u8 8),Z1109,Z1109⟩,⟨Z1858,(R Z5670 u36 36),Z1858,Z1858⟩,⟨Z2754,Z6514,Z2754,Z2754⟩⟩,⟨⟨Z343,Z4096,Z343,Z343⟩,⟨Z1304,(R (R Z5061 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2171,(R Z6022 u68 68),Z2171,Z2171⟩,⟨(R (R Z2890 u88 88) u104 104),Z6681,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4382 u36 36),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 Z1420 60),(R (R Z5163 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),Z6208,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3198,Z7088,Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4757 u8 8) u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5443,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),Z6376,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,(R Z7421 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3813,Z7821,(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1144 u88 88),Z4923,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z5736,Z1943,Z1943⟩,⟨Z2776,Z6550,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4146 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R (R Z5095 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u107 Z2220 107),Z6066,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z2978,(R (R Z6749 u68 68) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z578,Z4462,Z578,Z578⟩,⟨(R Z1462 u124 124),Z5217,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2358 109),Z6242,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7191 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4777 u8 8),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1632 u64 64),(R Z5481 u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2556 113),Z6408,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7446 u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7485 u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z980,(R Z4826 u8 8),Z980,Z980⟩,⟨(R Z1734 u36 36),(R Z5559 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2613 113),(R Z6452 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z276,Z3877,Z276,Z276⟩,⟨Z1192,Z4979,Z1192,Z1192⟩,⟨Z2003,(R Z5960 u68 68),Z2003,Z2003⟩,⟨(R u63 Z2805 63),Z6596,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4183 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1370,(R (R Z5122 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u60 Z2258 60),(R Z6122 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6805 u64 64) u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z618,(R Z4623 u103 103),Z618,Z618⟩,⟨(R u93 Z1495 93),Z5261,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6298 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3355,Z7285,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R (R Z7577 u64 64) u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4860 u8 8) u36 36) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5615 u36 36),Z1763,Z1763⟩,⟨(R u113 Z2708 113),(R Z6486 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,(R Z4016 u8 8),Z320,Z320⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5019 u36 36),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2151,(R Z5994 u68 68),Z2151,Z2151⟩,⟨(R u40 Z2850 40),Z6656,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u107 Z542 107),Z4336,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1406,(R (R Z5144 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z6178,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6935 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4739 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),Z5308,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3469,Z7390,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R (R Z7687 u64 64) u88 88),(R u1 Z101 1)⟩,⟨Z1117,(R (R Z4907 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1868 u68 68),(R Z5682 u103 103),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2758,Z6522,Z2758,Z2758⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4123 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1316,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1316,Z1316⟩,⟨Z2178,Z6030,Z2178,Z2178⟩,⟨(R u113 Z2927 113),Z6690,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z566,Z4402,Z566,Z566⟩,⟨(R u60 Z1429 60),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2324 109),Z6216,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,(R (R Z7117 u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4761 u8 8) u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5454 u36 36),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R (R Z7429 u80 80) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3823,Z7835,(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1148,(R Z4929 u103 103),Z1148,Z1148⟩,⟨Z1967,(R (R Z5763 u36 36) u103 103),Z1967,Z1967⟩,⟨Z2780,Z6558,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4154 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1347,(R (R Z5102 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u107 Z2225 107),Z6080,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2990,(R Z6758 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z582,(R Z4482 u103 103),Z582,Z582⟩,⟨(R u29 Z1471 29),(R Z5227 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2381 u78 78),Z6254,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7197 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z926,(R Z4801 u8 8),Z926,Z926⟩,⟨(R Z1654 u88 88),Z5492,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2575,Z6416,Z2575,Z2575⟩,⟨Z3575,(R Z7454 u80 80),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R Z7470 u80 80),(R u1 Z5 1)⟩,⟨Z954,(R Z4809 u8 8),Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5528,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z6430,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7845 u64 64),(R u65 Z226 65)⟩,⟨Z1160,Z4955,Z1160,Z1160⟩,⟨(R Z1973 u104 104),(R Z5789 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2785,(R Z6568 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z482 u14 14),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1355,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1355,Z1355⟩,⟨(R u107 Z2233 107),Z6090,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2995 u124 124),(R Z6772 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z591,(R Z4522 u103 103),Z591,Z591⟩,⟨(R u93 Z1484 93),(R Z5239 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6272,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3325,(R Z7214 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R (R Z7511 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),(R Z4838 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1750,Z5587,Z1750,Z1750⟩,⟨Z2628,(R Z6466 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R Z1197 u88 88),(R Z4992 u36 36),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R (R Z2052 u8 8) u36 36) 40),(R (R Z5970 u68 68) u80 80),(R u40 (R (R Z2052 u8 8) u36 36) 40),(R u40 (R (R Z2052 u8 8) u36 36) 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6632,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z512,(R Z4223 u103 103),Z512,Z512⟩,⟨Z1378,(R (R Z5129 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u107 Z2272 107),Z6142,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u60 Z3061 60),(R Z6849 u68 68),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4642 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R Z5272 u36 36),Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R Z6310 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,(R (R Z7295 u80 80) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7634 u88 88),(R u65 Z68 65)⟩,⟨Z1095,(R Z4871 u8 8),Z1095,Z1095⟩,⟨(R u107 Z1799 107),(R Z5627 u103 103),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2734,Z6496,Z2734,Z2734⟩⟩,⟨⟨(R Z325 u8 8),Z4062,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1278,(R Z5032 u103 103),Z1278,Z1278⟩,⟨Z2159,(R Z6008 u68 68),Z2159,Z2159⟩,⟨(R Z2862 u64 64),Z6666,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4354,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1411,(R (R (R Z5152 u14 14) u36 36) u78 78),Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R Z6188 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7029,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z796,(R Z4747 u8 8),Z796,Z796⟩,⟨(R u29 Z1555 29),Z5432,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z6356 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R Z7406 u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7721,(R u65 Z126 65)⟩,⟨Z1131,(R (R Z4912 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R Z5717 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R Z6532 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4136 u14 14) u78 78),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1329,(R (R Z5088 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2184,Z6048,Z2184,Z2184⟩,⟨(R u60 Z2949 60),(R Z6700 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z571,Z4422,Z571,Z571⟩,⟨(R u84 Z1444 84),(R (R Z5185 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2330 45),(R Z6230 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7165,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4770 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1611,(R (R Z5465 u36 36) u103 103),Z1611,Z1611⟩,⟨(R u113 Z2549 113),Z6394,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3545,(R Z7434 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R Z7476 u80 80),(R u1 Z13 1)⟩,⟨(R u84 Z967 84),(R Z4815 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5544 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6438,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,Z7849,(R u65 Z239 65)⟩,⟨Z1169,Z4961,Z1169,Z1169⟩,⟨(R u40 Z1980 40),(R Z5819 u103 103),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z2792 63),Z6582,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z489,(R (R Z4170 u14 14) u78 78),Z489,Z489⟩,⟨Z1359,(R (R Z5113 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u107 Z2238 107),(R Z6098 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,(R (R Z6783 u68 68) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z607,(R Z4556 u36 36),Z607,Z607⟩,⟨(R u93 Z1488 93),Z5245,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),Z6282,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3334,Z7241,Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7550,(R u1 Z36 1)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4842 u8 8),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1754,(R Z5598 u36 36),Z1754,Z1754⟩,⟨(R u84 Z2664 84),(R Z6474 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z296,Z3886,Z296,Z296⟩,⟨Z1203,(R Z5004 u103 103),Z1203,Z1203⟩,⟨(R Z2107 u43 43),(R Z5980 u68 68),(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6640,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z524,Z4316,Z524,Z524⟩,⟨Z1383,(R (R Z5134 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2279,Z6154,Z2279,Z2279⟩,⟨(R u60 Z3068 60),(R Z6875 u68 68),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z747,Z4702,Z747,Z747⟩,⟨(R u29 Z1505 29),Z5283,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R Z6326 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3424,(R Z7300 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3756,(R (R Z7672 u64 64) u88 88),(R Z87 u68 68)⟩,⟨Z1102,(R (R Z4879 u8 8) u103 103),Z1102,Z1102⟩,⟨Z1846,(R (R Z5664 u36 36) u103 103),Z1846,Z1846⟩,⟨Z2749,Z6508,Z2749,Z2749⟩⟩,⟨⟨Z332,(R Z4090 u103 103),Z332,Z332⟩,⟨(R u93 Z1292 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2165,(R Z6016 u68 68),Z2165,Z2165⟩,⟨Z2877,Z6674,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z554 107),Z4375,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1416,(R (R Z5158 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6198,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z7078 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R (R Z4754 u8 8) u14 14) u78 78),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u29 Z1565 29),Z5438,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),Z6366,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R (R Z7411 u80 80) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3803,Z7761,(R u65 Z130 65)⟩,⟨Z1141,(R (R Z4917 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u40 Z1936 40),(R Z5728 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2773,Z6544,Z2773,Z2773⟩⟩,⟨⟨Z406,(R (R Z4142 u14 14) u78 78),Z406,Z406⟩,⟨Z1335,(R (R (R Z5092 u14 14) u36 36) u78 78),Z1335,Z1335⟩,⟨Z2188,(R Z6056 u88 88),Z2188,Z2188⟩,⟨(R u60 Z2959 60),(R Z6710 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z575,Z4442,Z575,Z575⟩,⟨Z1451,Z5213,Z1451,Z1451⟩,⟨(R u45 Z2337 45),(R Z6236 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3305,(R Z7188 u80 80),Z3305,Z3305⟩⟩,⟨⟨Z908,(R (R Z4774 u8 8) u36 36),Z908,Z908⟩,⟨(R Z1629 u64 64),Z5476,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2553 113),(R Z6402 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3555,(R Z7440 u80 80),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7481 u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R Z4819 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1729,(R Z5551 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2604 113),(R Z6446 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3874,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1186,Z4972,Z1186,Z1186⟩,⟨(R u40 Z1987 40),(R Z5954 u68 68),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u63 Z2801 63),Z6590,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z501,(R (R Z4175 u14 14) u78 78),Z501,Z501⟩,⟨Z1366,(R (R Z5118 u14 14) u78 78),Z1366,Z1366⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6791 u68 68) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z615 u68 68),Z4606,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1492 93),Z5256,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2458 u64 64),(R Z6292 u64 64),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3351,Z7274,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R Z7565 u64 64),(R u1 Z41 1)⟩,⟨Z1042,(R (R Z4851 u8 8) u103 103),Z1042,Z1042⟩,⟨Z1760,(R Z5608 u36 36),Z1760,Z1760⟩,⟨(R Z2675 u124 124),(R Z6480 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z300,(R Z3990 u8 8),Z300,Z300⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5013 u36 36) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2136,(R Z5988 u68 68),Z2136,Z2136⟩,⟨Z2844,(R Z6650 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z537 u43 43),(R Z4330 u36 36),(R Z537 u43 43),(R Z537 u43 43)⟩,⟨Z1394,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1394,Z1394⟩,⟨(R Z2294 u124 124),Z6170,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6882 u64 64) u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4736 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5290 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6336 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,(R Z7336 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7684 u64 64) u88 88),(R u1 Z91 1)⟩,⟨Z1111,(R Z4899 u8 8),Z1111,Z1111⟩,⟨(R Z1865 u104 104),(R Z5672 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2755,Z6516,Z2755,Z2755⟩⟩,⟨⟨Z347,Z4104,Z347,Z347⟩,⟨Z1307,(R (R Z5062 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2175,(R Z6024 u68 68),Z2175,Z2175⟩,⟨(R (R Z2891 u88 88) u104 104),Z6682,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4384 u36 36),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1423 60),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),Z6210,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,(R Z7106 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z4758 u8 8) u14 14) u36 36) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5445,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),Z6378,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R (R Z7422 u64 64) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3816,Z7825,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R Z1145 u88 88),Z4926,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R (R Z5753 u36 36) u103 103),Z1956,Z1956⟩,⟨Z2777,Z6552,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4147 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5097 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u107 Z2222 107),Z6068,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z2979,(R (R Z6752 u68 68) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z579,(R Z4474 u36 36),Z579,Z579⟩,⟨(R u29 Z1468 29),Z5220,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6244,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7192 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4780 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1639,(R Z5483 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2557 113),Z6410,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7450 u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7486 u80 80),(R u65 Z25 65)⟩,⟨Z982,(R Z4827 u8 8),Z982,Z982⟩,⟨(R Z1735 u36 36),(R Z5561 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2614 113),(R Z6454 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨Z1193,Z4980,Z1193,Z1193⟩,⟨(R u40 Z2032 40),(R Z5962 u68 68),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u63 Z2807 63),(R Z6597 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z508 u78 78),Z4196,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1374,(R (R Z5123 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u60 Z2261 60),Z6126,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3054 60),(R (R Z6822 u68 68) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4630 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5263,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2484 u80 80),(R Z6300 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3357,Z7287,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7625,(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R (R Z4861 u8 8) u36 36),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R Z5617 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R Z6488 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4050 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1254,(R Z5021 u103 103),Z1254,Z1254⟩,⟨Z2152,(R Z5996 u68 68),Z2152,Z2152⟩,⟨(R u40 Z2852 40),Z6658,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z543,(R Z4338 u103 103),Z543,Z543⟩,⟨Z1407,(R (R Z5146 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z6180,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6939 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z776,(R (R Z4741 u8 8) u36 36),Z776,Z776⟩,⟨(R u93 Z1535 93),Z5419,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3470,(R Z7394 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3771,Z7712,(R u1 Z102 1)⟩,⟨Z1119,(R (R Z4908 u14 14) u78 78),Z1119,Z1119⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5683 u103 103),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2760,Z6524,Z2760,Z2760⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4130 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,(R (R Z5066 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2179,Z6034,Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z6692,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,Z4406,Z567,Z567⟩,⟨(R u60 Z1432 60),(R (R Z5173 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2325 109),Z6218,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,(R Z7127 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4763 u8 8) u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5455,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,(R (R Z7430 u80 80) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z194,Z3826,(R Z7836 u64 64),Z194⟩,⟨Z1149,Z4930,Z1149,Z1149⟩,⟨Z1968,(R (R Z5764 u36 36) u103 103),Z1968,Z1968⟩,⟨Z2781,Z6560,Z2781,Z2781⟩⟩,⟨⟨Z455,(R (R Z4155 u14 14) u78 78),Z455,Z455⟩,⟨Z1348,(R (R Z5103 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u107 Z2229 107),Z6082,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2991,(R Z6760 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z583,Z4494,Z583,Z583⟩,⟨(R u29 Z1473 29),Z5230,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z6256,Z2382,Z2382⟩,⟨(R Z3316 u124 124),(R Z7199 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z927,(R Z4804 u8 8),Z927,Z927⟩,⟨(R Z1655 u80 80),Z5512,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z6422,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,(R Z7459 u80 80),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7471 u80 80),(R u1 Z8 1)⟩,⟨(R Z957 u20 20),(R Z4811 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6432,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,Z7846,(R u65 Z227 65)⟩,⟨Z1161,(R Z4956 u36 36),Z1161,Z1161⟩,⟨(R Z1974 u104 104),(R Z5792 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,Z6576,Z2786,Z2786⟩⟩,⟨⟨Z483,(R (R (R Z4160 u14 14) u78 78) u103 103),Z483,Z483⟩,⟨Z1356,(R (R Z5108 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u107 Z2235 107),Z6092,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2996 u124 124),(R Z6776 u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z594,Z4538,Z594,Z594⟩,⟨(R u93 Z1485 93),Z5240,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6274,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3328,(R Z7231 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7520,(R u65 Z31 65)⟩,⟨(R u84 Z1030 84),(R (R Z4839 u8 8) u36 36),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1751,(R Z5588 u36 36),Z1751,Z1751⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6468 u88 88),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨(R Z1198 u88 88),(R Z4994 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R (R Z2053 u8 8) u36 36) 40),(R Z5974 u68 68),(R u40 (R (R Z2053 u8 8) u36 36) 40),(R u40 (R (R Z2053 u8 8) u36 36) 40)⟩,⟨(R Z2835 u127 127),Z6634,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z513,Z4234,Z513,Z513⟩,⟨Z1380,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1380,Z1380⟩,⟨(R u107 Z2273 107),Z6146,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u60 Z3062 60),(R Z6863 u68 68),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4643 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5275 u36 36),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),(R Z6314 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,(R Z7296 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7637 u88 88),(R u65 Z69 65)⟩,⟨Z1096,(R Z4872 u8 8),Z1096,Z1096⟩,⟨(R u107 Z1800 107),(R Z5628 u103 103),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2742,Z6498,Z2742,Z2742⟩⟩,⟨⟨Z328,Z4070,Z328,Z328⟩,⟨(R u93 Z1281 93),(R Z5034 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,(R Z6010 u68 68),Z2160,Z2160⟩,⟨Z2867,Z6668,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z548 107),Z4362,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R (R (R Z5153 u14 14) u36 36) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6190,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7033 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4749 u8 8),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u29 Z1556 29),(R Z5433 u36 36),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6358,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R Z7408 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,Z7725,(R u65 Z127 65)⟩,⟨Z1138,(R (R (R Z4913 u14 14) u78 78) u103 103),Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z5721,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z6534,Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4137 u14 14) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1330,(R (R Z5089 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2185,Z6050,Z2185,Z2185⟩,⟨Z2953,Z6704,Z2953,Z2953⟩⟩,⟨⟨Z572,Z4434,Z572,Z572⟩,⟨Z1445,(R (R Z5188 u14 14) u78 78),Z1445,Z1445⟩,⟨(R u45 Z2331 45),(R Z6232 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7173 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4771 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1623,(R Z5469 u36 36),Z1623,Z1623⟩,⟨(R u113 Z2550 113),Z6396,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,(R Z7437 u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7477 u80 80),(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R (R Z4816 u8 8) u36 36),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5546 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6440,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,Z3866,(R Z7850 u64 64),Z244⟩,⟨Z1170,Z4964,Z1170,Z1170⟩,⟨(R u40 Z1983 40),(R Z5821 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2795 63),Z6584,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z495,(R (R Z4171 u14 14) u78 78),Z495,Z495⟩,⟨Z1360,(R (R Z5115 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u107 Z2239 107),Z6102,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6786 u68 68) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4558 u36 36) u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1489 93),Z5247,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6284,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3335,Z7245,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7552,(R u1 Z37 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R Z4847 u8 8),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1755,Z5601,Z1755,Z1755⟩,⟨(R u84 Z2667 84),(R Z6476 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z3978 u8 8) u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1205,Z5005,Z1205,Z1205⟩,⟨(R u109 (R u107 Z2110 107) 109),(R (R Z5982 u68 68) u88 88),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6644,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z533,Z4318,Z533,Z533⟩,⟨Z1384,(R (R Z5136 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2281,Z6156,Z2281,Z2281⟩,⟨(R u60 Z3072 60),(R Z6876 u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z748,Z4714,Z748,Z748⟩,⟨(R u29 Z1507 29),(R Z5285 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R Z6328 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3427,(R Z7302 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7680 u88 88),Z88⟩,⟨Z1107,(R (R Z4881 u8 8) u103 103),Z1107,Z1107⟩,⟨Z1847,(R Z5667 u36 36),Z1847,Z1847⟩,⟨Z2750,Z6510,Z2750,Z2750⟩⟩,⟨⟨Z334,(R Z4091 u103 103),Z334,Z334⟩,⟨(R u93 Z1293 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2166,(R Z6018 u68 68),Z2166,Z2166⟩,⟨(R Z2888 u88 88),Z6676,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z555,Z4376,Z555,Z555⟩,⟨(R u60 Z1417 60),(R (R Z5160 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),Z6200,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3196,(R Z7080 u80 80),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4755 u8 8) u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5439,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),Z6368,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,(R Z7416 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3810,Z7789,(R Z139 u68 68)⟩,⟨(R Z1142 u88 88),(R (R Z4919 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1937 40),(R Z5730 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2774,Z6546,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4143 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R (R Z5093 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u107 Z2217 107),Z6058,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u60 Z2962 60),(R Z6712 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z576,Z4450,Z576,Z576⟩,⟨(R u84 Z1453 84),(R Z5214 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2356 109),Z6238,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3306,(R Z7189 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u84 Z920 84),(R Z4775 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1630 u64 64),Z5477,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2554 113),(R Z6404 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3559,(R Z7442 u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7482 u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R Z4822 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1730,Z5552,Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R Z6448 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3875,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1187,Z4974,Z1187,Z1187⟩,⟨Z1993,(R Z5956 u68 68),Z1993,Z1993⟩,⟨(R u63 Z2802 63),Z6592,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z505,(R (R Z4176 u14 14) u78 78),Z505,Z505⟩,⟨Z1368,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1368,Z1368⟩,⟨(R u60 Z2254 60),Z6116,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u107 Z3041 107),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4608,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5258 u36 36),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2467,(R Z6294 u80 80),Z2467,Z2467⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R Z7574 u88 88),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R Z4852 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,(R Z5610 u36 36),Z1761,Z1761⟩,⟨(R u49 Z2682 49),(R Z6482 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,(R Z3994 u8 8),Z314,Z314⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5014 u36 36),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2145,(R Z5990 u68 68),Z2145,Z2145⟩,⟨(R u40 Z2846 40),(R Z6652 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z539,(R Z4331 u36 36),Z539,Z539⟩,⟨Z1395,(R (R Z5141 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z6172,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6902 u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4737 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1530 93),Z5294,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R Z6342 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,(R (R Z7342 u64 64) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R Z7685 u88 88),(R u1 Z92 1)⟩,⟨Z1114,(R (R Z4904 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R Z1866 u68 68) u104 104),Z5678,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2756,Z6518,Z2756,Z2756⟩⟩,⟨⟨(R Z348 u103 103),Z4114,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1309,(R (R (R Z5063 u14 14) u36 36) u78 78),Z1309,Z1309⟩,⟨Z2176,(R (R Z6026 u64 64) u68 68),Z2176,Z2176⟩,⟨(R (R Z2892 u88 88) u104 104),Z6684,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z559,(R Z4390 u103 103),Z559,Z559⟩,⟨Z1425,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2322 109),Z6212,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R Z7107 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4759 u8 8) u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5449,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z6380,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3527,(R (R Z7423 u80 80) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3818,Z7830,(R (R Z165 u20 20) u36 36)⟩,⟨Z1146,(R Z4927 u36 36),Z1146,Z1146⟩,⟨Z1957,(R Z5757 u36 36),Z1957,Z1957⟩,⟨Z2778,Z6554,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4151 u14 14) u36 36) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5098 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u107 Z2223 107),Z6074,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2982,(R Z6753 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z580,(R Z4475 u36 36),Z580,Z580⟩,⟨(R u29 Z1469 29),Z5222,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),(R Z6246 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7195 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4782 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1645,(R Z5484 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2558 113),Z6412,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R Z7451 u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R (R Z7487 u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z988,(R (R Z4830 u8 8) u103 103),Z988,Z988⟩,⟨(R Z1736 u36 36),(R Z5562 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2615 113),(R Z6456 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1194,(R Z4981 u36 36),Z1194,Z1194⟩,⟨(R u40 Z2033 40),(R Z5964 u68 68),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2810,(R Z6598 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z509,Z4202,Z509,Z509⟩,⟨Z1375,(R (R Z5125 u14 14) u78 78),Z1375,Z1375⟩,⟨(R (R Z2264 u36 36) u43 43),Z6130,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u60 Z3055 60),(R (R Z6824 u68 68) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4633 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),Z5266,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6302 u80 80) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3359,Z7288,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z61,Z3710,(R Z7629 u64 64),Z61⟩,⟨(R u93 Z1082 93),(R (R Z4863 u8 8) u36 36),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5618,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u113 Z2714 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4051 u14 14) u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1255 29),Z5025,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2154,(R Z6002 u68 68),Z2154,Z2154⟩,⟨Z2853,Z6660,Z2853,Z2853⟩⟩,⟨⟨Z544,(R Z4340 u103 103),Z544,Z544⟩,⟨Z1408,(R (R (R Z5148 u14 14) u36 36) u78 78),Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z6182,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6942 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z783,(R Z4742 u8 8),Z783,Z783⟩,⟨(R Z1552 u78 78),(R Z5421 u36 36),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2511 113),Z6350,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3471,(R (R Z7399 u80 80) u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,Z7715,(R u1 Z103 1)⟩,⟨Z1120,(R (R Z4909 u14 14) u78 78),Z1120,Z1120⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5708 u36 36),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2762,Z6525,Z2762,Z2762⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4132 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,(R (R Z5068 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2180,Z6038,Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z6694,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4408,Z568,Z568⟩,⟨Z1440,(R (R Z5174 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6220,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,Z7138,Z3209,Z3209⟩⟩,⟨⟨Z883,(R (R (R Z4764 u8 8) u14 14) u78 78),Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5456 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6388,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3538,(R (R Z7431 u80 80) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R Z7839 u64 64),(R u1 Z195 1)⟩,⟨Z1154,Z4932,Z1154,Z1154⟩,⟨Z1969,(R (R Z5766 u36 36) u103 103),Z1969,Z1969⟩,⟨Z2782,Z6562,Z2782,Z2782⟩⟩,⟨⟨Z459,(R (R Z4156 u14 14) u78 78),Z459,Z459⟩,⟨Z1349,(R (R Z5104 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u107 Z2230 107),Z6084,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2992,(R Z6761 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z584,Z4498,Z584,Z584⟩,⟨(R u29 Z1475 29),Z5231,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2384 45),Z6258,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,(R Z7200 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z934,(R (R Z4805 u8 8) u103 103),Z934,Z934⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5522 u36 36),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),Z6424,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3589,(R (R Z7460 u64 64) u80 80),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38982 ok38982)
