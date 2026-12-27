import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s18164 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9297942725255005323292) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 134153707094086) (lf 100617059360903) (lf 100617059360903)) (lf 1071971074081079438) (lf 3391789)) (node (node (lf 9597722763) (lf 918821191845249054) (lf 9597722763) (lf 9597722763)) (lf 16040583343) (lf 14832738461) (lf 107212048171024)) (node (node (lf 1225023080250851340) (lf 963865983540789294) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1515577) (lf 15638249640) (lf 548928)) (node (node (lf 31337759301653) (lf 13690830920) (lf 31337759301653) (lf 31337759301653)) (lf 565315) (lf 7986815033) (lf 6715326495137909162008))) (node (node (node (lf 2483101701) (lf 963856087936139292) (lf 2483101701) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 129753378816036) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 16309215443) (lf 3522881)) (node (node (lf 86321394720907) (lf 92365419708456) (lf 86321394720907) (lf 86321394720907)) (lf 12148170899) (lf 1585320401323098192) (lf 756694358199435294)) (node (node (lf 29139004465171) (lf 819754093060210740) (lf 29139004465171) (lf 29139004465171)) (lf 35737953443865) (lf 130307900154029) (lf 1335392)) (node (node (lf 1279055281468375052) (lf 127552476479496) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 15503909063) (lf 25636552814) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 6715371534432717832222) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 127556503011396) (lf 15772000427) (lf 15772000427)) (lf 9076798001593970114710) (lf 3473761)) (node (node (lf 6346382602072256233604) (lf 9297969755648862617644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 134702591025301) (lf 7047258181) (lf 783720904101576748)) (node (node (lf 810731505810817156) (lf 12080382004) (lf 810731505810817156) (lf 810731505810817156)) (lf 172627352502314) (lf 7449976937) (lf 5829873768000938803216)) (node (node (lf 122058542669966) (lf 1146892) (lf 122058542669966) (lf 122058542669966)) (lf 1679563) (lf 3195149) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 9297969747952281223198) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 1558297154291384394) (lf 3416479)) (node (node (lf 9731956871) (lf 11543511084) (lf 9731956871) (lf 9731956871)) (lf 11437512781245968695334) (lf 7047274535) (lf 12080930868)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 8389107757) (lf 138554908754100) (lf 9297978747454954586128)) (node (node (lf 95119098552453) (lf 129752439291926) (lf 95119098552453) (lf 95119098552453)) (lf 8117504253868195217548) (lf 3522845) (lf 756690505747988508)))) (node (node (node (node (lf 1204357) (lf 7896017197248293535772) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1704016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1712209) (lf 3195187)) (node (node (lf 15944059559947) (lf 138549069316126) (lf 15944059559947) (lf 15944059559947)) (lf 11745468561) (lf 794719) (lf 878288799225069596)) (node (node (lf 9731940489) (lf 11677532206) (lf 9731940489) (lf 9731940489)) (lf 3825655861) (lf 15906726091) (lf 589859)) (node (node (lf 10330573028832560971784) (lf 117661435084876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1614019) (lf 7852466233) (lf 711652310450946072))) (node (node (node (lf 4630618117) (lf 85768350007324) (lf 4630618117) (lf 4630618117)) (node (lf 15637749927) (lf 114361557975096) (lf 15637749927) (lf 15637749927)) (lf 65426915254295) (lf 3342661)) (node (node (lf 112710479093899) (lf 138549740404776) (lf 112710479093899) (lf 112710479093899)) (lf 1482805) (lf 1876163) (lf 10603749406)) (node (node (lf 10182728842672787832836) (lf 98960878862388) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 101717107974313) (lf 139104127393965) (lf 16912449603)) (node (node (lf 120956816359564) (lf 7969876220142187741192) (lf 120956816359564) (lf 120956816359564)) (lf 48933166964805) (lf 3195139) (lf 819738701508034584))) (node (node (node (lf 1006706695) (lf 94568603549726) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 118761215164496) (lf 1417261) (lf 1417261)) (lf 53332287348761) (lf 3285391)) (node (node (lf 1171471) (lf 819749696624312364) (lf 1171471) (lf 1171471)) (lf 9002857885867424759956) (lf 7852564517) (lf 107213927022636)) (node (node (lf 17044108140563) (lf 100060390490166) (lf 17044108140563) (lf 17044108140563)) (lf 1564851) (lf 202317522370640) (lf 85771570872336)) (node (node (lf 352291) (lf 101164599672846) (lf 352291) (lf 352291)) (lf 1679437) (lf 3408145) (lf 6715326497336932417564))) (node (node (node (lf 22541666230281) (lf 86866250956830) (lf 22541666230281) (lf 22541666230281)) (lf 61026049810471) (lf 1827027) (lf 3359103)) (node (node (lf 96217938911371) (lf 1135001672419639340) (lf 96217938911371) (lf 96217938911371)) (lf 135802102669491) (lf 16577798375) (lf 12215148598)) (node (node (lf 100615582834823) (lf 112155286896704) (lf 100615582834823) (lf 100615582834823)) (lf 16980091061) (lf 974963) (lf 112159850332176)) (node (node (lf 8412526040113757855906) (lf 107764488110136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8707854109071898083468) (lf 3490079) (lf 774704902110019612)))) (node (node (node (node (lf 1204359) (lf 819740898920677404) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 1900648) (lf 31338833174565) (lf 31338833174565)) (lf 53331750395921) (lf 3359035)) (node (node (lf 24740957921293) (lf 6420241649148895789096) (lf 24740957921293) (lf 24740957921293)) (lf 11678351528) (lf 778271) (lf 89620667170844)) (node (node (lf 936828446616682632) (lf 918829987938271278) (lf 936828446616682632) (lf 936828446616682632)) (lf 3825655849) (lf 8389501035) (lf 138551552344136)) (node (node (lf 119309428007049) (lf 9298122895628379537484) (lf 119309428007049) (lf 119309428007049)) (lf 11953940559313576148996) (lf 1711436585663037500) (lf 6420241640352802766872))) (node (node (node (lf 9463472261) (lf 918820092333621276) (lf 9463472261) (lf 9463472261)) (node (lf 15637749897) (lf 129754720993336) (lf 15637749897) (lf 15637749897)) (lf 135804250415255) (lf 3539277)) (node (node (lf 112709673787525) (lf 783720897457799212) (lf 112709673787525) (lf 112709673787525)) (lf 64324987412501) (lf 1892547) (lf 783718697226534947)) (node (node (lf 99516339626131) (lf 98962489475124) (lf 99516339626131) (lf 99516339626131)) (lf 833265998702641304) (lf 1135037413930401964) (lf 5756068777307456864272)) (node (node (lf 1302559) (lf 8560181037701221892104) (lf 1302559) (lf 1302559)) (lf 57730333745223) (lf 3293443) (lf 83569326686232))) (node (node (node (lf 4764852231) (lf 783713201413275678) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 134156257230956) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 6510288921) (lf 3482023)) (node (node (lf 25840603750407) (lf 94564442964012) (lf 25840603750407) (lf 25840603750407)) (lf 1499191) (lf 15638241445) (lf 94568939520044)) (node (node (lf 47832447000599) (lf 100062001102902) (lf 47832447000599) (lf 47832447000599)) (lf 4362575925) (lf 16443662547) (lf 783705504295010320)) (node (node (lf 1400995) (lf 127553281785876) (lf 1400995) (lf 1400995)) (lf 100344827939109294114947084) (lf 3277077) (lf 7895918118056491204636))) (node (node (node (lf 84122371432581) (lf 86867861569566) (lf 84122371432581) (lf 84122371432581)) (lf 1360147563759878158) (lf 1810525) (lf 3473791)) (node (node (lf 10671480967) (lf 7896017207143898185774) (lf 10671480967) (lf 10671480967)) (lf 101717107859607) (lf 16577781927) (lf 100066497658934)) (node (node (lf 100615985488007) (lf 13690830912) (lf 100615985488007) (lf 100615985488007)) (lf 12819292335) (lf 135805189939383) (lf 138548129792016)) (node (node (lf 1368103) (lf 108864805060676) (lf 1368103) (lf 1368103)) (lf 16040845521) (lf 3162407) (lf 774704904257503260)))) (node (node (node (node (lf 1335435) (lf 819740900531290140) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 2015350) (lf 57727112241161) (lf 57727112241161)) (lf 5436416017) (lf 3408193)) (node (node (lf 42333143932933) (lf 810740298346299432) (lf 42333143932933) (lf 42333143932933)) (lf 1466419) (lf 12986944728738600517712) (lf 10469531676)) (node (node (lf 14161207443) (lf 963865984212058158) (lf 14161207443) (lf 14161207443)) (lf 4362543157) (lf 7315497005) (lf 1135019267223158860)) (node (node (lf 7969822186296669536392) (lf 16912449632) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1026932878448541828) (lf 139104597278908) (lf 95667712540696))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (node (lf 3020251147) (lf 7969885260326791331908) (lf 3020251147) (lf 3020251147)) (lf 8191327264458147414166) (lf 3318163)) (node (node (lf 95118293049477) (lf 9297942734051098345516) (lf 95118293049477) (lf 95118293049477)) (lf 93089501971846011145191444) (lf 1925283) (lf 918826693899681832)) (node (node (lf 99516339626117) (lf 112162266251316) (lf 99516339626117) (lf 99516339626117)) (lf 101716906541208) (lf 909359) (lf 7526956208386795044880)) (node (node (lf 157236471259150) (lf 127552476479496) (lf 157236471259150) (lf 157236471259150)) (lf 57730333745221) (lf 3547567) (lf 7896125281440327368728))) (node (node (node (lf 10134560903) (lf 7527082316872943042590) (lf 10134560903) (lf 10134560903)) (lf 11611234445) (lf 1777816) (lf 3187075)) (node (node (lf 9961448981879698046982) (lf 7896125292435443646508) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 65424633258023) (lf 16443547813) (lf 918829992434565166)) (node (node (lf 84023517546404981246148614) (lf 918834385984782390) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4094074925) (lf 139104664576181) (lf 98965710602256)) (node (node (lf 88255274414894044227608610) (lf 129752305074196) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 121510062301325) (lf 3375389) (lf 6420223628153316507676))) (node (node (node (lf 756683911430455428) (lf 86867861635102) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452267) (lf 8389369933) (lf 918841536031588368)) (node (node (lf 1187857) (lf 819750796135940142) (lf 1187857) (lf 1187857)) (lf 9076653869361651925142) (lf 7047028777) (lf 13086818368)) (node (node (lf 6715326495144419672198) (lf 786496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 175926223011896) (lf 135805122822326) (lf 7895909108658213191704)) (node (node (lf 88859811120685952352403462) (lf 1605700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040648847) (lf 3326247) (lf 7527055294175667142684))))) (node (node (node (node (node (lf 155655) (lf 810733699129049116) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 1622086) (lf 127005875364007) (lf 127005875364007)) (lf 1071978771065159822) (lf 3457325)) (node (node (lf 11476787339) (lf 9298077834343338311710) (lf 11476787339) (lf 11476787339)) (lf 16040452239) (lf 16980353181) (lf 10201096216)) (node (node (lf 1225023080250834952) (lf 95663954591790) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 35737953558581) (lf 15638233256) (lf 10939531328)) (node (node (lf 48929945346069) (lf 112156629106760) (lf 48929945346069) (lf 48929945346069)) (lf 581699) (lf 7986683961) (lf 7526983234382605828120))) (node (node (node (lf 4630585349) (lf 85768349941788) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 101166210285606) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 14430134419) (lf 3547567)) (node (node (lf 95117487743115) (lf 92365419773992) (lf 95117487743115) (lf 95117487743115)) (lf 12282388627) (lf 1892581) (lf 774708756708950046)) (node (node (lf 29139004497941) (lf 7527091336166825705524) (lf 29139004497941) (lf 29139004497941)) (lf 4362543145) (lf 139104127590605) (lf 786499)) (node (node (lf 1279072875734867988) (lf 1114120) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 14430036103) (lf 25636552798) (lf 810731502253277208))) (node (node (node (lf 13221798021) (lf 756691603112132638) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 8560262136579375169606) (lf 11745452171) (lf 11745452171)) (lf 1777753) (lf 3490145)) (node (node (lf 7526974222789667537028) (lf 819749694476828716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 134702322458773) (lf 7047258149) (lf 810742501865848876)) (node (node (lf 810733704834072708) (lf 138550545711156) (lf 810733704834072708) (lf 810733704834072708)) (lf 1564861) (lf 7449976913) (lf 6346382602065745772560)) (node (node (lf 999903581552427150) (lf 101164465455116) (lf 999903581552427150) (lf 999903581552427150)) (lf 15772262603) (lf 3162383) (lf 963853889584152600))) (node (node (node (lf 11208417415) (lf 819741997895434270) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1827037) (lf 3473789)) (node (node (lf 96217938927759) (lf 138550008840236) (lf 96217938927759) (lf 96217938927759)) (lf 11437512781245968695318) (lf 7986798663) (lf 13087703092)) (node (node (lf 87421443301511) (lf 963870382258569270) (lf 87421443301511) (lf 87421443301511)) (lf 8389107741) (lf 134706416615604) (lf 9664200720)) (node (node (lf 99517145063557) (lf 1343524) (lf 99517145063557) (lf 99517145063557)) (lf 8707800064226900869260) (lf 3359007) (lf 6420241642551826022428)))) (node (node (node (node (lf 1335429) (lf 810733701276532764) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 127557845188696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 53331750395977) (lf 3391797)) (node (node (lf 24740957888523) (lf 963857188119035934) (lf 24740957888523) (lf 24740957888523)) (lf 11745435793) (lf 6510338079) (lf 756694358065217564)) (node (node (lf 114908697043081) (lf 1135002771931070510) (lf 114908697043081) (lf 114908697043081)) (lf 35737953558569) (lf 15906726059) (lf 589891)) (node (node (lf 101715094462601) (lf 13690994764) (lf 101715094462601) (lf 101715094462601)) (lf 1630403) (lf 1693418338862825528) (lf 6641584554839210524696))) (node (node (node (lf 2483200005) (lf 1134992876326420508) (lf 2483200005) (lf 2483200005)) (node (lf 12416524453) (lf 9076770962947600744504) (lf 12416524453) (lf 12416524453)) (lf 103367511432038939215052822) (lf 3227975)) (node (node (lf 112711552835723) (lf 963862685677174824) (lf 112711552835723) (lf 112711552835723)) (lf 31339638579237) (lf 1876131) (lf 13087522846)) (node (node (lf 10182836929063844724740) (lf 918833285130879028) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 101717107974297) (lf 1135037413930598604) (lf 16913031292)) (node (node (lf 120958896808084) (lf 8560172030501967134728) (lf 120958896808084) (lf 120958896808084)) (lf 57729259987013) (lf 3219847) (lf 9297978751853001097240))) (node (node (node (lf 2617319431) (lf 7895981169550786134046) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 127557845188696) (lf 24741897609229) (lf 24741897609229)) (lf 5973401625) (lf 3375473)) (node (node (lf 17043571204103) (lf 9297978762848117375020) (lf 17043571204103) (lf 17043571204103)) (lf 9002839869819446395028) (lf 6778560549) (lf 918828892922937388)) (node (node (lf 17044108140551) (lf 918834384642506806) (lf 17044108140551) (lf 17044108140551)) (lf 1564843) (lf 202317522337872) (lf 86871082516496)) (node (node (lf 417827) (lf 101165002326036) (lf 417827) (lf 417827)) (lf 59928820162573) (lf 3457297) (lf 711654507326717980))) (node (node (node (lf 79791760605869319544422404) (lf 918821190502973470) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 61026049777679) (lf 1827019) (lf 3383707)) (node (node (lf 10671480971) (lf 6715425586424339398702) (lf 10671480971) (lf 10671480971)) (lf 105015777091751) (lf 16577847527) (lf 13087719478)) (node (node (lf 118207768879239) (lf 589888) (lf 118207768879239) (lf 118207768879239)) (lf 12684992669) (lf 974935) (lf 9298077826646756917264)) (node (node (lf 8412490009117514285188) (lf 108863999754296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027415751) (lf 3522847) (lf 7527046286976412385308)))) (node (node (node (node (lf 1335431) (lf 7527091322972686172188) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1933420) (lf 22542605918217) (lf 22542605918217)) (lf 5436448785) (lf 3391803)) (node (node (lf 42333143965709) (lf 774711501327269928) (lf 42333143965709) (lf 42333143965709)) (lf 11678351504) (lf 1827031) (lf 107212853280796)) (node (node (lf 1543675923) (lf 117659421818926) (lf 1543675923) (lf 1543675923)) (lf 3825655833) (lf 8389501029) (lf 13690830915)) (node (node (lf 828746454143238280) (lf 1135019264605683788) (lf 828746454143238280) (lf 828746454143238280)) (lf 11953940561512599404548) (lf 1711436585662906428) (lf 94568200896536))) (node (node (node (lf 10000343173) (lf 9298077833243826683932) (lf 10000343173) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 130854232637496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 135804116164807) (lf 3424599)) (node (node (lf 95118293082253) (lf 95669054717996) (lf 95118293082253) (lf 95118293082253)) (lf 31339638464533) (lf 1892515) (lf 783718705078321192)) (node (node (lf 86321931657349) (lf 1135006070465888308) (lf 86321931657349) (lf 86321931657349)) (lf 101717040857256) (lf 1135037413527748780) (lf 6420151563962208682000)) (node (node (lf 157232243326990) (lf 108860778528776) (lf 157232243326990) (lf 157232243326990)) (lf 48933166964745) (lf 3449251) (lf 1134990677303099416))) (node (node (node (lf 2617434119) (lf 95668115193886) (lf 2617434119) (lf 2617434119)) (lf 11068532857727317475340) (lf 5973286937) (lf 3252619)) (node (node (lf 9961448974183116652550) (lf 11543314476) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 31339772796951) (lf 16443613413) (lf 107213927219244)) (node (node (lf 47832447049751) (lf 1135007169977516086) (lf 47832447049751) (lf 47832447049751)) (lf 4362575917) (lf 16443662515) (lf 7527055287578597376016)) (node (node (lf 1466531) (lf 1212436) (lf 1466531) (lf 1466531)) (lf 100344827939109294114897932) (lf 3211543) (lf 711654509474201628))) (node (node (node (lf 92919001325701) (lf 1134993975837982750) (lf 92919001325701) (lf 92919001325701)) (lf 1360147563759845390) (lf 6510321741) (lf 3506559)) (node (node (lf 11745222791) (lf 810743596881182766) (lf 11745222791) (lf 11745222791)) (lf 100617327796375) (lf 15503777959) (lf 100062001127478)) (node (node (lf 118208171532423) (lf 963882476215304256) (lf 118208171532423) (lf 118208171532423)) (lf 12819292319) (lf 135805928259798) (lf 6715317487938654404632)) (node (node (lf 30239724216359) (lf 114362363281476) (lf 30239724216359) (lf 30239724216359)) (lf 16040730767) (lf 3211559) (lf 9297933718055750565916)))) (node (node (node (node (lf 1597579) (lf 9297978754052024352796) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 91270471270436) (lf 31338833158153) (lf 31338833158153)) (lf 6510223377) (lf 3440961)) (node (node (lf 42334217805837) (lf 819747497601056808) (lf 42334217805837) (lf 42334217805837)) (lf 3691421747) (lf 1585320401457348696) (lf 13087506460)) (node (node (lf 945853788350218387) (lf 9298122879135705120814) (lf 945853788350218387) (lf 945853788350218387)) (lf 31339638497305) (lf 68726792233005) (lf 1135019269370642508)) (node (node (lf 972878684850667656) (lf 1135024762163822678) (lf 972878684850667656) (lf 972878684850667656)) (lf 125357547602052) (lf 139104060407996) (lf 783709904489005080))) (node (node (node (lf 11074117765) (lf 963856088607408156) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 8560181070686570725444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9076798002144061571222) (lf 3375457)) (node (node (lf 112710479093893) (lf 810742495222071340) (lf 112710479093893) (lf 112710479093893)) (lf 93091568025198314593337364) (lf 1990851) (lf 92369916264488)) (node (node (lf 6641530511650192507012) (lf 918833286473154612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 499763) (lf 16040943791) (lf 83572547584016)) (node (node (lf 104464276177038) (lf 129751499767816) (lf 104464276177038) (lf 104464276177038)) (lf 48933166948361) (lf 3211529) (lf 918817893310365720))) (node (node (node (lf 11208302727) (lf 98966650126366) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 778333) (lf 3219847)) (node (node (lf 87420906365067) (lf 918828888426643500) (lf 87420906365067) (lf 87420906365067)) (lf 65424633258007) (lf 15369543845) (lf 11678277678)) (node (node (lf 84023517546408279848181766) (lf 9298077847537477845046) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 4094074909) (lf 139104664461493) (lf 9297969740255699828752)) (node (node (lf 88255274414891845003001860) (lf 127553416003606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 130306155323533) (lf 3391773) (lf 756690503600504860))) (node (node (node (lf 756688309946753158) (lf 1134993975838048286) (lf 756688309946753158) (lf 756688309946753158)) (lf 12819226791) (lf 6241755165) (lf 10939924496)) (node (node (lf 9346855575561) (lf 95662343979054) (lf 9346855575561) (lf 9346855575561)) (lf 9076626847213796245654) (lf 15638249700) (lf 112161125400640)) (node (node (lf 7896026202252887867526) (lf 16912449600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 175926223011896) (lf 7986913385) (lf 702645111196188696)) (node (node (lf 100617059377319) (lf 114362497499206) (lf 100617059377319) (lf 100617059377319)) (lf 16040845455) (lf 3457321) (lf 95667980976156))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527082315773431414812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 118761215164496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1071978771065127054) (lf 3359023)) (node (node (lf 909820592747806859) (lf 117658348077086) (lf 909820592747806859) (lf 909820592747806859)) (lf 8781505959233624260750) (lf 1826911) (lf 107212585041944)) (node (node (lf 9731956877) (lf 1135002771931004974) (lf 9731956877) (lf 9731956877)) (lf 31339772813353) (lf 7315742763) (lf 13087014976)) (node (node (lf 48932092846103) (lf 786504) (lf 48932092846103) (lf 48932092846103)) (lf 614467) (lf 7852597337) (lf 86871619387416))) (node (node (node (lf 1409392645) (lf 1134992876326354972) (lf 1409392645) (lf 1409392645)) (node (lf 12416524455) (lf 127554489745446) (lf 12416524455) (lf 12416524455)) (lf 1089988771729391762) (lf 3195205)) (node (node (lf 112709673787531) (lf 918826689403387944) (lf 112709673787531) (lf 112709673787531)) (lf 16308953267) (lf 1925349) (lf 107212987498526)) (node (node (lf 29139004465157) (lf 7896026217641687826484) (lf 29139004465157) (lf 29139004465157)) (lf 4362543129) (lf 139104127590573) (lf 1597536)) (node (node (lf 1279072875734867980) (lf 101164197019656) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1035945575395639430) (lf 25636487262) (lf 9297969744653746339864))) (node (node (node (lf 7231862348606289805445) (lf 756691605259616286) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 118760544075846) (lf 15772016811) (lf 15772016811)) (lf 53332287348809) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 100067101294636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 6936804533563976614036) (lf 7315693637) (lf 819749693805658147)) (node (node (lf 810733705035423876) (lf 963869282746941492) (lf 810733705035423876) (lf 810733705035423876)) (lf 1548467) (lf 7449944145) (lf 702640711002193936)) (node (node (lf 303139) (lf 129751768203276) (lf 303139) (lf 303139)) (lf 13758980235) (lf 3244303) (lf 1134990677303361560))) (node (node (node (lf 13355901063) (lf 100066161770526) (lf 13355901063) (lf 13355901063)) (lf 8707709974640019669132) (lf 1810643) (lf 3506557)) (node (node (lf 10671497359) (lf 963864884700430380) (lf 10671497359) (lf 10671497359)) (lf 101717107957927) (lf 7986798631) (lf 107214464090164)) (node (node (lf 100615985504407) (lf 9298122883533751631926) (lf 100615985504407) (lf 100615985504407)) (lf 12685058221) (lf 138554908639412) (lf 918813493921644560)) (node (node (lf 99517413499013) (lf 101166210285606) (lf 99517413499013) (lf 99517413499013)) (lf 8707854109071898132620) (lf 3408159) (lf 6641602571436743295004)))) (node (node (node (node (lf 1597573) (lf 9297969746852769595420) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1769560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436448841) (lf 3359031)) (node (node (lf 42333143932939) (lf 9298122870339612098590) (lf 42333143932939) (lf 42333143932939)) (lf 11611218065) (lf 778327) (lf 774708756574732316)) (node (node (lf 14026940557) (lf 112161863598126) (lf 14026940557) (lf 14026940557)) (lf 35737953558553) (lf 1071986469458493610) (lf 1597512)) (node (node (lf 119307280507017) (lf 138552156323916) (lf 119307280507017) (lf 119307280507017)) (lf 1663171) (lf 1693418338862694456) (lf 756688304577249304))) (node (node (node (lf 4630683653) (lf 112160655638556) (lf 4630683653) (lf 4630683653)) (node (lf 12416524425) (lf 118759604551736) (lf 12416524425) (lf 12416524425)) (lf 119311441748167) (lf 3342663)) (node (node (lf 86321394720901) (lf 1134999473396383784) (lf 86321394720901) (lf 86321394720901)) (lf 29140480991253) (lf 1925351) (lf 1135014319085289502)) (node (node (lf 86321931657363) (lf 12080119860) (lf 86321931657363) (lf 86321931657363)) (lf 101717107875993) (lf 1135037413930598572) (lf 138549404860512)) (node (node (lf 120958896808076) (lf 107761266884616) (lf 120958896808076) (lf 120958896808076)) (lf 40136939708425) (lf 3227907) (lf 10201071640))) (node (node (node (lf 1543626759) (lf 774706003769131038) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 135254426697816) (lf 59926403915789) (lf 59926403915789)) (lf 6510288969) (lf 3408241)) (node (node (lf 25840603766799) (lf 11543248940) (lf 25840603766799) (lf 25840603766799)) (lf 9002857884217955877012) (lf 15906709733) (lf 11543273516)) (node (node (lf 30238650343447) (lf 12214337590) (lf 30238650343447) (lf 30238650343447)) (lf 1466539) (lf 202317388120144) (lf 6641602564839673528336)) (node (node (lf 1351843) (lf 114359142055956) (lf 1351843) (lf 1351843)) (lf 59928551661581) (lf 3178773) (lf 7526983236581629083676))) (node (node (node (lf 84122371432583) (lf 10603724830) (lf 84122371432583) (lf 84122371432583)) (lf 1360112928808026126) (lf 1728715) (lf 3408255)) (node (node (lf 11745222795) (lf 7527082325669036064814) (lf 11745222795) (lf 11745222795)) (lf 105015777091735) (lf 16040911047) (lf 963877534855512118)) (node (node (lf 118209782161559) (lf 6443040832) (lf 118209782161559) (lf 118209782161559)) (lf 16980091053) (lf 974903) (lf 117657408552976)) (node (node (lf 8412526037914533249156) (lf 127555697705016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16040730823) (lf 3178789) (lf 94568469331996)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 1949806) (lf 57727112241189) (lf 57727112241189)) (lf 6510223433) (lf 3350935)) (node (node (lf 42334217707533) (lf 783718700582027304) (lf 42334217707533) (lf 42334217707533)) (lf 11678318736) (lf 14967038111) (lf 918841536836894748)) (node (node (lf 3422740499) (lf 11677728814) (lf 3422740499) (lf 3422740499)) (lf 35737953542185) (lf 8389501005) (lf 112161125564492)) (node (node (lf 972861642219094152) (lf 14362083414) (lf 972861642219094152) (lf 972861642219094152)) (lf 125907840311429) (lf 1711436585126035516) (lf 7895981166252251250712))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 134152767569976) (lf 1400875) (lf 1400875)) (lf 118211661586583) (lf 3391835)) (node (node (lf 112710479126669) (lf 7895990184446622285868) (lf 112710479126669) (lf 112710479126669)) (lf 64325255864341) (lf 1990891) (lf 819747502097350696)) (node (node (lf 99516339658901) (lf 918833285130944564) (lf 99516339658901) (lf 99516339658901)) (lf 101717040857240) (lf 1957999) (lf 6715299469142098378768)) (node (node (lf 1288081172555022350) (lf 8560262102494514708488) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 57729259986953) (lf 3482023) (lf 10201137176))) (node (node (node (lf 4765048839) (lf 7895990176750040891422) (lf 4765048839) (lf 4765048839)) (lf 11068532865973856059404) (lf 1777878) (lf 3424633)) (node (node (lf 9961448981879765196810) (lf 1135001672419442732) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 65424767508519) (lf 15906676933) (lf 1135001675037114412)) (node (node (lf 84023517438318590189256710) (lf 12214403126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362575901) (lf 2007157) (lf 95667175669776)) (node (node (lf 1351717) (lf 7969822183543728963604) (lf 1351717) (lf 1351717)) (lf 130306155323589) (lf 3277079) (lf 9297870667660967264284))) (node (node (node (lf 92919001391241) (lf 918821190503039006) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 8389402717) (lf 3539327)) (node (node (lf 11745353871) (lf 819750793988456494) (lf 11745353871) (lf 11745353871)) (lf 7010591510958326464662) (lf 860233) (lf 107214598307894)) (node (node (lf 118209782210711) (lf 112156629106752) (lf 118209782210711) (lf 118209782210711)) (lf 12819226783) (lf 135805928259766) (lf 702645109048705048)) (node (node (lf 88859811084653856798556166) (lf 118760409858116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624729743) (lf 3260711) (lf 6641611578635998052380)))) (node (node (node (node (lf 1335443) (lf 918820090991345692) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 101166076067876) (lf 57728185999397) (lf 57728185999397)) (lf 14027432081) (lf 3473729)) (node (node (lf 81000833945388945089052676) (lf 918826688061112360) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 92487031301390908245950482) (lf 1585320401457348688) (lf 89620667432988)) (node (node (lf 1220629) (lf 1135002771931267118) (lf 1220629) (lf 1220629)) (lf 3825639465) (lf 139104127639757) (lf 14362001443)) (node (node (lf 972878684850651272) (lf 107761266884616) (lf 972878684850651272) (lf 972878684850651272)) (lf 1630279) (lf 1139544861982818492) (lf 6715425574329711493144))) (node (node (node (lf 13221601413) (lf 9298122869240100470812) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 108864805060676) (lf 11745468587) (lf 11745468587)) (lf 9076770979996205891734) (lf 3408225)) (node (node (lf 112711552835717) (lf 98967589650476) (lf 112711552835717) (lf 112711552835717)) (lf 134702591025331) (lf 1990819) (lf 107213658783784)) (node (node (lf 702645114753925252) (lf 9298077846437966217268) (lf 702645114753925252) (lf 702645114753925252)) (lf 499755) (lf 16040911023) (lf 684626314640162832)) (node (node (lf 122056462221454) (lf 114358605185036) (lf 122056462221454) (lf 122056462221454)) (lf 57729259970569) (lf 3293449) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 7896017198347805163550) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 761931) (lf 3375485)) (node (node (lf 9731956875) (lf 9298077842039919706156) (lf 9731956875) (lf 9731956875)) (lf 65424633159703) (lf 9003074085041038983332) (lf 95663954444323)) (node (node (lf 87421443301523) (lf 117659958689846) (lf 87421443301523) (lf 87421443301523)) (lf 8389107765) (lf 138554908754148) (lf 819734301314039824)) (node (node (lf 88255274414894044026257412) (lf 1228822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 130305886822541) (lf 3473693) (lf 92369446043676))) (node (node (node (lf 756688309946753156) (lf 112160789856286) (lf 756688309946753156) (lf 756688309946753156)) (lf 11745419407) (lf 8389369885) (lf 9664225296)) (node (node (lf 44531361898509) (lf 918829986595995694) (lf 44531361898509) (lf 44531361898509)) (lf 9076653869361651826838) (lf 128108541542568) (lf 524323)) (node (node (lf 1253401) (lf 117654187327552) (lf 1253401) (lf 1253401)) (lf 21475369020) (lf 7986913369) (lf 6420178589958019465240)) (node (node (lf 100616656707719) (lf 118760544075846) (lf 100616656707719) (lf 100616656707719)) (lf 1071978771065159878) (lf 3309867) (lf 7895990175650529263644))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 127557308317776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1071978770662473870) (lf 3457327)) (node (node (lf 1155085) (lf 10603986974) (lf 1155085) (lf 1155085)) (lf 11745468585) (lf 6510338135) (lf 734173611149213724)) (node (node (lf 9731956873) (lf 918829986596061230) (lf 9731956873) (lf 9731956873)) (lf 31339772813337) (lf 16040960235) (lf 112163272884296)) (node (node (lf 48932092846101) (lf 16912449608) (lf 48932092846101) (lf 48932092846101)) (lf 680003) (lf 7852597305) (lf 7895918115857467949080))) (node (node (node (lf 2483134469) (lf 10469572636) (lf 2483134469) (lf 2483134469)) (node (lf 11342766217) (lf 129753513033766) (lf 11342766217) (lf 11342766217)) (lf 1761367) (lf 3260741)) (node (node (lf 95118293049483) (lf 11275075624) (lf 95118293049483) (lf 95118293049483)) (lf 8929043885775664726162) (lf 1990885) (lf 918823944785068062)) (node (node (lf 83417800140907063963435012) (lf 819754094670823476) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3825541145) (lf 130307497500845) (lf 16912769148)) (node (node (lf 103364630315148) (lf 7305793433487435923464) (lf 103364630315148) (lf 103364630315148)) (lf 44535120453701) (lf 3162371) (lf 819738699360550936))) (node (node (node (lf 1105927) (lf 774706001621647390) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 127556637229126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6510288983) (lf 3539297)) (node (node (lf 7527046286980775231620) (lf 7896026213243641315372) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 9002857885867424759972) (lf 7852564549) (lf 94568939257900)) (node (node (lf 1237015) (lf 1135006070466150452) (lf 1237015) (lf 1237015)) (lf 1548459) (lf 202317522370664) (lf 702640711539064848)) (node (node (lf 319523) (lf 1163278) (lf 319523) (lf 319523)) (lf 1663115) (lf 3293455) (lf 6346391615862070296604))) (node (node (node (lf 13356032135) (lf 819742000042917918) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1810635) (lf 3539325)) (node (node (lf 11745239183) (lf 9298122878036193493036) (lf 11745239183) (lf 11745239183)) (lf 101717107957911) (lf 6912794663) (lf 100066497396790)) (node (node (lf 118208171548823) (lf 1135007169977778230) (lf 118208171548823) (lf 118208171548823)) (lf 12685058205) (lf 2023543) (lf 9664266256)) (node (node (lf 6641602578041397330052) (lf 1359910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854107422429315212) (lf 3473695) (lf 6715389547731715719196)))) (node (node (node (node (lf 1138823) (lf 819740898383806492) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 129757942218856) (lf 1384489) (lf 1384489)) (lf 6510223437) (lf 3424567)) (node (node (lf 15944059559941) (lf 1134993975838244894) (lf 15944059559941) (lf 15944059559941)) (lf 95669055717520) (lf 6376054815) (lf 783715955829489692)) (node (node (lf 14026940553) (lf 7896125293534955274286) (lf 14026940553) (lf 14026940553)) (lf 4362543159) (lf 1941613) (lf 117660831105096)) (node (node (lf 119307280490633) (lf 963882476886474828) (lf 119307280490633) (lf 119307280490633)) (lf 1728707) (lf 2072701) (lf 756688306724732952))) (node (node (node (lf 4630814725) (lf 7896125283639350624284) (lf 4630814725) (lf 4630814725)) (node (lf 15637881001) (lf 127555697705016) (lf 15637881001) (lf 15637881001)) (lf 122610110881991) (lf 3391821)) (node (node (lf 95117487743109) (lf 6715398563727063498796) (lf 95117487743109) (lf 95117487743109)) (lf 64324987412517) (lf 1990887) (lf 774711505823563816)) (node (node (lf 99516071190675) (lf 963869282075672628) (lf 99516071190675) (lf 99516071190675)) (lf 101716973658265) (lf 1067481769849749676) (lf 138551552344160)) (node (node (lf 990895282651824268) (lf 7969885227341442498568) (lf 990895282651824268) (lf 990895282651824268)) (lf 57729796874311) (lf 3260675) (lf 963853888912883736))) (node (node (node (lf 2617368583) (lf 783713200876404766) (lf 2617368583) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 129757942218856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53332287234073) (lf 3457393)) (node (node (lf 25840603750411) (lf 963864884029161516) (lf 25840603750411) (lf 25840603750411)) (lf 9002857885867424645268) (lf 15638241477) (lf 94564442800163)) (node (node (lf 47830836387863) (lf 963870381587300406) (lf 47830836387863) (lf 47830836387863)) (lf 104466222563498) (lf 16577896691) (lf 94567664025616)) (node (node (lf 1368227) (lf 118757188632596) (lf 1368227) (lf 1368227)) (lf 100344827885064449117683724) (lf 3195157) (lf 86871887822876))) (node (node (node (lf 92919001325703) (lf 963857187447767070) (lf 92919001325703) (lf 92919001325703)) (lf 1360147563759878182) (lf 122060556353738) (lf 3441023)) (node (node (lf 96217938911367) (lf 98967723868206) (lf 96217938911367) (lf 96217938911367)) (lf 135802505339063) (lf 16040911015) (lf 100062001020963)) (node (node (lf 118208171532435) (lf 138546787188800) (lf 118208171532435) (lf 118208171532435)) (lf 16980091037) (lf 7986667575) (lf 9664462864)) (node (node (lf 8412526040113556504708) (lf 1507384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027382927) (lf 3309861) (lf 7895981168451274506268)))) (node (node (node (node (lf 1204363) (lf 7896026204447548293148) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 1998964) (lf 57728185999399) (lf 57728185999399)) (lf 53331750363153) (lf 3375425)) (node (node (lf 24740957888517) (lf 810740296198815784) (lf 24740957888517) (lf 24740957888517)) (lf 11544101008) (lf 1826975) (lf 10940022812)) (node (node (lf 14161191059) (lf 138550143057966) (lf 14161191059) (lf 14161191059)) (lf 35737953542169) (lf 8389500973) (lf 112163273048140)) (node (node (lf 972878684850667668) (lf 138552827412566) (lf 972878684850667668) (lf 972878684850667668)) (lf 125358017388738) (lf 139104597409980) (lf 774702705234247704))) (node (node (node (lf 13221568645) (lf 10469769244) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 135252279214136) (lf 3154485291) (lf 3154485291)) (lf 135804653068487) (lf 3539291)) (node (node (lf 112711552868493) (lf 783720899605282860) (lf 112711552868493) (lf 112711552868493)) (lf 64324987297813) (lf 1925315) (lf 92369916002344)) (node (node (lf 99516071190661) (lf 12080185396) (lf 99516071190661) (lf 99516071190661)) (lf 101717040758936) (lf 909419) (lf 684626312492679184)) (node (node (lf 157236471259158) (lf 118756383326216) (lf 157236471259158) (lf 157236471259158)) (lf 57729796874309) (lf 3514795) (lf 112160387203096))) (node (node (node (lf 9597689991) (lf 783713203023888414) (lf 9597689991) (lf 9597689991)) (lf 11068532865973856010252) (lf 14564376728) (lf 3449251)) (node (node (lf 9961448981879765196806) (lf 112161729380396) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 65424767508503) (lf 16443547845) (lf 95668450885678)) (node (node (lf 84023517546408279848181778) (lf 112162400469046) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (lf 8389140541) (lf 8389566517) (lf 9297942718657935556624)) (node (node (lf 29140078370853) (lf 101165002326036) (lf 29140078370853) (lf 29140078370853)) (lf 130306960662733) (lf 3424537) (lf 6346436651858344083484))) (node (node (node (lf 684626317392527492) (lf 10603790366) (lf 684626317392527492) (lf 684626317392527492)) (lf 11745452175) (lf 6510321693) (lf 107212047974416)) (node (node (lf 6420178585566483398790) (lf 7896026214343152943150) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 9076653869361651925158) (lf 860201) (lf 4832362531)) (node (node (lf 118209782145159) (lf 14362001472) (lf 118209782145159) (lf 118209782145159)) (lf 175926223011896) (lf 135805928128694) (lf 85772107743256)) (node (node (lf 88859811120682653817520134) (lf 127556503011396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14966907023) (lf 3309863) (lf 783712101364776988)))) (node (node (node (node (lf 7158066364012550996100) (lf 10469507100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 127554355527716) (lf 57727112224777) (lf 57727112224777)) (lf 14027423888) (lf 3506497)) (node (node (lf 81000834017446539126980612) (lf 963862685005905960) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12282405043) (lf 1585320401457315920) (lf 107212853477404)) (node (node (lf 15944596496403) (lf 819754092523339828) (lf 15944596496403) (lf 15944596496403)) (lf 3825639449) (lf 139104127639725) (lf 14362001475)) (node (node (lf 1286173) (lf 108860778528776) (lf 1286173) (lf 1286173)) (lf 12027736542807803314182) (lf 210014640652382) (lf 810731500105793560))) (node (node (node (lf 11074183301) (lf 1134992876326617116) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 8560262135479863541828) (lf 11611234443) (lf 11611234443)) (lf 9076798002144061472918) (lf 3440993)) (node (node (lf 112711552966797) (lf 810742497369554988) (lf 112711552966797) (lf 112711552966797)) (lf 134702591025317) (lf 8929278100447367282850) (lf 1134999476013858856)) (node (node (lf 810733705035423890) (lf 117659824472116) (lf 810733705035423890) (lf 810733705035423890)) (lf 417835) (lf 131407344877742) (lf 9297843639466133225488)) (node (node (lf 122058542669974) (lf 127552744914956) (lf 122058542669974) (lf 122058542669974)) (lf 57730333745161) (lf 3178765) (lf 10201333784))) (node (node (node (lf 11208351879) (lf 810734800788160542) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 778315) (lf 3391869)) (node (node (lf 87420906365063) (lf 117659287601196) (lf 87420906365063) (lf 87420906365063)) (lf 11437233557518980268054) (lf 1892455) (lf 98966985769012)) (node (node (lf 100615582834835) (lf 12214599734) (lf 100615582834835) (lf 100615582834835)) (lf 4094009373) (lf 1135041812513980596) (lf 100065222246416)) (node (node (lf 99517413531813) (lf 101165136543766) (lf 99517413531813) (lf 99517413531813)) (lf 8707854109071898132676) (lf 3490077) (lf 7895963154052764991516))) (node (node (node (lf 1006739467) (lf 7896125284738862252062) (lf 1006739467) (lf 1006739467)) (lf 16040452263) (lf 16980353229) (lf 13087408144)) (node (node (lf 44531361882121) (lf 11677466670) (lf 44531361882121) (lf 44531361882121)) (lf 9076653868811560468630) (lf 128108541542568) (lf 1335360)) (node (node (lf 13745439023113) (lf 138546787385408) (lf 13745439023113) (lf 13745439023113)) (lf 21475369016) (lf 7986913337) (lf 6641539518842936737816)) (node (node (lf 127005875314855) (lf 127556637229126) (lf 127005875314855) (lf 127005875314855)) (lf 999913480043151502) (lf 3326251) (lf 783712103512260636))))))
set_option maxRecDepth 524288 in
private def p18164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104c2d54afd8c961692571cae304a12bee223849e95f3168c52f81b88aa315442b14af78246068a57ac66d15e7197c5554af19552164a2c6c58d15df16cc3374aed8ade168a575c56d0b452b9605981ac83cf00fc0f34ad7828e13462b382f883d313440f44acf86e218b414244e78ac6157414f84e6954b12d42b14553807607aa0f6c00703d90a9e2a982a68bab00fc26c82c303d9143630c837a87d70fac217c42f085a11ba1fbc0410ba90fd61fa83f687870f0c2864a97853e0be2335c4f30411027e2d385bf013d06360c68ace8cc30a7c1b882f88cb7118c21d4659816e0f8a328c1610235136e26d81ec8c8b00d40f344e189260f721f4c13506ce12040d541f589c208640fa43e387c6119c1f440d7893617f431e40d5853e0b12000c0d700020352256c4ad0a55190e2ed8a528b5b0d1c0d644cf8b5a034a1ccc037099e0e6231cc373037518de150811a8b5b17142d6463580fe16a21e2c3c5010918961b88aa489fb125c0de44cd899a13f21c8c625072118be53081b68c4713b41d2446988d211b41ff46158142007a212ca93084917261af85c883b30d8457241c5838a07620eec1c503b9076e0e281da87270e041c941f9838e07e20fac1c703e9184e1ba8a968bd7188c2f545e18c461782306c6450c8516be30a85ae8b6318e42d845c78c72171a2fdc6510bf5172e32885ca8bfb19842fe43418cc20d02304c6610c5d17fe335860c853b196c14e45c18cb617022d3c6590b4d118631b84608bfb18d423043418c260d0214ec609053908ee2fe823a8b5f17fc11d40058b5e00122d6c5ad0009169e2d380048b6316c40024209839e0822103c1cf040d07be0e681ee83db07340f641e9839a07a20f5c1cd03d508160e78204874b0e2c1d242a783a60a9a0f3c1cd03cd29e61b18a7887330e241cc408383a2020a262c06709892ae61c48ab8954311fc5504ac182ba007a546c467080529d608e8196827704ec00b80c08ca7118c23383fe807b135401e464986e22a32316c2e5069d0f961e083e48c23122456045f988da11022e1ca9b06ed10962a8846f023210921c8c3810721020e285808289cf0da41a7443781da007a123c437048d0fde1fb846e886708c427e440584621402200c40108d6101213bc6590b85098633586110681063e2a785728067063c019807680ab015413084e68417073c105426184c217e201ec389007a09da1eec3c1080509de1ee8398848f10cc237408384ee096c0418246848b09141a741f7838e139416e81f689cf071c27381f684c318543168ad684b3098412c834e887f12d429f443d887a11a421f45d5871229d22dec06b05fb18e42de42fb85f60d2417e45c58ca61712167c6490ba90b2e16783450595082e033820a91772ba4499836111752ba61ab835106a62302573ca1713c60adc4e9456589162b1a2b0c32706461e7a299c3c107fd14c62b284a70ac1129629984a50a612b9623c80951586146c12a8ae38cc6180e328860295c3155c4bd4adf8102030256ec0eb003d0bbe17782e9069d2b6e1b882f4952b128c252853e94d329a41384579810203122bbc577095e15e232bca9508dd0b8e171866f0c1f195c3074ab586ea2ad256cc1d1047e007a56bc4e7073f0e0c1cf439787120e5a140c2810a7d2b5614f834e95a71d642ab87708cab0d541bd45b38b661952568c3570b212b3e02c8076959b0d742c84acb87820f822a8c55108dd2b260b38495038529de1b98a76958f117424d4ac5829a06da561c3610a361652326c49d08bb0df41e9c6430c8a187a1e7c3cf08ba0f4a2d5c4790a2a19320a2c47f0b3504fe2cc859b0a9e134c25f407d827e00240a2407b80fa001c03d45a9800a16ac2d44ac1893a2afe2d28abd94ba18ea2ebc6570bad2aee1ab837c87370e241cd45cf8cb6173a55cc4db00860e6213dc085003d09d613d8275069d16e62f5849d0b72191a2f1cab90bc508360e7820c957319ac31d4ab79562127255ac49701ea0702262c1cf09e60832260c4c1098a1532313c12b0c4e174632485d08c4b196c312420b89e6082a559c5db0c79180633086009563197c31e46338b6618ca557c47f07cd295e2408a56955b120c1b781ac9557155c1ae85928c97192c2a44503894615d2280c5010946140a334c5b70cc9193e27585748c9719a4335864a8b6b16d43274a8f86be2a3a554ca5d0cb92a9e32f8a9d86b62a72552c2ff069a0a12551c1d103a60d3a550c36d0a52167254fc4f70a952a7623e85570b252a6e30c85db8cc2176a54cca8306f12a5e07781c0952b04640df460b8cc2182a549c38d071e11ba548c0bd03ca0992547c47d0a2e1652546c29f15112a2e1ab835510552a2611e8365069d2a1e23e81a2950b0c642ab83790b222a0e32f861895030d9c53fc135035529f61b2826514f7077c14a4a7988fa164a53bc165037d29d626b839a94e717b42f8c6590be129c652c837e94df185c1bc4a6d8cea29ae1bc86218b721882534c5a50ce2181e32886068c0b19ac302464d8a921654326865f8cc2197a533c37d14cb06e4531c61714c319ac2f14a5f8ce617a632285e894bb19ac3344a5b86fa2966334866b0c2d295e05f8a5586d606b22efc35506fa024430f81a50b6f16dc2ef45c98122069408085db0cc21722529c47706aa068a250c48b036d127e250845b093d) (ReplayFast.packedGroup 6 0x2d0453f80a70172118c3098669003d29ee0b38bb281e303e4149835701f20d941be86190cbe03c459f891104ba30cc3ff425d8cbe176c5438a79023a155453d40f186ae0df430c865f06ca03c45a08a7f04ba11c46088b6081e30d5c1be861714c20b6430c865f14ba03e40788c351872308c60c88670a7227bc5e382d50b4130e6585829498470d5c1be861714ba186432f8c35183e176c0e98349054230dc6118a86986f0df430b8a5d10321a7c576883b0af22b2261ac5550b2629e422d8aeb103130ce09a8bf497e711c45f94c2b88e22a02120c241069d03c61b2829f06ae0df430b861914c2297432f8b0701e2033461540f1853e0dcc5cd816505f2159c27885a3090a116c0e1859301e21554585820898632c64426443786ce0fa45a08a7f08c611c42c98555161a2d841a4843685b312445f6426f85b209ba617c2d714d530b630b837c98572e443e94ac182c62b02614c05700f1309e60589ee984b145c11b825097eb02fc5fa4c23823a29ea066c7d3019a1ffa60ccc1913dd2f1e1398bc7157530865e888e4982f21345e887d295bb305c464457981e22b72170c6190c2e2c1c14c826084d30cfc13482e0886f070401d857881e703cc21b466985422a22077c47d06c619a40d140e981de03a260fc1e5026e0b2a5b5c13916d530760ea82c48cd319a453c4c1b8c06177260cc30f11f203344334be9858a155412e8be8982f2f4440c4c0b8646302a60ac8190b762562609c7ff0b762442608c5550b25303e2ae82c6981b0c9418787a898170c3c44d4c0995360df2603c1651765301619183250f1d300e18789ee97bb0d5c5ee830d12b129ee53d82ca980311c45494bff8f86054c3c44347869a0d1c16340e981d2007a5fec12f003d2e9e3d48963029e219a369c6d10da612fa38bc8c9061a1e5a37ac51711b51af61ab86f50e2e1af459f8a83174d2fee59f888097f30a8400f4bf78dea0c2c35e4bf5890206ba5f9c087035d2fc623683fc97df2a6c1bf4bed819a06e25f5c8370b76262a5f4c59308e206ba5f3c34f1546090425f4be5914a16ec3f04be3890228241ed81ac94e729cc0ed4be180b608125efc33f04dd2f7659f87ba97b70c944f743c384820f0a5ecc6190bb616ea0d9c0cd029a06ca5ebc35715862f56333862106f92f4e1b9834e967f145459f4bd188fa2d9a5e7ca8f08fa19a45b34bcd8a2e284a5e5c34d04c92f26132823d05292f1e3028616978b0d9c0d54bc38926100a5b6c4d716d92c361b38b0c961f0db45874af786b62bda585c36516150a760e5829c8477072411d45af839216ba5e0c35f17112efe24885a297330d8c5cc4ae586d62b92542c35715092ece24b8bb296c7120c5b14bbd86de1674291851d08de108425f4bbb94c2297424885a3036e159c0a3843a977311cc207849c971311ec5c44b0786c611f42ed865f03462c1c53c4bb783f62b6a576c48d15d92d4e246856b16a62ea25dac35306ed2db61cb848116d90b5e2488a6114ba06dc16b85a28b7711ec2dd4bb386ea03d40e14bb18912126a5d7c0b316812eb631d849a9757121c23b849a97530c941bf463982ea18e216cca5d0b420b641304ba786160dfa5d2c48f029e06da5d1c0e502212e8624b80e503812e7e24d8b9d957a168a5cdc16506e60bd25ccc47d03492e5e24081ac972b14a40a245bb812606921c8c06b072216ea0fac04b03e916f62de85ee956f2adc2ca44d589aa0e5a5c9c03901812e4624881b8971f11f41b185948cd7298c1bd406780ce19aa5c6c6030c392be62488b1914be2b12161c49115f100fe01f82c2971713541ea8396867b122c19e4b89813606925c3c47715ed2e16556803916a92e0e0b78173003d2d7624484770bf90b0e1618b5c970315642ad84be96ff12245958abd09352df61b9849502ea06fa5bdc4af0946158a5bcc37302ca06ea5bbc49502ce06f25bac49502ce06fa0b8c37302e206ea5b9c47716cd2dc623b8b671566126a5b7c47716ce2acc24e4b6d89ae0fdc1cd8b6b817606ba2f1c46d08d610ea19ec1b904af178c24d425384ae0cf41294b6994ba29845a381b90a6a032420345f9892617e42034b6786be02440d24b6587820f9a5b1c36f0b312cde2418b3696ab120c5aa4b61826a0b2a5afc35316712d7626c81ee96af120c5ab4b4186ce2d025adc1fb05f5248618c830f12412d66310846096af04d45aac36f03552d4e52c85a296a302d40d44b4f844a0a125a6c4f1040d076611b81d89697108c08d4b498a722d1e24885a4968b0aac1304b43878e02125a0c135034d2c1e08e8b06954b134c552852e887f12bc21f4b3f88f2165259ec5390b412cee221819c967308dc12a4b3786de166a561c47915852cd61a9850d166718043058255067e0aea06ec3c701b92cc61008ada965f12345894b2d94ba2cae2448aea820f0dac05981a7025a04cc572846700da007c56c810701092c8e0578b2296530c541bc4b2783be0b12592c5390b492c8e051801e81bb03740424b219552164258fc4d507352c7654c85929637159c0a382fa963312445754b1786f22c56541859495df04b400f458b8ada168c577858a962715ac2d14b1189ee1532587caad0906098c2cd4b0d826a0b22585c1df058d2c260598aac960f15541644b0583e60b82581c0b3034d2c062b684f70b152bfe29c8afc8b57)) (q (ReplayFast.packedGroup 6 0xdf430b8a5d01b203c419489150a72070c2d04347922207cc4ac41df891a2c9206cc35706fa186432f861714ba03e414a80d9053e2c2c2aa859308b6169429c891481b303e402480d906ae0df430c865f052a077c3df861714ba17c41868b3f11f22f7459280bf08b60d1a2f8c98508b2114c51643478b2a164c2878555068e29f22f6c4911589156e24083e4899311a421c40d981f2012406c8649052a0ca428280490c920d5c1be861714c229745ed855a81b3012406c828709a2097619b89ee81b301240ed861714ba186406c81c5923a30444b340d981f2012414a81df13c6083c32f824905520d5c61a8a17099207142f685f101b208bc11682251422268c4f381f50af62cf2035c4f500d503661ab89ef04ba036230dcb531075156e3cd82d9165e1e242accb7d0f8514165ed87c489a31344190830d113513463d4830b0f1d06ce3e2891d111e06cc4b3442f8c322aea0edc37f06fa0d5406cc77b061a2062066c3570b250126024813516aa0362024c0cd00920cbc0cdc0f9052d0126066819b0b6605f4154837d0c3218743008609160e172c2da88310fe2146420980950a9a040408183cf04a6130c0248021077a087c0ed419b81b2033426885b301f211fc1be861714c229742ac83c10336206414f8371180e14143e9419b94ba2984576883b14f6124c3e9849105ae2efc0db8b69028e0b7421782970336089c4f24559819a16cc06c837d0c32176c30b8a5d09a20da456e861b053e0dc416485590ab6051428e834f046a2fdc3698b2f040623940b68ada8c37300c4af44d18b660df430d861714c2297414f891505b214e444385a102ca0dcc268461b8b660df430b86050c361ffc3f888190a7208dc137461b86fa185c52e89150a722c942d0845b0bbe15b446445b386aa0d4c3f8433b86920a842bc81c0819b03641b480cd06020cbc1958b9506fe185c30c861d0c3629742ff85db0b6a16cc19d8bcb160215b42aa8bbf0b2e143c34f8b110fc20d545f2469f88262ad4440433b94fe0cec2b68b3d182514de0d2851f88b6168c0e1c56d12bd033660a8287182a03641b48b950a6e04dc097811d18320a7c58589ef019a143c28f81c306aa1a7c34e87ff10622e0420981ff15fe2e6c24887d283870df430c85db17d503365ca859b08c611c460e83550d3e1a743ff88310a72104c0e180cd142a28241f989c6838705941b98579038530761be86170c32187452e85db0b6a068c60988310a72104c2d085810a9530666018a7e982b03c43248c268677302c1aa87ff0676206229bc5370c9203641b48537053e0b140ef80f08a6f14dc1438c26979720641aa8c1496032f2c1aa8b010fc12f2e5808be48a6f03640788369172a29fc5e5853694ff20644ac83550b7629fc2e14537861e0dfc30b861914ba176c29b8c118ada2cf25e5c36903be0b1414c80871796143c2948c111032024c4ac4c11861e0dfc30c85db18221ffc1aa8c1298230dfc30e85b50c2e09a41aa8831082614e42a442698bfe2974130856d04d2168229bc7ff0ada0d5429b81a486770cec1aa87e10ada2c125fbc0910c2e186413085db0c020a6456e8c1d049d2f2e1b28bcb0589036606c89988b7b05742bc41db8b7a076a5f8c37f06fa0c3c1a988c8971b2fc421c4b5f971a2d7a5f9c0b90af12fa619187e0978f30242dd4b6183c60b12583c5db0d792b7608e81a10122238256bc91503e6257a53fc30f18123052379c13705891bc61bb8bb506aa1fc235ec35517d5088658c8bfa81b30364195822112be0c041ab837b0c2e297458c8437956a221a110c0d9065e03c607c829480af015c02e819481b30d5c07880d904420d9c09a8437053e0dc458682c50aaa13641be86bd0c2e18640fd8a5d0cbe0bdc2c985670a6f116c2d14437844204d41b380d906ae03e41be86170c322974300865f086e19a428b859517e614da377c243069d1af61ab81eb06fa00ec30c81af0cbe11c42c945378b2214dc12946699862232229bc1d50aaa2d82110c0d901e20d5c110829f0a6e0df2309cbbf0b8f297c0db453786e2185c30c8a6114ba176c6038c170a0b12441f3cbbf15ae06da110c0d9044203c2170c46508da0f9a110c35706fa185c30c8a5d0bb62b74576822105c2124453d8c1685c30d5c1be86190bb6185c52e8aeb15b909ee191837e8443308441d40d981e20364143864906ae0df430c865f0c2e29745308365026a2fd411e86bd04422fec5c88b47019214d413d820b050a0d245f48b0c84f7186432f835717f6185c5308491036e051c52e8bbf0ace2d1c29a8b9101922cfc52e89590bf22bb44c7423b967e2292110c6690c2627bc18586f081b303c432480f1050e0d5c1be86190bb6185c52e8a6106ca0924078826701b227bc110830b1032219c37786f308fa0b845cc81a309222e445a38025011206dc06585370476044c2d8422191360b5c42240d986ae0df430b8a5d0c32197c61a8c1f06ca0dd406c82c9160e04bc34e8c3681b30d5c334837503620df430b8a5d0c32197c61a8c1f0c3a17ec2ed823d06ca092413381d3054230dc23e82e11732165428280870112143c132823b03aa171c1108bf701ea0362110c0870362099c07480d9061630545d983c102c609ea06cc9c901f6036402782208cd30dd41be861714ba226c57688ab01ea2b22309c36506ea) (ReplayFast.packedGroup 6 0x206414d8303176a098430b426d807e202c18c81650fc20cb41b9803f10160d645da86170c3218140dd80c904d9186e2a788230ffe00fc405877b062e2ed430c823706b2186c40c829b0681186e4118b7d0c35153e48a854f0bb91bc649886ef864a1e8a2eec03f1281153e4bc853d846e093c30c835f046514de1878926849f024412741db86b2076a277c1230f7d136e59c8c1b171110d62a78b7b0ae90ab622d8b24849f0d7c2ed860106820684156824e869b07ec312429988b60d32136c23704da0d040f8829917350d365758b2f18462062171caa70c3208ce18c837a827700e409d413f86c604fa0edc5d90bba0984301833f0556093a0e1c56f05c62bb202cc059153904fe2ed865f150e0ad453c40f1856e29e206cc47d15ea2c62021c04309b5030e0618927062a2542061c305061624c202cc6650b6e2bda024c0190016030a01fc04901e213bc06c804906d203c461f81c306e20a7c1a78243048a2a8c1a68bb703f60bdc5aa8131170a2d5c241836916c600fc02c87050a6e27ba02cc13f003e13a402c823281e3070c06c80f901e20ca414b40f180920da461f81c3053e03e406c837103b6270406c8c3f03860d340fd8371180e2ad4078434d81f2036414b41db869a10d20e1cc3f156a30540e1804903b62ab406c89790de2270429e861701e2024440c8b010ef5076e60a804903b6070c27789ee83b7021c60a81c301b214f44bc81db176a1f4c2f6cc41183a185a21ac6ef0869154e1a98250886b2e4c2a940c5801e001c06244258aee28da203cbb3092e0f04203846f086a109200dc01b001a03021a6c34d069d078e0f186f2898712440db4049987e2ad402441c38386298a163c367130901262618c3f0bda0dc414f82c712fe01243e2888f07ce30d22f6c2c712fe01243e2888f01b223a41a98967058b0c342f641eb83d600d416242c789861c5c61f837101f2036414b81fb16a60d5c14f8c0714e60df442683670c32145c122860114262d841634b53980e21c2539ca73109a21c460b8361181129ce53983e706c2176430b8bd106fa208a539c8d106ae0df41f38616930b04d42a98b408e2f130c38b445388b2114c50644c3987e099c06c82a901f20a5c112822f045a08ac10789e71422268c4f181f50986008453944538f7e114c4c241c3981a070a38bcb530e2e219c4388789061a27ba38bcb5313de1c5c531cc0d12a11c5e06c871706c20b5c30b837d12f117b61bd8a630bd9082e105828496a703645a983e9009223444a8887112ea27bc5ee8ac296a7036402488d112a221c44118c0517a12396468879716a623925a7c2350a6a2d3a621c0690f7530ce12180a907890f6e1ed84a48993124c264414d82a205344454b6189a614b257cca6d0b4907ae1628c3303d514f63cb884d15f2232229dc53b0a7a12fa16dc491177e0b6c0db434d869a090c060803916c131062b6881889df13bc5b14c3f81b20cea61ec7b100d22282613cc270f891f0e59787c296bf2d7c61b4b6b89020d9c5b545038a9e140c2ae4c3b865e0a3a61cc42308dd1c5e38b88d0986f0d4c1be4c358c2e2ea22a9cc330aa60b121f3c49114c229741f34c33858a1364164433b81f20a4a165c567088105ee24b833a82730d9c09c82cb0076069a032c06502f52f4e14f8bd29863179416c4c1998320df2163c2c7069e075411a8250984f01a44564c1f8ce617a45d24c1d94ba2efa137c60504dd2a2629c827094ff13d42a649bd892e29da35ec84d0be222da34fc5b70ce51a162f8888e81e3213404887d281b3036458780f08a6f0c9434244ef85822d520edc35506f6185c30c8a5d0bb614da078c0d906ca03c41438b95182a03c44bc84ef06020ca453f869f03b61ffc0d9c1b30c2d1a7e1aa85c30d7913be4bc8c1509de2f6c3bd44ef86aa302435e42bd84c62702078c0d901f213bc15e80f10a52098c14a8649066e03e4024882312ea104c049841f13790af61b28b5505823072078c4ef01e21a7c07884ef01b20d94024832b12a2165c45084f706020d9416082bf057a2a241ba8c1f10e1308e5be883a95af2b5c453420b8416101a610c16309f9307e1a482cd0aaa12442c544ef89de0c9c4f74c1d89062ab4131859c89df03c402488a10c92254418889ee89a3134427788a09833298c16c4c15809225e2602c5d914ba2c62598c16916610c9e60288a1064e1ec2277c311064e1ea2120c4ef048214fa603c491053e0bdc58386138ace051c3094c0394ae25d25fbc46b17d7029c0424bdd85ae19725e5c57909f927964f28902971b0d8c5434b3d8ffe2c2e2f887d281b303644bc42d593ce0b544f74b07853e0bd2580ca610bd901760df805d03812b761b281390172069a56dc579037529f61e084068b8f124c5c6454b8cda2bb2247c4f50a95054e2478aed02a6171a2dec29f00bf059402f8b9a89e3125c0df85bd0381017e17c84f10412017c0dd4a5f8ada2862516c53f142927962f888708a0b14544ba41c386261ec20d9ca5d1821036602480d903861414180832906fe185c53089e5050e06ca4f2c505060203640e1837f0c2e297419489670ada30442d0891d0a6a08f41ba80f5169d141606c80490a0917c629c82d914be2d1a0e1c0f113ca070a06cc0d9050e17c406c89e580921a7e32483368be3036414381c3809230144f740d986ae))) (q (q (ReplayFast.packedGroup 6 0x5d4025803f0832015418c82ae80ab00841b580551229012e01f81c508320c0419d81fb00960fcc0b28a7716fa0d1415282fb08c608942b98b7b0b31012e01f8419009622fc1a981ee809700fc20c835103b6012a112c03f083207ec57481db156a012c0f741c583ea1bba0bac1c502ea2c3c01041758b160dfc30b8a5d14c2071401f80f9052605d4112885f09222e445a38bbf036e032429a85670ada051c1a68926844b0dfc30c860b00422cdc2878b630aaa0d44114835100422cdc287837f0c322d8c2aa81fb03b621345568b55010e047459941758b1603e41498021038a2cdc1bf861714ba2d8c1b78483007e08945978bb3128a05d411542258b1600840e28b370a1e0dfc30c860b16c615541a88225045108ae1ba84d3176603d40b782a7048a0d3c2978279080d08962c5835106fe186401081c5166e143c5b18555155a2d544f78b7d010e04741968b3311c907162c58021044a00fc143837f0c2e2974115826d055a0712136c8f31822249a115c03f12820dfc30b8a5d0c3a16d430c865f0c161814143836b06a209f4115850f150a247429c826d0a8e15242d08639082615ec064899304e22fd419f86f484fb0d4413e868484570dfc30b8a5d0c0a0a1c1b58373055a1cb4397891d0a7209b42d081750c72159c064827104e608d40f882fb05fe08ac1518bf304c90ab61a8837f0c2e297430c865f050e09f659f8a5712220ab45554225807e25042c580f905260dfc30b8a5d044a2ad4334827d044f259c58c888e844b162c07c8293044a0dfc30b8a5d0c3200fc57489ef03b6089c447827f909a09f628b8a84844f0cb41b8865f04fa09fc28b8acd0b2a116c07a822684ff1e8c472427d965e1efa114caad16aa021c08e82bb166a0a6c464422784a22d3c2d24225850e09fc13e82250452089c51989c9145e26942a280fb0a8228a44e183db1461261605d81a892db2ad444747bf93361e8e0ba8bb28f1f23cc18188f88e2f0d5c2ca46858d0a2472379c5791842007a325c5570c2714c450b45ab846e0d641a045918aae16422c5c0210b562d8c59b855509a6143c32588710c26124401f85550de6254420c858b09ea25b2379c5f1120600fc19686f305ed184e43885f11206124401f893103ea2ab45aa89ef010e047419a828703f623441ac8b330cda179430946f5823a0aea35ecc1f165d192e01085ab166e143c35e85f712ea104c37a8951050e240c29c864b18211c165aa8b8502811bd601085ab0d7a00fc59b8b6309a60dbc1b986f5047a1bcc1a746f580aa240a379c2a50ac516ae01085ab10e217c4481828710e225fc01f893106ba234428b86f312a2155c5908b188de725fc468851710e217c44818491007e24c41ae81fb0aae164432e8a6114ba184e5c881b7177e2d1c09dc0c902750bde1b881fb09222edc30982f6855f00fc42f85f111e509463008341055e0942155c23706c218041a082ab184916ae01f86bd156a25fc498835d120614e42d58c028d7b03e455a82928c37186c4c9851911d1186e28a86f48bef0db45ca45ed862e2fbc57b458186da0d3a1f9c1fb065a2e6a171c3f307c903c60788a8682af0c0c1bb402182ae0b8c450802106da00fc44c87e106b60df430c85db172a2f92171c03f02ae22643f0835b115a0b8c450453794b22c6220cc4190a6e24c220cc3190612254216cc46315190a6620c85a482af055c14380208367256459f896682af055c0d98b3c84d30d4411941b3804206cc1b6803f04d223cc1ad8903046618642ed8b95182509a62f88157110d06ce0ab89150bba2c2c4cc888705b22a9c2f24157853200fc4bc8157101623cc493815b86aa0c3c0d9837682af24541a8837d0c2e0d4418c895f053609a2001c15b0006055a14cc021007e0a641b68b950b021ffc479890312220d6c5ec82328b03008414c836d00a914f61aa8bc68a3f077c5be897c853300fc14c87ff11e6240c48e842f86aa0b8a14cc03f12f210bc405883f06ba2aec2ab86170c32297432f82990b2510be4bc803f06aa0df430b8a5d085e077c5be8944885f25e41aa837d0c32197c30b8a5d16fa2a74136441986c619b433a82fd827e29aa179c13f0c31090609f842e80ab0dcc1688539142a125c0df81c107f20fcc5018a09083201544f382f304810ace2b58a18850b17642dd415182a2070a136c1df1335016623e805880430084470424f8c2e08be52e8b2e83df00fc0f7406b94c229745c88b47019201aa010c19b049e00844118ab50fa600fc405822f10320c0c2f68bb4845f00fc405835903f6076a010c02112f22fc430b861914ba176c28f8b6683eb0c6418f87b0804309b412781fb06be00fc010893103df217c0edc49114ce0df4064861714c229740db8bbf168e04ee0a385670a6a1892010c0f904da093c1b881fb0122099c01f89c113ce00844f7804b02760ad41598a1703de278a09dc9c106be06844e985d903b600e452e823515be2d1c035c5350509012e18c8870804308b4115822f065a268c4f18a110276008402581f513a617dc09182fd00d513665bc878e83df136401d81ee84db2ad4127c26d0d7a2454136824f0fa6208c01f880b06b23062127c26d06be00fc29e824f183224c2127c237049e30c229ec03f10be14f4438454f8b021532136c8e10a9e1ffc411861b046e00fc405835904da) (ReplayFast.packedGroup 6 0x2d40d743b98a5e2cda1dbc36f035d0ece2408b5084670d44127823287630e341c48529016e2aba1d7c35716390e4e2418a92856b2f04559849e8463106c33c41918aae1b8a0c6c9a30426279a087c1470ace10f2085c411093900fe55e849880671c440068692805300a41c5838914060ea44fc4029806600a4118803f141501de23181aa807f00fc1d5838913e900fe1c589fc80670e2c4fe84b1095213fc1c48a0b075627d2014c389071600a4340859107660efc1dd8a3a805312a4258802907120e2c2d084fb136900a625484b1071600cc1d4802880670e241c584b10952269c4d483b109f626aa014c3b909f626c200ac37503810036386838b07120ebc340802913e227cc4fb83b5076226744fa8725093e18f432f8a79001a06442c389e8801b005400686e480531c341d78681002a0edc1d683a90756281c50589a1114627b4014808702162e6401985db0bc2274431e8667093e29e415a803e80531c341db83ab075e1a0450383a914160eb44d088a313da163c00a800d137e00a44cf810f0066063403b89d113b605f408983930c7a127c3924393827e189c1c9410f8e1a0ebc34083b707560eb44d0810f140d0e4e32f8a79098e0e4a4cfc4b709520f241e6852b141d228e00a800d11450ede38683af0d020e2c00a800d13f627fc1de83b9133e27f41db89eb11470644372c10f00ed0ede2c784a9097615741c5868113fe161c50043af8e1a1a041d3c38b07120e9c4f883af13ed0e9e1d383b713fd1a0625884a909f5151e19585468c5b07240e58340807f1a0401f86e485d70bac31644f786c2145c23a85948803102420044f589ee13d4451494986c62a645c7428385060ffa490c92112920c2449448f78ad623da376c56b0dd9218e207851510c5249e23a8926939314e430849c3891619321bbc3610a2e218a0eec30f06ed00be01781dc8437086c4dd49af9812294a4c2c48b093a2af45df468589121a123b2c41508361d924a2c451093d054614d8150924f0d5c5d884e50c7a191c32f8621019a15fc1bd48e586ae145c58a8c369193121c223849a88570d6c0d143a58ad610aa103c3a5080107b61038205094607b2461c35b170d22fe2418bbc911b12445b4486388ea2ada3d1c3550f45210e2448abf093521065bf881a907b0d7c0d247f38bb616aa3dfcb7f11851e8e2e181a4854304bc150476b94ba077a397c48b093618ec52e8b468e5b124c21c46f59186054c46743a597860e92378c48906aa1932377c35f03451a165ce849c8cd312242d1465189120d4c3264629891219322fac49f0bbb0f4c1bf413d822e04f22dcc4830b39144e28985448b5f0e3c25d84b10aea11022d5c355034916462c88a3f075a290a2d0c59113520eac4d74591876a0ef451c458b88e625c22bdc47312190a8621182a08a9311cc3b4454782da2c1a2a2c4890939144e20884171301144623a897a8a0b11dc239882c89df111c44244e589122e7a26dc4770e910f7e23f83de895f12041ef41b5891616e40da44199096223428d887e816302c400f42a185421942209c47508ee11cc419440788ea11cc3b543f386ca2f9a1edc47508ee20e21a7c44d104d0d36223883c807300e45fe43458bb62f02138c27106460c3c4204045826e011219dc35506a60d5c3f9431d88a20c7212bc48b04ae06da18ec4470f790c46243849a85ff04dc097857885d3111c4bb42e788ea0332172c36715462fe41a742b195060dfa157c44d0ecd0ab625784a30ab909f60e681d304f90a9e2288784854b0d5c5ea80cc850b02d45cb427d897a12ac607427988a21eb2138c8430622218a136c44d12d5091623a8473131908ee0728b76845703945bc4229881a29fa113cbc1153630da112ca6d165d088625d84a90ac508061b98ba083eb026c28c84da83df2c945548b3e83b711ec57b41c5853616aa0d9c16904020bea0a6c14d174d05d6282897e829b05345ff40c38186226c44c8303114103de05c80f38266069a00bc1f50de1004600b801101ed023e1848a34811307cc1888bdf160901ee24081331309012e5368aec80430dac5fa40038bba05d40018b0f009605d403d8003004202244bc835106fa185c30c8a5d0cbe023c52b81b30442089a047c35106fa185c11e836b01f2023c07988ad1326223c18a841314ba2d1c29a8a6117220324567841f145103ce1a8837d0c32197c59f898a811f0d441b58bf5025a04cc44387250e42076c079820106d62fd4619813315dd0226342835d13ca0df430c865f14ae2cfc0f78bfa804303e4112400380f6012c0ba803f01f208a414a823d011217dc1b6802113de0ccc4f7826702fa0b441b8834f05ce0ba417289dd1432279c02984e503f217d4167808f06a2076c2b58002811f208c438897506b601ac142408981f2012c14a826702ea09244bc835106fa185c30c85db0cbe023c0448831167e20fa044c03f0b7602244c9408f906e0f2401f8999011311f407885950b262e6454389e30a2614441588089011e09842d786290726010c4fc4021863a008203dc04b02ea03e40e28a57161e08ac03d89a2845730f4613835106fa186432f8b3f188608ea0e2c03f00fa07144e9422981f2012c112cab5052907be2f88910838b066c277877a8337048c41b41758096066a02ac5170b21012e107858b02ea012c143820f0b16)) (q (ReplayFast.packedGroup 6 0x132e24a8656805f132c01743c38a420f0a128c35904a103c61ad80f080ab0d6402a41e3865e078a0bdc1d302f502fe1e0841d178500861b78aa10a5202fc01085d517910b7620d82cd845e2bea13ec36f17c62cda0bcc627093503d613386a6803b007414084b3097a03d4386401d839e279c1a184b30956004c00e84bd03a607341ab86db06ea0dc42ba8a190aba285c352827d059a0c0408e837b0c32176c5c68697026a05e44ee82dd0dd10a0625c84b305022852346c35306aa1a321dcc049097212ac1dc46a7897212cc29c8a2c8093012433d44a994e22d22049c50f166d0126024800281232cb430b404981220dbc20d804881231c6455a86970dfe1c8425486ff0e4207440e680870126024439287070d4d1c961aa848b0d2a0df407e8a648e0f1a8c1b687068e37106c37847198e321c8420d84770de20e2436b46f188ee1bc238cc4b9096614fc3478a1480932ab407c84b9095601245878be30a5d1c461aa89ae80932cdc024470f88e61b9e1a8838e8b770d6c2dd40f586e203d4373470d8a721b5a383c52904c91be620d86948de71adc350868b0d761bb435c468f8a721a3a376c40f0d290ade1918224854b0d8c23a89af056e0a9236fc6df0d2e1c9c23e86a505490ac61588a8e8dd7185c30c82610bb6092c41e46e588ea1b8e1ab831915322aaa370c48b08a21b5623a849a8d9312242d246c3846e14e4137450d88ea0a921dbc483076d084e10986d50a2a1b2a219c5a50a861272109c5170a321c62060c4b30956073c0e689e313ce08541098a110866268a024c00b003203042fb804886830d0428646ad8afe27ba317c61708b618ba1e9c3d306fd1aae36185570da91a9639385570dc119ae33581b685930a7c19582c88d3710741f2414f829e112412b469381ca13f2340c6470cff188461b4677882211cc4e1466188b2283232bc42302de10ea321c44917550f4e1e9849a8c570c945978a590ca918562458bec8beb0d5c58a837c8bc30f041b78529154202fc5b68aae81db08f405380ed168508be117863a898f0d5426344ed94c212821f9c1c105a70d0c0d6429d8a0e13b42584115822a0b4c14e85d302b1000600083f285ff000417f42e580020b9201cc0010071177600086f28b8b000456045a180022f2a29dc0010a7516760008ada89e30004278417b800205ea2bcc0010af103a600080e88b23000445f457380022e0a27fc001170112fe0008b22820f000408344bb80022b62258c001097d007e000801e80f30a1c1448078822f045c32b8343035512a61aa8477075730240d2438f88361932058c1d704a5029600080a501610e2e00080ad0c290a0e141878d06321e2a141c31f064a225a014c5190fe1006e09a8b268003000422180290e19000600d84a905860324000401b8ace006c2b686ea8037006c1d5838b071e05b414144018656198200dc01b08021784352440189760b0c06484b10002111c39240018e4a12242d186730c1a00041c58401093d12ee2b584b18bc21c3a254c01b0d550ff62448b1287270d44594438d8c4201461aa81dc80371c94000838d0716125c1fe8409075629dc27f801b0d02122424e863b14ba01442d1401b87260eac27f83ab096212a425d85730aba286450b805100360a7c1958b0c89c7038c5bc44b7883617d2257c4750d350ffe19285dd12890fee20d849e87e3190c31e43df86a20f7a087ca6114ba128408785a287bf0c5c1bd43bf86ae15921d8c415007e2c9200ac49500290eae1df870c874f11dc4e4439f89122c921c4c41b1391042e244810a86bf10242a2428389261102118c10d155906360c689e28323122457f40f58aea297a019caa9158500364d6800d13650056071801480370644395400d875626e2000c231000212c425b853f06be03d401984430a6a1c9420d80f9091200341c4838d095e143c57e400d871a0e2400d849f0c7629745a383df001908c600084b1096e14fc1af80330a6a19fc1c5838d0712039c32983e1016a1c942218681108508860648b9080a315b43764001800200cc29a84430e4a16844214001896212a427d800106be0e9a000c4b709620a0c39283fb0926118c29f82670066110c29a838b097608c407c82210b22271c5d88a030c76014452e85731432138c1cf862b0b8a2d1c0004221896e12a41b78b090a5e1674110845684631c941af823114110a0e25884b70a7e0d7c1c5838d05050d7e39283f1081214d4600861083eb0d7c0fa40f587160e3424b80f507fd00ce29a84b7096214fc0198ab50e4a00a43528489168e19cc33a860d0c422ee43838a570d9230dc37c4033896e12c429f8ab50e4a00a429a838d07121ab4352869300662d1c23b847f0c2219b420486770bb60f841d88087107a1b221efc52907bd006e25b84a9071a0e2400d83e107c611fc29646ad8e4a14d42c8872500521c1c20786108463103c118469b86ae2b1a1d3c3a707160e244f989fb0756281a34ac47706aa270a344c47506ae270a340c4770d3519de20d84150ced19e620787648c4f0f4c1bd45e188aa00a21a2c3450c79170e22b8a0c801b003434445af95e618f22d0c47508e61c6a006c00d0d59164623b84730d29088654082208b0f0dcc0b28a9687730a1458483b889ff0e2c24a816716fa16ba1c9c4970725131e2e181a2877f116401443bb8902) (ReplayFast.packedGroup 6 0xe1e40b8809060a1f7a08bc49700f6120408b84fd070e0fca2c8c56d11ed162628a851711b1160e41d83890ff915f628c8b5e807b00f42d344cf807a133a002c03d000915e601e85b08a8700f42d4453f88fa2bda26bc65f04a22b421e3c3c717d513561c489008033122400c43838706258a258c4510b85123e1ae886288d70e0c4b24461871221521fbc45108ea12c20f6ca2303da2872035cadd15022d0409a8465014e09ac035834902360a021cdc0a709710e5e29a8415091d0e3652d8b24870f02a413543298c8e1884134409f809a033c2ed865f013d0b9e30b863b0cba0dec36a858905cd027e01e836308fa2e340d28b3f0226009404f42f7853e0ca417b4059898601645c84021850e00821c2c63b17710e0e2bb8a5e868b0e6c55d40ef868a2ee202cc03d0aae013402c8a9d01de199408981250b6e05645cc86350ba503ce17f80f287030e34323431386da17dc1cb84d509ae165a06bc567072100f63808723091200f423b8387070a2d7406b86190cda0d54334858306f506b624b80e5083a0f72040c57d0b2500f6391869907ee14fc1fb81ad0a861ca4040846b07020e0c01e8b55155a27c409683a3017502061fb85430e5200f41c0838316aa2ab45c2812d06262ddc040801f00c227c2189c48908861aa42308313028e19b42f2863d177e2d1c5c885450ace14d406484090723178c5e1403d86de0e445b6803d076d073624183c108de108c210836f07420e8c0e68b6d01760edc557813509a6158a05dc0a90176007a2b9c5170c5d06b6223871e80af0ecc05a848100f604b40d640318102065402b8031003d157e09a82a116820bfc0b5806d0329150e2448475070e0e143808b59077114fe22886828a5b08dc53443f78e4614b41fb453b86d62c0a296c9270e0112c62d7849a87ef1ca4391869906de1c0425882850cfa1784296439180820fdc58f839089631c4c2398489096114b6366835306fa187c306849f082e1c2a295c3a30bf100f601e83908a372b740e744ff884605bc098863682d314d407380be82bf057c0b482fe88d711ac39142d389e20b4a235c4730e2506b60d6834309e206ec1f9816308d609aa278c0df01b6007a25fc37501d206ea0b8c0df02e112c61c3838501ad11ae23584b0897b10a45df43af8aae0c6423c83ae897304b41404461870e0e1423085eb036d062628a85f480d301a418d8188868308dc1a98340875b12e452083ad148d12e61de83b5147912ce0858ab30b750c4e1c283870bf90c26187831306121e7a258c2ff0b5a0212255c12d05fd10ce23a8af516550ee61ab892708ea0dec2c1858915e219a208bc497078212040e7811708dd042e239810a8737187c306861714ba122423a84330c850e2e20d8b6e853b24dc3da8123104d0006000829c85ff00041c540a58002029216dc00105fd00e60008038850300042ee426b80021712109c0010b41081e000853a83ef00042ce41d1800213c20e7c0010af103a600080e8839b00042c841a9800215ca083c00109fd041600084be81eb000408340c7800212c200fc001003d014e02981f68183069c0d4834300d7118c0df401988a22b1a009c3670509002e11b8a88800303040e781d1039a002c00c85f70772000435b86bb05221abc345868d08ee2ad44f186a106fa185c3758a6114ba01ac16d83710d690006063800100160a2c1e0841d097212cc009853f040d031e000800b083a006423f8105073500660058001083a0064146828b095612e42968a13141212cc2a18a2c8033030435f8001097212ac07a86b3051214b45e686ae8017030400084b90956002c2958a1304260a3432b86be8017073c4f380c100020ee428d8aa30502002c0728375138e1c34347826b0b720a34359400b87720004005828d0de5002e5518281077207344f184b9096612ac00584bd003214bc0638a130b362704238855f049a150c369868d13861a8a28dc3b9039a278c0608001097212ac005801906860db45d0852f018e284c4e08697049a0a2c36586870a350ee61b783b887372b2c255800b0735156e20e80b50ab51a1e23986910d1a103c4e186a3044e1a1a348c6910d8e07d436b469d86fa185c52e8b488d2f1ae428c86ae842b284410a89e684230844512467b945e288c10a8a1c8b731b0411386d88abf1b1c348809b0df5146e25c84b3095612f438186d30e2a089c34e42e586c22b0c28d8ae280ab0dfc5418054854b297453084910b7206da0e9c41b06ed01260a382ca800300040248726803b145423c85f480030b9433d80490abe000c06080010d6e0a1c00e870d1429007625c84b30a7d00060e689e3096612ac25e81d30d2e03d400e8001054a1b7a32bc4b9095614ac50985150d7203d414386d88abf0124172836b01ea007455142e580920a4c32b82670016074400980190d4a145c2af801d05c9157e25584bd0abe1aac50b46a5895612e42968a128caf0a4c33d86570d8e2f3c34846578d2e2f3c368841b0d2a2ad4351464388ea17d22dccb1b177d169e089804d0b4d133e026807f099d01de03b81be87230dbc2dc42d3837a06ec23182d28047008c1c8462f86c22c5a313cc370c5e23922eac8c31566190a14cc489053115d61aa8ac68abb0c640bc418386aa185c30c8a610bb612840c181a2874b14d405f4307891a0e920a8c30702a1)))) (q (q (q (ReplayFast.packedGroup 6 0x159c29a8147041606441958401053e0bec00d80670bf1098e232865a8427122424d86470c42082e5bf875d07721d82018c20b019200ac0188190841700ac0ffc1a90cc100c60158a57080e0abc01881b38912126c31d8a6117221d2a0d4c4510e7506462988ad3142d05ce2938521018d05560aa801e82df11d43b84161839e108c1fa872c801b0eb4006415589760f120a0c4670109049e22c8390817305b420040a784e20dfa03bc35102ad01860b5816080bb029c03b40478a4a158a015c02b14ae011c030805d017211cc1ff87b681732b742458127093618ec22c80b8824f295c221814080bb295c02e847312721edc18c8451096d0176249848b14ae0174093849b0c7611645dd41278926110c5dd8126811f0a8c2c04061808e116403040478056122c52b80f7008e2d5c54082a1168209142318467014e007c1d18155111a110c5d6404781ee0dac015848b14ae011c047847108e629540d58939014e04b41a8831904d2007c57c861702d614d45308a5d17222efc06485670a55023e01580f7011e00ac023848b0a62285c0aa84430936139432386210afe0dfa0aac0f714ae050605c81278c76144a05cc49309162eec087846508460e8c0d4408f96aa2ab409680a7003e05ac1d1808f08861394421833d0ace14d406485f8811f124c21e872d0ace11b4161888d019218ec1af84c8808f295c1b5858b01ee011c30a8b91098623fc0648147047a0f1c24980610886139442185670a6a17e41d1842d003e04b40d5811b08ce0d241518287041501861368a0c80bb0dac232842314aa06ac05c8140808f298431d8046805701740158a5710da0184153802d1762191c3108b7f1752295c01687830f02104432489c90ef901864368a57054e00b45d886470c4209a45d4877e80bb0174015806102e62df419a8bdb0f41018602e8b7d092a00ac154806102aa0aa419a89ef062e0c0c3d540618552163c325405d96fa00ac52b8279011e01840938b8500ba24b2030cb7d0b1e05cc19a8060811f00ac13c8b7d092a295c1548335011e049c0aac4830e0a108c0b781bd07ea110421a8b62824f091408ccb7f12a5023e154858f00c314c4047405d892a13fc0c8821303660d2c02e84ba808f042c4b8402d88e621f2015c11901ee05f452b819f084e018442d813505422d044e980a7003e011c0b589dd022605542e985cf024e00ac01689e3157227e2030ca5710da09a430f860d021621f2018ca5716ae09145bb8167092a03dc27f8a81026a2d0423280a70062007c221806105961392044c56d011105860b0801e8353007c0538a5482e713fc56e8213039e05cc0d484bb078d06ce1e381a8832313fc28d411981ee03ae5ba834916ee059c075828109722d2a047c94d125a2b84047401b86d6006a081c1ff054904060bf89d681db0c744ca40e994c20d4418b8a6e819714242014095863a170a049c3550755008e01185ba80ef02e400f4023804604642d4876d083601dc04984b109122dbc41a4093812617dc20d8583091218a424e835506a218ec323880914ba1884334837f0ace16b453081b705ae051c20088168127106c2fb83a680ef008c2d4876d104212245b788cf00ee17dc4b940778912008c4108477093a18ec52e876d16de233c26a84b3125e168c2b68649129d008e3b685a90046106c13e40238b522d8c59b84d30eda046404980770046106c04a852f096a142c0748651130a164c1b884e6812b1db42d48119012601dc0118ab51096064443f402388361224467802304fa25ca011c41b02fa025428c8bb90c7a190430086090b9616d455a8253079e0404081854d10de13041de80cb043e008a03bc5a90126008403b80e988e6262203bc76d0b520464049802107a2106c03b8b3701da03a203bcb3700ee122422f80ed826a098c1db40e98eda01dc24485a9071e12741a8863b0c8e298431080ed130a06dc1bf8567028e0c0407481b306e22ab417c80b90546007a22fc85d0e1e21fa1e8c093091216a4010876d083625cc5dc86410b6a2cdc28785a081270a4c3b685a9083604641e8809314ae16ba049c489012611cc5dc84610c82191c2da8621166e0dfc287854f13090f462d4839b96aa04cc1cd8aac859f05641678004823316ec3b6853d02320f4420d85b708bd16e623b85de8b6f12c455a8353186e18642ed8b730b6e1ff2258c6f10fdd0f463b6841b0a7a04641e8827d0b510f463b683d107ff106c1ff445f87fe1de434a878687a31e543dc8191883611cc04a85190d022ee422f83d10cfe18c208cc4b10f5d019608c80648127106c4808093032114f64ca85c50b7214f43b6841b0eda0ffc3bc86f90f0d14f62e2886f091616e441084770eda106c3d7853d093a18ec31e8a610bb62b14461894f0c9224ba2e2cab50a79160e23b8473105d14f62dd876d083616a42fb85c50b721db41d3c53d121e0e9c417453d88e614f42c145c58b721db4410847709a916ee001876c8b732c3c2d445b789120e3225fc56d129d03a642e82d7124901de1ba823d06d603dc03b84bf01d209ac5fb81c080ef057409680768b630d6c0d245a98b52265a2c8c5770b2228622d7c90f0be221fa2d6cab50fa1155e2ab893e8b5326541a2897681ef0dac07b45a7814e1194140826b023516865888287113d167623a849d15622b0a2c9c56d118d) (ReplayFast.packedGroup 6 0xc39e410d8f620b0c086823116121dec1008ab50f52056c3cd42318f760b0c3cb822704621dec1b78483092e0394065410d8f7604341614231844e08c43bd410d8f121ec408687970f620a243cd828d064e12a2086cc37044e185c3bd8a5d155a043409387c285970c0c3b940cb8b32166c269852f0a0e032a11ec4c317222efc08980d10ada0b3a047c23d06e2023a161c7c50f6200743dd4155898605545c842b388361d4a153c451064a0f4a152c3530547103c4e142438486061214ac29511690a761a881d70aa60cfc15c42118422190214acac312350a0e2bb82b284f315ac272408186ae122449383b905ce186452e865f010219a20c1c31704f1024604881dc81e70d5423b848b0306126c0bc80f304ad09f620a896884f30c3449142718dc2098e55884f680b32a7432e8a6100b1091e208865083fb11640fe422d98721c1210ec3530ced061e208859c824f29745df8567168e14d45308b910192130c0a38126830b0dc456a414186e20a240a0418386aa061c0c1837b0bb20614276418794a60d540c1818706f5084e1458212842f0d4c3e34213867227bc141831b0ac100fe207803e842316d4588403f891200fc2cf420b88a21e4a024ca5d14c2124c44684c3177e11b402441ff891603ba0feca0d08a211343da41e186a60d5c46e4181882a21d2079c18107e1006e25d801a8013002407941c1826612e20c1c4770305000621f8000836b0034011410f8912043a0d9c3550719065e0648a68832b10544c0419188ee0d540bc418b86d2041c2cc41738a2a1c5a0b0c47708e61fe20aac113099d050e28a8642800b17440024141966e2d8c269852f096a142c2734101861e2cac52c8bb481ff003414940fd83820d2c0a083f281f7124c2a84001952a0002066c4730155031e29c8842817b04044ef40858cf6021410b821d143502161088a1e80f3128c2564041963e2b2a00dc01f00ba0212006c0410ec602f411e8041001a006c55a848904e217dc13683db141a126c31d841b14c20f042498a0910da2e44446845901920fac1d182a107ae01e40aa40bd80821d8c0208271003617dc20d83db139223fa055c40f1391010613885f7001a010432480aa80f30d94548404184e201e4221801b0082136c006836509260f0405e829f16fa12240d9849b019218ec0ff82a106561d2c44682a50746019c0f18154817b09c42fb80ab80f2110c00d804109b6084a03cc041055e2832023c34511110106023835508ba011c23b8040808f006c13880470c76003452e80790bee19241ed834f124e210203cc5f7068a0e7c4004047803601041ed85f70a09010620d8544806f113443b403588ee207a008c36d08ca10842cc80470b35003600682af0036136c13885f70ece004431e8031882a127a008c65f0ec603343b8400d8036003422182710bee0f6c2988a17005613942988a170d5a110c18084b6801b09c42fb85310036003450b802b0022280c50680ab092610e4211843d078207f4018814301f606540378501032100c62fb8a0d084211941ed80bd008203f41f089f902e610241d485710a8a2a2c4aa803110ed00360558493002210e42108465087a09c401a800d02c100d62498a7d0c72193a006c1fd14f602ac24980110872108421e8567003609c42fb807909d613a40f085c7006a0f540068073052900d605e82e1006e113452289b7076a292a008c2710bee14c405581fd00360e841d180ff141a285c01a80fb0022149c06340fb828605540cb8195045a30a2008c3a30782124c61c801107b2082a01aca17141a010401a84a7018f13ec0c84035817a27040b9826307c6271c1f680fb0786268c0638405006a137207fc3a304e217dc0fe801b01fe09e4265856703c2105c13e8b7681ff07f453d83a1015609c42fb83c10036062c2b3824701fe10fc0da83ef03c2105c2268a4883c30f6c33484e50cea09b43108a8b06f906d605e81b507ae0b6207fc0bd074205cc13181b481fb02f402082e080f311940b980bd036a0b8417181e08023284c4e080fd138e0fbc0088a0901fe01e44d140fd81fa03ec50489a307da101450a8541142109e60e78154836b29ec0da8ac884c705cc05e83ef07f20f8c0f0c3c3072a031a0dac343069609940f08294831702f42498263087609e4210839502e6031c1f283ed078502ae00d82710bee0f6c0fe816d02ce28340da80610156062a0daca0d017a062e4e08147089a24844f7818b134603ec07f81b510ed09f61f78a0884f3098c21d8b65084205ca020c03700820652138c679083e2822105c41b141107f600d820b08b207f2105c459003609c45be820b0bee01f450689d304f20a7420b844f0f821a243c24271866a04c44f7420b80fa19e420f8a05139a0a7422787770f4212cc3db41fd80fa0abc0bb89ce82ab0554055801e82ef1d2439d81230eb1033656980cc826305dc09841918b0a28420bbc309064a0c643ce413186121e9c18f891e80572b84496401b80560abc0158a570322006c2a48bb10c8e188413487588037006c5ab801b16c606440158a570a922ec4323862109ca159c241836b0356295409882c100ba15b4105864902ee0bec0fe829484172ea439a419180561d8a018c63b185e191a00dc0310056295c20382af03fe2ddc244849b0c76191c5308a5d0c421d2c5df8b470986)) (q (ReplayFast.packedGroup 6 0x1af448c4001800225e200ac44b01d9000647081410b6605cc1128027013a0004071898b08fe0054114852300ca1254027406582fa11fc1ba8064809f0f0405f846f0842081a00ac015186e18644af830d0106250200ac8191016054400a883a800302740138225028216cc0b980a508fe013c11480e5092e107400040a592b2244418686c314dd013e61b86170c32176c027847f014a045404380e5083a043208ac1a1107a048c22d838d11e5043624b869b00030f740008532814b1ffc3618818813b0804013c225028216cc0b980a5004e027461b861714c22974443817d02d2053204ec881058a2562041c12305360772027c8311276060c4ac812307be0a6c08a4027814a099c112817d028216cc0b980f905a204341b4829f131611fc61b82290c32143c28e86010b32062c0c282750c5a0a2c04184df046a279c19389c704aa154c02781f913de01fc01385f3058217042a189d3023e0272074c0e902d312440b440a5844a05042d98173014904560ee8618814b093423f81f1078230dc30b8a61022a124c61c822101490936440869d12210456126847f03e22e9408a424d91022e944c7422986d2166a10dc3c10435089611284370451019624b80648497159c05c4229844a00a423f81410b6607c40dd8229047630dc30b821312321b0c4b141ef83de123441d42298f361ea436182c2837716cc11581ba83e3215c1e0838d186e121424686171116181461c800b019202920ddc1f10f1212342ac4065878203940dd841d08de0194234416982d21692112c491044a00a461b861714c229740dc85a5040703241d2418f8406063a112cc370c2e29745978994844703241e08493043730e4052c493083a02fc299800107460292109c24f186d07c61c6879a83df0e343ff41df865e064a0eec60b0bb6068415c82bb049a092c128419d86320b82052c0a507c905060b9836f02820a1446d414186de0a140a0414d829a130a0cbc5bf013905061a9819702e60504440820112b20c340258bb5131e185c00a86c3122105060b98353032e1244162838d12b20504488419786de0a14014418989522452074c80b01d220ea0b9c3c9005205f4229415b864a12a208ac69d123104360be821281d303a45d24105832610c40ce40db81b601d40978192813729741308bbf0ad20452014c029131502260148975021a0224440809b161220c41aa822b12b208ec4c7804b06160a34452409b956a236c1a98911046e14e404d895904de185c0ee409b94ee2de42428196811300a44ba810d0922026c04489590a6e30da044c4910112026e46d8b0910620d541c68289122102262488353186e0e3430b861d1222298452e85fb01ce0a2c0db8bbf168e22940a385670a6a1004312893b03e20c540eb822309f2260a014c10d0052026c4bf8105167e197452e815b10e202240f7890314f6138c4be8aed12a1056e014809b12fe0434082849103de240c1448188820b0d741b183611262208c5d788d0813700a4086810502b60a24252861b12da0d5c23c81730cc6199c3018621162e0a2c55a8301109a211418f839310be0b1c3e9809b138a094c084821a82b70414014810d03120894146822906ae11e428a8173162e197452e83a10456077c1858aed02b508a6447883f06aa080411d830912ce012c4cd422595ca0dac5d780f70166119c23881a7025a0a3400d888f10be21141ab8515062a2c5a00dc0b309e20b4c0b1801a831300a417c41058052041414482f8820b00a4086849105f204142488ae5175e11c4146818906ae14540f78b17075623ca0c4c91d115a251c5a48a5907250416082847b06aa0e340c4891c820b20fc3ff835703dd00a601489788113123411d897c805304341a080290512022206ecba10d260d2c0ae816304d6041406e41f38bfe181452e8539164a07cc137848504e60cfc06482df028e06f20adc23b115502260148b0901f20224180831918160e54191884504522262044c02916120b64112815b05ce02241aa83790c2e29740ef804b18220e0a0efc8f903be0ea2044c7ff103214e40448c1082b71f8444a815b11350896112822b05cf215c3e9853906aa0de430e85b5153e103443c4225908a1f845be8355044a22aa16ccb0901f20e52114c3730b7900a616c802905ce16cc1148c0b09c60e86191884484532ad41bc861d0b6a213428c822910f100a616c826701f20b9c1d08be90b66099c07c83790c3a16d41af8029074d0eae18a8894875308ec4b14383847624621a0c28b06820432049c47b01250d0614682d986820b9c16c85b3071a12142468a7704760e0a1a0c2e706810d7e1aa86550c3218b41af43a1844e224c36783a0874f08a4414439589220e541aa838d0dba22541d0c32306bd0e565f484a90ffd0d7e248835508f619543d1866b098e185c04c811314c2133c0dc434185b216cc1c68491109a07d43e942d9916e0b643ff431f908a0c2c433431d88f22c5a184c967061622b2163c29f058d0be630d84a5142504de1a883790c32197c59f88e9038a259a097c12f026e007a173c48315020b8e59b8aa516c508fe11f80dc85c30c8c44c4005800a04aa0e5c1c90396098216cc1f5044e240a16bc1e5003d00ce0198b2e859f2d1432e40898ce2181c337860f011108f60ef823c8587185c61b423186060a6c1a0410d821a) (ReplayFast.packedGroup 6 0x1074299862307b9006600c803d0eb1006601e8019005e0a4c1cd81fc805f00bc0da8487088e009c2fb880500cb11cc029402f900e11dc2ef88bc803300f400c875b15a6143200cc03d003206d4243802f088e019408b8245158e0d5c4a1406580fa191c3108abb06fe0c943d2402f890e111c01384af1019006601e8065003222ec1be861f0c1a0d140174019807a006203ec487088e1b544a14019917601f400c8475128501f61a287a480cb00f40328079868a2032032c4770bbe0204460406389b6009c56383530e85015e2238022807b0a4c01e805716ae015428280530369015e149800d0129015623f85290451014e11788c8807b014c01e829300d60d140da84870e7e05bc1534053807a1dc426d8080807b07f401e80550a1a15540358c3b00a50156540846314ee0fa41228b4100d60314147832f00a6140c1568a19041a0b54465824712b500f60fe8057036a00f423a848706ae015201ec03d06020dfc30b805b94ba0ff202bc34506760df430f860d09120f6c24e84171056177c46a4055888e2b1a029cb0d027205ea021c56f0d0900f641c835506fa185c52e866915da159c2c38960805f042c08b893c805330dc3288617082229745768956804f11dc2ba4007800e25e200acabb0c2e186453081b9013e06da008c47d11c9001e4a080011332001c00a828d14ae06741bf86190bb6004429f883680230dfc30c865f0bb6001c008801505120a341a8802700522524078850f13c6010c20e8658805308ec0f74027885e1dea00ac011002a0c5418b80270516038c26c80c2804f0c5c003802700ae1e6c0148796804f009c12087f0804f0c5c013802995760aac30c4027836206ec3c7401580aa2382008c011051a0a2c18c835106f2186448a88e10a2e08dc26b4011802a00441448189110d0056013801504fd005e1b883e6802b001c1488015033e0d441be86190c2e29841e480f90c5a12440db81b9114e238430586010a2e005c26b4015802a213415887d2802b005415888e0802b0d441be861714ba001c07480150fe100461a88007062a00442408ae4802f08e400b4027862a229a00bc29d0162009401e8196802b0d441be86190c5a182c300861714c215cc15886270a2e116c3f084d7053a02c40dc8239004a00f408985cd025100463f082f306f9001e0008007128e24ec498847900a617d2003c0010052001c00882890516186c44988ad1142229400a8359063900460008029000e00441468017062e23444ba890312fe009c1ac8ac3046e0b3a00bc0010c36005c46d899312ea0784488837b046e135c30c40178002186c00b802f12fe24741008136805f000430d801706ba11e403285950cba199c310837b11a2240c3618950802f016c0314007841e00040148015000e251c49d893106ae11e40298b16800f083c0148015005e000400382890c3623a446d88d106ba0c72003c20f005200540be80010522001c0ea825f002e05d403c8201066207b403e8346802f083c0148015002e28c2003c20f00520054000800702ea0d441bd861700f2080403e891103e6256203ec35106f6185c0008515123a07cc4b3407982ea0d4403183af0499001e1078029002a005c5188017041e00a40be800100f2001a00bc20f002d01961ae84790b2a19743338a5d0c420dec28f890280c725fc44784a91239016e1ae84790b2a19743338a5d0c420dec4818b4910e100be00082490c361294107802902fa00545188331005e28840eb8947127624c445d831c805f083c0f381e90c8a276452789bb02fe08644f082f1144d009e468802712e90046017801080a714544a3402f915a14544524015802a01944504027920625fc11b82e4802f00a40be8338802b0c6c1908930802322b44508899114a0d5c18b831c800f143c0038017099a28745178085043e082402d89a4800f22b44508a8511310006000804f00020a24017808902fa0c9c00080271612004419b895f15ae00545118495098a2d341028be100c6110400389a5027a02f2008c001004e2c24044801116fa155405289788023009c000801106da2f4c12d8596802b05f42bb856d08ae00545154027811205f4013802f09a20972017c28d0001009e0008289011205f40768011053e000407c828d064e221c013898b005e0d2c000825904b6270450983cd062627e2017c9ef0022000414f808906da160417782eb05da28644ee814b02920aa41b6802f0b2e0b0415f89d304ca05fc08489a2805f279c0e3824904be0af44f18099011a150c2bc85f30bde014c0178215031a0e644fc402790460e54418401582fa0052008c01105120002008c9791282022418b80ed002205f419a808280230044013820110e1009e03e80118112000407c8011120624c44ba8b490cda176c07681db104500460be8017002212a4488835f0ffd00460be8017090612a4479802704d2124c00886171776049c1f5804880fb03b403e8b7d110d01f64a0898b011205f422b807d033602dc23d85ec816f02240be8017000220ec22589d5051a0ce2041c17d01062502044c0010bee022201cc26b08ca118c0df81bd0692037c27880390235013e05b8529009d03b65848000814b029441d856b08962cbc192858c814b18ac4ca409d865e28da03ac19300ea07aa041c07d0336272a032c3171131013e23f869a804f))) (q (q (ReplayFast.packedGroup 6 0x126c31d863d14c2197c27284c30ace051c20084f70231032e5ab81fc8137019c038809a817311d4471407180e2238a04dc1fd0a221efc12584e480cf07f45ab8017956a019c42480670126005a026c053119d005e00b80670fd9005e03380cf06d2005c1aa848b08ee126c323862106f60c0431e85db14a616ac012833d00fe18ec53084a1022604740a3804d0df2099c15481fd02fa0e0404d842701b602e204dc1590ba6150c0e4809a81731b140624017891611dc24d863b00ce07f405c80170de902e6067806708ee07f43df8369053e0cac1b880b5019602e40f5810480cf2ad406980670f9d02be24484150c99019e55a80d3019e07f406f80e9088613bc113887d08fe08a428e818b00ce30dc30b8a5d015d03a606f8ab501a6038e03e808481bf2ad4069886c81bb103c15a40db853e0dc41648401031e0bd2069c0db01a607f461b861714ba0ff45958bbf106a092c40a40d381b6099c15481fd02fa022e37c8477091630dc38886170c3229842ed84a1037220f40268113012e022c09580d304ee173206dc81f04da11dc245826716e2126c31d863d14c2176c41e86ef012e1bf40aa4017853e0cac00b40d186a61592067c0d1019e0f6c04088cc81a3238c067c3db019e020406880c2819f034406783db156a21cc042c4890109034606880cf07b6122c24d86470c4230dc4bd40d1819e0f6c24582630935033e06783db1072020440f40cf816e004413640cb83f6151a062c4c3099e2e42061cab510d902f643e888910da2f5c42440b7889a261a05ac29f1662090c09740b19086139419e813b04ad02be59588648083107402040ad884e0a0a055c4750f81029606680828127113446940418902156c05a8040810f11d423b87d4810b2b1c013821680fb11dc3e7406d88ea222200ac5390a5900160418093003201b403e8015010e122c052808508ee03cc1aa871106fa185c30c8a610bb606e425085ab019e034408980250e3a0012052c0870916009c41a408790420ba40554015810601f400c809300da021c052848b01f202b41a78695082a261c3848011002902b60568413018d02b61ed80710916009c19e849b0192190405f85b5072e20aa052c26d01060294055c477018d02964128475018d021e03e80190106024c0368087010602940558695081e0652055c505015620b2052c0830916028406481b90bd219cc1cf40a1892611fc10d4087810601f400c809300da021c01a80ab12e10276207827c810f207c136847708fe088c19e407d8032020c049806d010e01f43e74087803221b2036c09d014201b40528977015a2d041f48087094a284c2c488e70afa2642056c7bd11be09c44cb40a592ee2d5c0ad87bc81432214036809d975e07f2036c1fd054204d45a080ad01420bfc030806d03be0a42049c0ff0045020e02888ee80eb103c1594073853e0d9c09a8b4102be01d2028c05108ea020447f405180a201cc223891280e700640fe805110a6122c049890500e6246c1b3813505ba1d5c1dd8baf012a020c04e409383fa024c2458b57004e1fea049c1fd16ae24043fb8089845e2eaa028c01910a6014448b4073804e2002028c0a500a1019e195816d0ae20bec279843c80a307f403980ff16ae122c2bd849b0c8e188431e85db0c762984213817d0112019c19e84a104f601340498a530b560144089802500fe056414685d30d62150a049c28d0fb1019e245849b0c7629845bf84e5098623d42b381470656012417d828d00cd0226245857b0936191c3108093004e0222049c8fd0fee03bc458407383fa0da423f8055028a166428e810705262d5c057848b012618ec3238621186e09ec03988910656040a057c03501310296226890880e701cc0288088813f0f04249822c813b241461b88b880e701cc47a40998e5e080c19e409588ea245a049c49b011b11dc3fd4089986e1f8a039cc37115d01c623a83be80bf11dc02f403980d6200a00cc019007224b202fc41b0b9100fe20a8376807300640fe803900be08ec2bb803f04760ba422a8a4c807f15ac25f403983fa00643b18039007e01ac0da403f807200fc011806b88ee014a01fc03908ee0a840b3828f065e00fc1b98b790b0e07dc16d856700e62cec272403f929a2334595869f16e500e640f806b026a2f142318a7700720a0c011403986ce2dd4075834903c60a3a00cc039007e00640fe8071003207f401f803908ee08ec115802f11e223ac476856f081e1a12038c0090fe900fe01c801903fa01f4044823b00e20024239803f1011022600c802f03f900fe223856b007d01c6402800981ca125c5d08693068605740b182ff001203f4140401b8a762b9407b812d08ce006a01cc019007201c2041c6190c3e197c30688c9052a243a038c1fd00be08ec2c8403980720062022c4510eed00e60fe803906ca2e8406e834b00e202bc0f28ba3008a2e2c132403983fa00e402f807d04760e7c339860d0cde18cc24480e5092e2e8401786930686020c0a380850a0a126420480cb0ca60e74183840f105d02162238834810715dc19d80830fde1f9c2b582b7061e02743eb40838202205c40980331035017e1b9829f16f20cac0b2805f02e2036a01fc539007d01f624481b2807b0d5423b80930bea0f2c326402f8476039424b869302c600ba01cca81168202b40508038805f) (ReplayFast.packedGroup 6 0x111c2b24029891200b4277849b0c8e1884029826910b900560148015002e00ac3094015808200a400a800b002e2cdc5b180470a46120420d849f00f6109c174404780ce18ea020c029002a1d8a014c04700520024424806d0052017c0048015008e2124005848100c22cdc5b186170a46005c5308a5d008201ee01183c101f501b6245801715d202e41c7405f8c76017c033ca5d002a002c240836f002e0f0403383fd0045017e3238621002e2ba41be4047805200543a74029868a002c00a8029008e122c61b861714c206e4064861f0c1a2974364853500be110c0878493039a02da02fc49f08121382023c2130045010604883fa805300240148046807702044444029802a002c004801710b60dbc1e0848100ce026a013c48902f10056005807b0081002e01488cd007600a401380c900be1d8c0048027005203240738489002a06e42f38607001623fa00ac015109d00ee40f8029804e032401d83550052122c533406184d201f2026c009109100fe1cf80828077009c06480170076122c0dc8a610c2e30dc13487e4804f01344668061009a009c01f848b07161d8a01fc04d007d0186004804d0f96009c14b80350e8a17c43fb848b08361274342863b0ace29842618061028e01b2030ca5d00c1013604c804d001216e437c8848809b025c04c8027002e01343a6848b06aa0e3423b871106fa049409086170c32022c3f9404d82fa0134245835508ee0212026c48b06aa013204bc027012d02663f68099186e187c306834f07f5026e11980228133009c3a184db0ca210543a3409780121d2a045ca6103960312038c47708e61f3201fc00910d9009e013800900e200fc04587cb108e21ac0fa884e807f01c40138009012e21b4466848b05d202844b5803f12f5025e01a80c711fd01c6013800900e221b4045c81f119a07fc4b84071804e00d4038808b12d5024625e84c28117111420a8977074a1842038c267004e00d407c8009002e01c4436848b093618ec31e8a610bb624b437e88cd0b6210ac04b8121018901c60138035001201c43e5407d802e22f2025c6e5131900ce245855c804f00a4013803300961bb446b404b8052009c0198227032a1a52019c50500660d4402582a30fd5012e340848b177220b2019c017100a0a943f240278052009c019804b00fa0d54616848b14c2297425086690b4a10a429a80bf11bd01f6014803300fa0d5423b848b01f2021661b86170c321c4453085db024a048425081b9034a18b41c684ce80fb005c45e8355091605f4026c38d0115012e1aa84770916064412b849b0602051c31e85db14ea068a019c0270052122c01987ed186e185c5308a5d083a128433485a5028e159c29a8391009500ee00487ce80530024014835100fa02bc43b4029802e216a013c027005214142218009009a122c24d863d0bb600ec4668bc112e100ee22180290a0a0024013804d0076031c3fb403b804e00a4282848b103a1fa401d828b0fb50186595880e809b1f2c42380dd10d500ee221804c804f00a428284430076122c24d86470c4209a42218027006500e61a884890ab900a6014844301f2002401c8061006a122424d863b0c7a29842ed886d010a0d6c21585b10396009409080c70189021601a844300e30264029882080c3110c01d848b004e1054413404b846620d201dc4430012038a01cc017088600ec01a88430a6a02fc01c892e8077110c004803308ee0d542b280848067005c4034029883a2822004c071156a024403080090066005c29880190052008c0b3803a806700643a787690ee210cc019875f16fa008a014c071156a0244244809b0032005c4de8029119a2314574804a80530914014897103b225ea04dc8b3121a061c48b403b81d604cc060803b15cd0246030807100e7005c1714071822e0182004c00900c1018e54e897a80c301c403084890e3623345b7841712d50186030876309120abc0314071802e201c3f683590912207c55a838d0ff501b61968b5a80c308040368ab504760064017806112ba237c489823112ed0186030806f118a089c4ab406f95da296403b406d956a0064100881500da08ec41a406d95da19d43108077103d018655a820111fe2534030854a80970c0c02540678b32166c26980fa80c323340e2894c80af0c140e1404d8a32103c1088498802f005c0fe804d18560f6a00bc0570552005c002805103fa2d5c02680350fda30dc3b5861680af11dc026c2a9002e014c002401783fa005c02b8073026a0ecc0338061009a2ad42528a1300da0a2c053406d83fa04d41d9861f0c1a01b42af8443093e103c0c0406d80da13bc188841880af2ad4026806700da018402b88490d0213bc188802280af2ad400b804d00c2019c14b805700de212202bc1fd065e110c02b80bc80df1a040368bb080c301340614057854204d41b38b6b090206bc05480bb00c201ba026c01703fa0134049807105d2015c5ab8a8108e20244039c32b00e5024622388e508d501c60268093088607f400b813506ce0a842af8297065e0bdc0388353012212040d780bb02d601ba048c09b08e602444ab409b891602441c7875e80df01bc0cc4071809a07f422180170abe024c24580cb12f6074c3b1404d802e07f4067809b00ce02e4038804c813707f400b809b019f019c0678c2b01a1033e24581fd0a22)) (q (ReplayFast.packedGroup 6 0x18341fd402b862e0b2a014c015006a005400f80ad091200945bf88148047005440f401f8912005400f800f004a008c01c84db0eee0c5c25b4025836a003c00a8477093618f42ed88c3085605dc5b887928047005401a801f004a122424d863f0bae003c00a800d00461dd45be802b10da01a405881fb0fb5009600a8748803f08cc00f80250baa1eb2012c01f002a003401a8775156a00a200fc01f0bee0022010c0150fb9007e00f800f03f9007e00a850504f1005602081fd002a0b74007401980a6003a00ac0150032001405587ad01021f0200cc73b002a003c0b78052802b006c0fe800d0012003c010805b0c76111c2a48bb0801f002400281b4801b01040078015001a0234017801911fe12243734015801a00bc00c8015004a00da00ac01b001a00b4399400f801a00bc0078798801b010400f87ad0086003407c8009036a00bc00c8233002a00242fb85110711005607c8009036a00bc00c823301f200240da806b00ca2072006c043005e006401d800d002a00c40d685350f5a0a643bb4031808600ec39d40158912006c39c8731007a1cda006c043007600bc0068015003f1224017801f0031005600c87370f66005407280a10f5d003600d800d00621db201dc00500760022021c02f0912006400f800f0f5900be00d802e807f1f343e48411008500ee01f81b4806f08cc3a840318082019439c402f806200bc429841b073e19cc3068037093d00c63a5802f80620124025802f009203343b4803b0ee20d143b1403b80aa005a018c04d006200ec2458083012a1b9c47f403b807611fc02781b5001200c40268051011a027c4894051836a002420d80830916127431e85db00a21fec461838b0f2101460da8009004611fc04f404f85ba00c2026c5f10061011e22381b4806300c43aa403f89b6014a018c48b164a19cc30682af00621d9a01dc03b0be201d4006803f059a243a01fc00d00ca008a01dc549001a014c3b6403386ca0cac121804d053e035459882d6805f185420d8a610c762bea007c00f001100360fe800d001100b60da8008801f00bc09681c1005a003c02e402f81ee07441a4836b034e169c0d5402d892e04cc09681c1039e03f2015c123103d00561548427000a0052014c449090e126c32386210baa053c1ef87ca804b0804056401f86a20e3200dc00503f900561008335026215ac212400b86b618f417e8646800b0024144801b000a11dc00480f9002a014c025800b0bee007c37b8929005225ba00fc48908ee0d54040838d1215002e23b805300961224005835b003e27241c6809c803f23ec483831906bd005600d800508ee002401280150bee007a012c01b001200ac1548201124227bc146833280370024144801b000a11dc2268025089a11dc244849b0c8e188431e865f04d22a741d889048037122400485f7000a11dc0be80f9089a00b424d863b0c7a176c0178257067a006c012c0c70105006e52e8a6108ee0d6c2d8842b039601fc0128121003500be244849b0c8e188431d8a5d005e09a401f402f818e213a016c44d0912001423b80090056126c5bf86470c4209a401d82010816272447a401f90d2020443d401b847a133a002c009000a006c5d78b0914ae007c436848b005a25c4247897a805b122c0048933125614542078bb90c8216d414689290a9a13e444b401f800a0024059836b034e04b4572847101ee2c245d780f5005a00240178351008e007c07081110812270a017c009008e007c070811108121a244a1402d800a0024572847114ae2c245d7801b005a01640a18888805b21840a18858800b207c002802d005e122c1a8805f071a0d14400402f8012122c1a8805f009e00bc1948bb8805f0e343fc402d80a200b4043802f082500b60288473000a017c01687cd00660582028c0610012019c01782010476015c146840f00a1019e1a287d480c300141a88061081e18a2030c00500be002402787cd0ff200ce019839e800b018403c806100be020c00283db068a0d34063406180c2017c05240618012013c416405f8512002202cc6e311050146004802b06a20aa400d828900ae11cc02888170ffa1f7c1c3807703e6185a028c48700a2111424c863b0c8e29743108393164a1f6202bc009003600ac417803315da204a028c06f1021013619580b4800b109c002404b85520012024c2a900a1011e051823e808305f40fe403b801200ac10080e509fa08ec4a5828d028e25cc14d8057113900ce1a886750c42055c1008812805b013c004402b85120062014c0d900b1005643a80cd10a1002e0528934801300244668009002a005c014802d001500a6004801512e1002e25285190a6200ac52840098016122c004801511ae11cc014835101261572014c00900f9002e0268009808e122c02084730052002400b800b06a600cc134861f0c1a1274204861714c206e406484a1028e2974221831915f219a429a80d6801708743ac40098082002423982a48013002c0208473001200ea005c00b008200a400b8b55155a12ac023804b04d20e8c0248616809711cc1a98937089a1592023c0410012005c42d887706321134205849f0c8e18845da4041802e0054016804b127100ce1a980328053005c014802d0a62285c2ab8996805b0054039800a8053005c00a8041001200b4014404188e608cc49c402d86a6) (ReplayFast.packedGroup 4 0x180070002001400680090026002a006c001001a002400e80168017003400780110029000e001800a800b0a3428080191421000600280008033001427a4017800a262a00ac005106d001e0028006801f00144704003800a000a006c0051331002e002876e801325e4002c00d156a00140fe84750031001600281fd00d6003a002c00903fa003c0028017001a005400d87d50e82002c02a8071007d006e004801703fa003400a800f02a6006c02a86491035006e00a81fd001e054c00d80651025006e00481fd001e121c00b8015001a0dc414f832b00160f9c1c288328017023c019400980361224004800b003e1d641c580471179007e0fe800b0112003a005c009002a201a004c01b0016002400f81b5004212240d4838b0415002e00580088043007c0078009002a011200fc4470011002e223800e8013006c00a801f07b6122424d863d0c8e176c3108021118600243e0813f0caa1eb2004c015003e0f6c244849b00420d6c00680090046009c0058315050e22a2011c015003e0f6c244849b0c7a008432f80628043122400a801f00421ddc1fb8838804300541ed800d0012008c1a88027062a0a1c010401f802a122400f80ad001e0094014835100560dec013861f09b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18164 : (runProg 6 (evenMask 217) (s18164,get4 s18164 0) p18164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h31 h42 h56 h60 h63 h64 h80 h88 h96 h100 h103 h106 h112 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) u127 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s18164 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5113,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R (R Z7458 u16 16) u80 80),Z979,Z979⟩,(R u103 Z2026 103),Z3528⟩,⟨⟨(R u65 Z221 65),(R Z5280 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u88 Z1183 88),(R u109 Z2364 109),(R Z4032 u112 112)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5536 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1413,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z4527 u42 42) u96 96) u106 106)⟩,⟨⟨Z568,(R (R (R Z5754 u42 42) u100 100) u106 106),Z568,Z568⟩,(R u49 (R u1 Z1669 1) 49),(R u60 Z3061 60),Z4925⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5142 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1010 u24 24),(R (R Z7560 u64 64) u128 128),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u109 Z2121 109),Z3619⟩,⟨⟨Z275,(R (R Z5368 u96 96) u112 112),Z275,Z275⟩,(R u93 Z1286 93),(R (R Z2461 u16 16) u64 64),Z4190⟩,⟨⟨Z465,(R Z5588 u100 100),Z465,Z465⟩,Z1430,Z2770,(R (R (R Z4654 u42 42) u106 106) u112 112)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z6787 u16 16) u80 80),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u103 Z1808 103),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z4984 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R (R Z7758 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2241,Z3761⟩,⟨⟨Z294,Z5441,Z294,Z294⟩,Z1349,(R u49 Z2525 49),Z4314⟩,⟨⟨(R Z509 u106 106),(R (R (R Z5633 u42 42) u106 106) u112 112),(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R u56 Z2841 56),Z4751⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u109 (R u103 Z1899 103) 109),Z3373,(R (R Z5040 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5245,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 Z1135 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3875⟩,⟨⟨(R u103 Z333 103),(R (R (R Z5489 u42 42) u106 106) u112 112),(R u103 Z333 103),(R u103 Z333 103)⟩,(R Z1382 u31 31),(R u49 Z2579 49),(R (R Z4442 u42 42) u106 106)⟩,⟨⟨Z542,(R (R Z5691 u42 42) u106 106),Z542,Z542⟩,(R u29 Z1509 29),(R (R Z2995 u106 106) u124 124),Z4847⟩,⟨⟨Z921,(R (R Z7391 u64 64) u128 128),Z921,Z921⟩,Z1972,Z3458,(R Z5083 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5121,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),Z985,Z985⟩,Z2030,Z3555⟩,⟨⟨Z249,(R (R Z5296 u42 42) u106 106),Z249,Z249⟩,(R u88 Z1230 88),(R u63 (R u45 Z2385 45) 63),Z4124⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5544 u42 42) u100 100) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,(R u60 Z1417 60),(R u113 Z2713 113),(R (R (R Z4561 u42 42) u100 100) u106 106)⟩,⟨⟨(R Z591 u16 16),(R (R Z5796 u42 42) u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u113 (R u65 Z1695 65) 113),(R u60 Z3068 60),(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5152 u100 100) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1022 88),(R (R Z7711 u64 64) u128 128),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z2199,Z3641⟩,⟨⟨Z282,(R (R Z5401 u42 42) u106 106),Z282,Z282⟩,Z1307,(R u113 Z2509 113),(R (R Z4227 u42 42) u106 106)⟩,⟨⟨(R Z481 u42 42),(R (R Z5598 u96 96) u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1441,Z2780,(R (R Z4667 u42 42) u106 106)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z6841,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1820,Z3319,(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5215 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z7802 u64 64) u128 128),Z1095,Z1095⟩,Z2249,Z3823⟩,⟨⟨Z300,(R Z5449 u112 112),Z300,Z300⟩,Z1356,(R u49 Z2531 49),(R Z4332 u100 100)⟩,⟨⟨Z513,(R (R Z5653 u96 96) u100 100),Z513,Z513⟩,(R u93 Z1489 93),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7127 u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1924,Z3393,Z5061⟩⟩,⟨⟨⟨Z158,(R (R Z5258 u96 96) u100 100),Z158,Z158⟩,Z1161,(R u109 Z2318 109),Z3880⟩,⟨⟨Z340,(R Z5501 u112 112),Z340,Z340⟩,Z1390,(R u113 Z2603 113),(R (R Z4486 u42 42) u106 106)⟩,⟨⟨Z546,(R (R Z5708 u96 96) u100 100),Z546,Z546⟩,(R u93 Z1533 93),(R u63 (R u60 Z3000 60) 63),(R (R Z4869 u42 42) u106 106)⟩,⟨⟨Z931,(R (R Z7434 u16 16) u80 80),Z931,Z931⟩,Z1976,Z3465,(R Z5091 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5128 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z991,Z991⟩,Z2045,Z3589⟩,⟨⟨Z261,Z5313,Z261,Z261⟩,(R (R (R u88 Z1249 88) u96 96) u120 120),(R u63 (R u45 Z2398 45) 63),(R Z4146 u96 96)⟩,⟨⟨(R Z401 u80 80),(R Z5554 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u60 Z1422 60),(R u56 Z2736 56),(R Z4584 u100 100)⟩,⟨⟨Z611,Z5805,Z611,Z611⟩,(R Z1736 u42 42),(R (R Z3180 u61 61) u64 64),Z4952⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5160 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1034 88),(R (R Z7726 u64 64) u128 128),(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z2225,Z3679⟩,⟨⟨Z286,(R Z5420 u96 96),Z286,Z286⟩,Z1317,(R u113 Z2513 113),Z4257⟩,⟨⟨Z491,(R (R Z5603 u96 96) u112 112),Z491,Z491⟩,(R Z1460 u96 96),(R Z2784 u120 120),Z4733⟩,⟨⟨Z724,Z6850,Z724,Z724⟩,Z1826,Z3325,(R (R Z5007 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5225 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),(R (R Z7847 u64 64) u128 128),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u60 Z2261 60),Z3830⟩,⟨⟨Z317,(R (R Z5459 u96 96) u112 112),Z317,Z317⟩,Z1360,(R u113 Z2552 113),(R Z4350 u112 112)⟩,⟨⟨Z522,(R (R Z5658 u96 96) u112 112),Z522,Z522⟩,(R u29 Z1501 29),(R u113 Z2927 113),(R Z4815 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7196 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1948,Z3417,Z5067⟩⟩,⟨⟨⟨Z178,(R (R Z5263 u96 96) u112 112),Z178,Z178⟩,(R (R Z1172 u24 24) u31 31),Z2329,Z3884⟩,⟨⟨(R u103 Z344 103),Z5515,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1394,(R u113 Z2616 113),(R Z4494 u112 112)⟩,⟨⟨Z555,(R (R (R Z5718 u42 42) u96 96) u106 106),Z555,Z555⟩,(R u93 Z1590 93),Z3045,(R (R Z4887 u42 42) u106 106)⟩,⟨⟨Z936,(R (R Z7444 u16 16) u80 80),Z936,Z936⟩,(R u103 Z2011 103),Z3498,(R Z5097 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5133 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z999,Z999⟩,(R u56 Z2049 56),Z3615⟩,⟨⟨Z265,(R Z5347 u112 112),Z265,Z265⟩,Z1254,(R Z2456 u64 64),(R (R Z4163 u42 42) u106 106)⟩,⟨⟨(R u65 Z447 65),(R Z5572 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u60 Z1426 60),(R u56 Z2750 56),Z4614⟩,⟨⟨Z615,(R (R (R Z5845 u42 42) u106 106) u112 112),Z615,Z615⟩,(R Z1761 u100 100),(R (R Z3207 u125 125) u128 128),(R (R Z4972 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5176 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1050 29),Z7734,(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2237,Z3756⟩,⟨⟨Z290,Z5429,Z290,Z290⟩,Z1328,(R u113 Z2517 113),Z4278⟩,⟨⟨Z502,(R (R Z5618 u42 42) u106 106),Z502,Z502⟩,(R (R Z1465 u96 96) u124 124),(R u63 (R u56 Z2796 56) 63),Z4742⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z6873 u64 64) u128 128),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,Z1832,Z3339,Z5023⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5238,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u88 Z1124 88),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z3866⟩,⟨⟨(R Z326 u39 39),Z5475,(R Z326 u39 39),(R Z326 u39 39)⟩,Z1375,(R u113 Z2557 113),Z4386⟩,⟨⟨Z536,(R Z5675 u112 112),Z536,Z536⟩,(R u29 Z1505 29),Z2979,(R (R Z4831 u42 42) u106 106)⟩,⟨⟨Z905,(R (R Z7286 u64 64) u128 128),Z905,Z905⟩,Z1965,Z3451,Z5074⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5272 u100 100) u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u88 Z1178 88),(R u45 Z2337 45),Z4016⟩,⟨⟨Z353,(R Z5527 u112 112),Z353,Z353⟩,Z1409,(R u56 Z2647 56),(R (R Z4516 u96 96) u100 100)⟩,⟨⟨Z559,(R (R (R (R Z5733 u42 42) u96 96) u106 106) u112 112),Z559,Z559⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z3050 u124 124) u127 127),Z4915⟩,⟨⟨Z962,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z962,Z962⟩,(R u103 Z2022 103),Z3506,Z5106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5116 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z980,Z980⟩,(R u103 Z2027 103),Z3531⟩,⟨⟨(R u65 Z232 65),Z5283,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1184 88),(R u109 Z2365 109),(R (R Z4095 u42 42) u106 106)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5537 u96 96) u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1414,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z569,(R (R Z5756 u100 100) u112 112),Z569,Z569⟩,(R u49 (R u1 Z1675 1) 49),(R u60 Z3062 60),Z4928⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5143 u96 96) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),(R (R Z7587 u64 64) u128 128),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u109 Z2122 109),Z3620⟩,⟨⟨Z276,(R (R Z5377 u100 100) u112 112),Z276,Z276⟩,(R u93 Z1292 93),(R u113 Z2506 113),Z4194⟩,⟨⟨Z471,Z5589,Z471,Z471⟩,(R u60 Z1431 60),Z2777,(R (R (R Z4655 u42 42) u106 106) u112 112)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u103 Z1809 103),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4986 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5197 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z7776,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2242,Z3762⟩,⟨⟨Z295,(R Z5443 u96 96),Z295,Z295⟩,Z1353,(R u49 Z2526 49),Z4318⟩,⟨⟨(R Z510 u106 106),(R (R Z5636 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u93 Z1484 93),(R u56 Z2843 56),Z4753⟩,⟨⟨(R Z776 u77 77),(R (R Z6991 u64 64) u128 128),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u109 Z1905 109),Z3382,(R Z5042 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5247 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 Z1137 88),(R u109 Z2313 109),Z3877⟩,⟨⟨Z334,(R (R Z5492 u42 42) u106 106),Z334,Z334⟩,(R Z1383 u31 31),(R u49 Z2589 49),(R (R Z4444 u42 42) u106 106)⟩,⟨⟨Z543,(R Z5693 u112 112),Z543,Z543⟩,(R u29 Z1510 29),(R (R Z2996 u106 106) u124 124),(R (R (R Z4852 u42 42) u96 96) u106 106)⟩,⟨⟨Z923,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z923,Z923⟩,Z1973,Z3460,Z5088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5122 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R (R Z7468 u16 16) u80 80),Z986,Z986⟩,Z2041,Z3564⟩,⟨⟨Z255,(R Z5298 u112 112),Z255,Z255⟩,(R u88 Z1233 88),(R u45 Z2386 45),Z4126⟩,⟨⟨Z392,(R Z5549 u100 100),Z392,Z392⟩,Z1418,(R u113 Z2714 113),(R (R (R Z4563 u42 42) u100 100) u106 106)⟩,⟨⟨Z599,(R (R (R Z5797 u42 42) u106 106) u112 112),Z599,Z599⟩,(R u113 (R u65 Z1701 65) 113),(R (R u60 Z3074 60) u64 64),Z4939⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5155 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1026 88),Z7716,(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2214,Z3645⟩,⟨⟨Z283,(R Z5403 u112 112),Z283,Z283⟩,Z1309,(R u113 Z2510 113),(R (R Z4228 u42 42) u106 106)⟩,⟨⟨(R Z483 u42 42),(R Z5599 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1442,(R Z2781 u120 120),(R (R Z4668 u42 42) u106 106)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z6842,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1821,Z3320,Z5000⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5216,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R (R Z7822 u64 64) u128 128),Z1101,Z1101⟩,(R u60 Z2252 60),Z3826⟩,⟨⟨Z305,Z5452,Z305,Z305⟩,Z1357,(R u49 Z2532 49),Z4334⟩,⟨⟨Z517,(R Z5654 u96 96),Z517,Z517⟩,(R u93 Z1490 93),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4777 u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7191 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1940,Z3395,(R Z5062 u96 96)⟩⟩,⟨⟨⟨Z165,(R Z5259 u96 96),Z165,Z165⟩,Z1167,(R u109 Z2319 109),Z3881⟩,⟨⟨(R u103 Z341 103),Z5509,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1391,(R u113 Z2612 113),(R (R Z4488 u42 42) u106 106)⟩,⟨⟨Z547,(R (R (R (R Z5710 u42 42) u96 96) u100 100) u106 106),Z547,Z547⟩,(R u93 Z1534 93),(R u63 (R u60 Z3005 60) 63),Z4874⟩,⟨⟨Z932,(R (R Z7435 u16 16) u80 80),Z932,Z932⟩,(R u103 Z2004 103),Z3467,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5129,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z992,Z992⟩,(R u56 Z2046 56),Z3591⟩,⟨⟨Z262,(R Z5322 u112 112),Z262,Z262⟩,(R (R (R u88 Z1251 88) u96 96) u120 120),(R u109 (R u103 Z2419 103) 109),(R Z4152 u100 100)⟩,⟨⟨(R u1 Z408 1),(R (R Z5566 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u60 Z1423 60),(R u56 Z2745 56),(R (R Z4595 u42 42) u106 106)⟩,⟨⟨(R Z612 u80 80),(R Z5809 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1737 u42 42),(R (R Z3181 u61 61) u64 64),(R (R Z4959 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5163,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,(R (R Z7729 u64 64) u128 128),Z1039,Z1039⟩,Z2229,Z3719⟩,⟨⟨Z287,(R (R Z5424 u42 42) u106 106),Z287,Z287⟩,Z1321,(R u113 Z2514 113),Z4258⟩,⟨⟨Z496,(R Z5606 u96 96),Z496,Z496⟩,(R (R Z1461 u96 96) u124 124),(R Z2786 u120 120),Z4737⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z6855 u64 64) u128 128),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,Z1827,Z3333,(R Z5010 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5228 u42 42) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1118 u24 24),(R u60 Z2262 60),Z3854⟩,⟨⟨(R Z323 u39 39),(R (R (R Z5466 u42 42) u100 100) u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1363,(R u113 Z2553 113),(R Z4352 u112 112)⟩,⟨⟨Z531,(R Z5661 u96 96),Z531,Z531⟩,(R u29 Z1502 29),(R u113 Z2928 113),Z4817⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1950,Z3424,(R Z5068 u112 112)⟩⟩,⟨⟨⟨Z181,(R Z5266 u96 96),Z181,Z181⟩,(R (R Z1173 u24 24) u31 31),(R u45 Z2331 45),Z3885⟩,⟨⟨(R u103 Z345 103),(R Z5516 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1400,(R u113 Z2617 113),(R Z4495 u112 112)⟩,⟨⟨Z556,(R Z5719 u96 96),Z556,Z556⟩,(R u93 Z1591 93),(R (R Z3046 u124 124) u127 127),Z4909⟩,⟨⟨Z941,(R (R Z7445 u16 16) u80 80),Z941,Z941⟩,(R u103 Z2013 103),Z3500,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5136,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R (R Z7500 u64 64) u128 128),Z1003,Z1003⟩,(R u56 Z2050 56),Z3616⟩,⟨⟨Z267,(R Z5358 u112 112),Z267,Z267⟩,(R u29 Z1255 29),(R (R Z2458 u16 16) u64 64),(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R Z455 u77 77),Z5575,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1427,Z2754,Z4616⟩,⟨⟨(R Z616 u80 80),(R Z5855 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1762 u100 100) u106 106),(R (R Z3208 u125 125) u128 128),(R Z4974 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5178 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,Z7735,Z1065,Z1065⟩,Z2238,Z3758⟩,⟨⟨Z291,(R Z5432 u96 96),Z291,Z291⟩,Z1330,(R u113 Z2518 113),(R Z4294 u112 112)⟩,⟨⟨Z506,(R Z5620 u112 112),Z506,Z506⟩,(R u29 Z1469 29),(R u103 Z2829 103),(R (R Z4744 u42 42) u106 106)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z6877 u64 64) u128 128),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1833,Z3352,(R Z5024 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5240 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u88 Z1125 88),(R u45 Z2297 45),Z3868⟩,⟨⟨Z328,(R Z5476 u112 112),Z328,Z328⟩,Z1376,(R u113 Z2558 113),(R (R Z4394 u42 42) u106 106)⟩,⟨⟨Z537,Z5678,Z537,Z537⟩,(R u29 Z1506 29),Z2990,Z4836⟩,⟨⟨Z907,(R (R Z7301 u16 16) u80 80),Z907,Z907⟩,Z1966,Z3452,(R Z5077 u96 96)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z5275 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u88 Z1179 88),(R u45 Z2338 45),(R (R Z4022 u42 42) u106 106)⟩,⟨⟨Z354,(R (R Z5532 u96 96) u100 100),Z354,Z354⟩,Z1410,(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4518 u96 96)⟩,⟨⟨Z562,(R (R (R Z5736 u42 42) u96 96) u106 106),Z562,Z562⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u60 Z3054 60),(R Z4916 u112 112)⟩,⟨⟨Z967,(R (R Z7453 u16 16) u80 80),Z967,Z967⟩,(R u103 Z2023 103),Z3512,(R (R Z5108 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5118,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R (R Z7461 u16 16) u80 80),Z983,Z983⟩,(R u103 Z2028 103),Z3536⟩,⟨⟨(R Z244 u77 77),(R (R Z5292 u42 42) u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1200,Z2382,(R Z4104 u112 112)⟩,⟨⟨(R u88 Z382 88),(R Z5540 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1415,(R u49 Z2688 49),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z575,(R (R (R (R Z5769 u42 42) u100 100) u106 106) u112 112),Z575,Z575⟩,(R u49 (R u1 Z1678 1) 49),(R u60 Z3066 60),(R (R Z4930 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5146 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1020 88),(R (R Z7622 u64 64) u128 128),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R Z2133 u106 106),Z3633⟩,⟨⟨Z277,(R Z5385 u112 112),Z277,Z277⟩,(R u93 Z1293 93),(R u113 Z2507 113),(R Z4216 u100 100)⟩,⟨⟨Z476,Z5592,Z476,Z476⟩,(R u60 Z1432 60),Z2778,(R (R (R Z4656 u42 42) u106 106) u112 112)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z6838 u64 64) u128 128),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R Z1815 u100 100),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4989⟩⟩,⟨⟨⟨Z87,(R Z5203 u112 112),Z87,Z87⟩,⟨(R u93 Z1083 93),(R (R Z7781 u64 64) u128 128),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2247,Z3763⟩,⟨⟨Z296,(R (R Z5447 u42 42) u106 106),Z296,Z296⟩,Z1354,(R u49 Z2528 49),Z4321⟩,⟨⟨(R Z511 u106 106),(R Z5638 u112 112),(R Z511 u106 106),(R Z511 u106 106)⟩,(R u93 Z1485 93),(R u56 Z2846 56),(R Z4757 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7030 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z1906 109),Z3385,(R Z5049 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5251 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1146,(R u109 Z2314 109),Z3878⟩,⟨⟨(R u103 Z335 103),(R Z5494 u112 112),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1388,(R u49 Z2590 49),(R Z4452 u112 112)⟩,⟨⟨Z544,Z5696,Z544,Z544⟩,(R u93 Z1531 93),(R (R Z2998 u106 106) u124 124),(R Z4859 u100 100)⟩,⟨⟨Z926,(R (R Z7412 u16 16) u80 80),Z926,Z926⟩,Z1974,Z3462,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5125,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z988,Z988⟩,(R u56 Z2042 56),Z3572⟩,⟨⟨Z256,Z5301,Z256,Z256⟩,(R u88 Z1239 88),(R u63 (R u45 Z2394 45) 63),Z4130⟩,⟨⟨(R u88 Z395 88),(R (R Z5552 u42 42) u106 106),(R u88 Z395 88),(R u88 Z395 88)⟩,Z1419,(R Z2731 u125 125),(R (R (R Z4564 u42 42) u100 100) u106 106)⟩,⟨⟨Z600,(R (R Z5800 u42 42) u106 106),Z600,Z600⟩,(R u113 (R u65 Z1704 65) 113),(R (R u60 Z3075 60) u64 64),(R Z4941 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5158 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1032 88),(R (R Z7717 u64 64) u128 128),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z2217,Z3651⟩,⟨⟨Z284,(R Z5410 u112 112),Z284,Z284⟩,Z1315,(R u113 Z2511 113),Z4248⟩,⟨⟨Z486,(R (R (R Z5601 u42 42) u96 96) u106 106),Z486,Z486⟩,Z1447,(R Z2782 u120 120),(R Z4702 u112 112)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z6847 u64 64) u128 128),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1822,Z3321,(R (R (R Z5005 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5217 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R (R Z7832 u64 64) u128 128),Z1114,Z1114⟩,(R u60 Z2259 60),Z3827⟩,⟨⟨Z308,(R (R (R Z5457 u42 42) u96 96) u106 106),Z308,Z308⟩,Z1358,(R u113 Z2549 113),(R (R Z4343 u42 42) u106 106)⟩,⟨⟨Z518,(R (R (R Z5656 u42 42) u96 96) u106 106),Z518,Z518⟩,(R u93 Z1493 93),(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4800⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7194 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1943,Z3412,Z5064⟩⟩,⟨⟨⟨Z172,(R (R (R Z5261 u42 42) u96 96) u106 106),Z172,Z172⟩,(R (R Z1169 u24 24) u31 31),(R u109 Z2322 109),Z3882⟩,⟨⟨(R u103 Z342 103),Z5512,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1392,(R u113 Z2613 113),Z4492⟩,⟨⟨Z548,(R (R (R Z5712 u96 96) u100 100) u112 112),Z548,Z548⟩,(R u93 Z1535 93),(R u63 (R u60 Z3006 60) 63),(R (R Z4883 u42 42) u106 106)⟩,⟨⟨Z933,(R (R Z7438 u16 16) u80 80),Z933,Z933⟩,(R u103 Z2009 103),Z3488,(R (R Z5095 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5131 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z993,Z993⟩,(R u56 Z2047 56),Z3613⟩,⟨⟨Z263,(R Z5335 u112 112),Z263,Z263⟩,(R (R (R u88 Z1252 88) u96 96) u120 120),(R u109 Z2421 109),Z4156⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5567 u42 42) u106 106) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1424,(R u56 Z2748 56),(R Z4602 u112 112)⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5838 u42 42) u106 106) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1757,(R (R Z3182 u61 61) u64 64),Z4960⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5172 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z7731 u64 64) u128 128),Z1042,Z1042⟩,Z2230,Z3735⟩,⟨⟨Z288,Z5425,Z288,Z288⟩,Z1323,(R u113 Z2515 113),Z4266⟩,⟨⟨Z497,(R Z5608 u100 100),Z497,Z497⟩,(R (R Z1462 u96 96) u124 124),Z2787,Z4739⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z6863,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1828,Z3335,(R (R (R Z5014 u42 42) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5229,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1119 u24 24),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3860⟩,⟨⟨(R Z324 u39 39),(R Z5471 u100 100),(R Z324 u39 39),(R Z324 u39 39)⟩,Z1369,(R u113 Z2554 113),Z4362⟩,⟨⟨Z534,(R (R (R Z5665 u42 42) u100 100) u106 106),Z534,Z534⟩,(R u29 Z1503 29),Z2946,(R (R Z4819 u42 42) u106 106)⟩,⟨⟨Z883,Z7241,Z883,Z883⟩,Z1962,Z3427,Z5071⟩⟩,⟨⟨⟨Z184,(R Z5268 u100 100),Z184,Z184⟩,(R u88 Z1175 88),(R u45 Z2332 45),Z3886⟩,⟨⟨(R u103 Z346 103),(R Z5521 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1407,(R u60 (R u56 Z2645 56) 60),(R Z4496 u112 112)⟩,⟨⟨Z557,(R (R Z5720 u96 96) u112 112),Z557,Z557⟩,(R u93 Z1593 93),(R (R Z3047 u124 124) u127 127),(R Z4910 u96 96)⟩,⟨⟨Z959,(R (R Z7446 u16 16) u80 80),Z959,Z959⟩,(R u103 Z2016 103),Z3503,Z5102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5139 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R (R Z7521 u64 64) u128 128),Z1004,Z1004⟩,(R u103 Z2060 103),Z3617⟩,⟨⟨Z269,(R Z5364 u96 96),Z269,Z269⟩,Z1278,(R (R Z2459 u16 16) u64 64),(R Z4170 u112 112)⟩,⟨⟨Z459,(R Z5579 u112 112),Z459,Z459⟩,(R u60 Z1428 60),Z2768,(R (R Z4649 u42 42) u106 106)⟩,⟨⟨(R Z617 u80 80),(R (R Z6783 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1765,(R Z3209 u125 125),Z4979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5181,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z7740 u64 64) u128 128),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2239,Z3759⟩,⟨⟨Z292,(R (R Z5436 u42 42) u106 106),Z292,Z292⟩,Z1337,(R u113 Z2519 113),(R Z4296 u112 112)⟩,⟨⟨(R Z507 u106 106),Z5623,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u29 Z1470 29),(R u103 Z2832 103),(R Z4746 u112 112)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z6938 u16 16) u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1834,Z3357,(R (R Z5036 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5241,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1133 88),(R u45 Z2299 45),Z3873⟩,⟨⟨(R u103 Z330 103),Z5479,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1380,Z2574,(R Z4401 u112 112)⟩,⟨⟨Z539,(R (R Z5687 u42 42) u106 106),Z539,Z539⟩,(R u29 Z1507 29),(R (R Z2993 u106 106) u124 124),(R Z4838 u96 96)⟩,⟨⟨Z908,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z908,Z908⟩,Z1969,Z3455,(R (R Z5081 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z5278 u42 42) u106 106),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u88 Z1180 88),(R u45 Z2339 45),(R (R Z4023 u42 42) u106 106)⟩,⟨⟨Z357,(R Z5533 u96 96),Z357,Z357⟩,Z1411,(R (R Z2677 u100 100) u120 120),(R (R (R Z4525 u42 42) u96 96) u106 106)⟩,⟨⟨Z565,(R (R Z5738 u96 96) u112 112),Z565,Z565⟩,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u60 Z3055 60),Z4923⟩,⟨⟨Z970,(R (R Z7454 u16 16) u80 80),Z970,Z970⟩,(R u103 Z2024 103),Z3524,Z5109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5120 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,(R (R Z7462 u16 16) u80 80),Z984,Z984⟩,(R u103 Z2029 103),Z3540⟩,⟨⟨Z247,(R (R (R Z5293 u42 42) u106 106) u112 112),Z247,Z247⟩,(R u88 Z1228 88),(R u45 Z2383 45),Z4122⟩,⟨⟨(R u88 Z385 88),(R Z5542 u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1416,(R u113 Z2708 113),(R Z4556 u100 100)⟩,⟨⟨Z581,(R (R (R Z5772 u42 42) u100 100) u106 106),Z581,Z581⟩,(R u49 (R u1 Z1679 1) 49),(R u60 Z3067 60),Z4931⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5150 u42 42) u100 100) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1021 88),(R (R Z7626 u64 64) u128 128),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z2189,Z3637⟩,⟨⟨Z281,(R (R (R Z5398 u42 42) u106 106) u112 112),Z281,Z281⟩,Z1304,(R u113 Z2508 113),Z4218⟩,⟨⟨Z480,(R Z5593 u112 112),Z480,Z480⟩,(R u60 Z1433 60),Z2779,(R (R Z4666 u42 42) u106 106)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z6839,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1819,Z3317,(R Z4991 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5211 u96 96),Z88,Z88⟩,⟨Z1091,(R (R Z7786 u64 64) u128 128),Z1091,Z1091⟩,(R u60 Z2248 60),Z3764⟩,⟨⟨Z298,Z5448,Z298,Z298⟩,Z1355,(R u49 Z2530 49),(R Z4326 u96 96)⟩,⟨⟨Z512,(R Z5645 u112 112),Z512,Z512⟩,(R u93 Z1486 93),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4758 u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u103 Z1912 103) 109),Z3388,Z5058⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5253 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1148,(R u109 Z2315 109),Z3879⟩,⟨⟨(R u103 Z336 103),Z5497,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1389,(R u49 Z2591 49),(R Z4470 u96 96)⟩,⟨⟨Z545,(R Z5700 u112 112),Z545,Z545⟩,(R u93 Z1532 93),Z2999,(R (R (R Z4861 u42 42) u100 100) u106 106)⟩,⟨⟨Z930,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z930,Z930⟩,Z1975,Z3464,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5127 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z7474 u16 16) u80 80),Z989,Z989⟩,(R u56 Z2044 56),Z3575⟩,⟨⟨Z258,(R Z5305 u112 112),Z258,Z258⟩,(R (R u88 Z1248 88) u96 96),(R u45 Z2395 45),Z4134⟩,⟨⟨(R u88 Z398 88),Z5553,(R u88 Z398 88),(R u88 Z398 88)⟩,(R u60 Z1420 60),Z2734,(R Z4568 u100 100)⟩,⟨⟨Z606,(R Z5802 u112 112),Z606,Z606⟩,(R u113 (R u65 Z1705 65) 113),Z3158,(R Z4947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5159,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1033 88),(R (R Z7722 u64 64) u128 128),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z2220,Z3672⟩,⟨⟨Z285,Z5419,Z285,Z285⟩,Z1316,(R u113 Z2512 113),Z4254⟩,⟨⟨Z488,(R Z5602 u96 96),Z488,Z488⟩,Z1453,(R Z2783 u120 120),(R Z4704 u112 112)⟩,⟨⟨(R Z722 u77 77),Z6849,(R Z722 u77 77),(R Z722 u77 77)⟩,Z1824,Z3323,(R Z5006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5224 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),(R (R Z7836 u64 64) u128 128),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2260,Z3829⟩,⟨⟨Z314,(R Z5458 u96 96),Z314,Z314⟩,Z1359,(R u113 Z2551 113),(R Z4349 u112 112)⟩,⟨⟨Z519,(R Z5657 u96 96),Z519,Z519⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2921 113),(R (R Z4806 u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7195 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1947,Z3413,(R (R Z5066 u42 42) u106 106)⟩⟩,⟨⟨⟨Z175,(R Z5262 u96 96),Z175,Z175⟩,(R (R Z1170 u24 24) u31 31),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3883⟩,⟨⟨Z343,(R (R Z5514 u42 42) u106 106),Z343,Z343⟩,Z1393,(R u113 Z2614 113),(R Z4493 u112 112)⟩,⟨⟨Z551,(R (R Z5715 u96 96) u100 100),Z551,Z551⟩,(R u93 Z1536 93),(R u63 Z3018 63),(R (R (R Z4884 u42 42) u106 106) u112 112)⟩,⟨⟨Z934,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z934,Z934⟩,(R u103 Z2010 103),Z3495,Z5096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5132,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z998,Z998⟩,Z2048,Z3614⟩,⟨⟨Z264,(R Z5341 u96 96),Z264,Z264⟩,(R (R (R u88 Z1253 88) u96 96) u120 120),(R u109 (R u103 Z2423 103) 109),(R (R Z4162 u42 42) u106 106)⟩,⟨⟨(R u65 Z441 65),(R (R Z5570 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1425,(R u56 Z2749 56),(R Z4604 u112 112)⟩,⟨⟨(R Z614 u80 80),(R (R Z5841 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R Z1759 u100 100) u106 106),(R (R Z3206 u125 125) u128 128),(R Z4961 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5173 u42 42) u106 106) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R (R Z7732 u64 64) u128 128),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2232,Z3741⟩,⟨⟨Z289,(R Z5426 u112 112),Z289,Z289⟩,Z1327,(R u113 Z2516 113),(R Z4270 u96 96)⟩,⟨⟨Z499,(R (R (R Z5610 u42 42) u100 100) u106 106),Z499,Z499⟩,(R (R Z1464 u96 96) u124 124),(R u63 (R u56 Z2789 56) 63),(R Z4740 u96 96)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z6868 u64 64) u128 128),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,Z1830,Z3337,(R (R Z5022 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5230 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1121 u24 24),(R (R (R Z2291 u106 106) u112 112) u124 124),Z3861⟩,⟨⟨(R Z325 u39 39),(R (R Z5474 u42 42) u106 106),(R Z325 u39 39),(R Z325 u39 39)⟩,Z1370,(R u113 Z2556 113),(R Z4378 u96 96)⟩,⟨⟨Z535,(R (R Z5673 u42 42) u106 106),Z535,Z535⟩,(R u29 Z1504 29),(R u60 Z2959 60),Z4824⟩,⟨⟨Z894,(R (R Z7247 u64 64) u128 128),Z894,Z894⟩,Z1964,Z3434,Z5073⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z5270 u42 42) u100 100) u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u88 Z1177 88),(R u45 Z2333 45),(R Z4012 u100 100)⟩,⟨⟨Z347,Z5526,Z347,Z347⟩,Z1408,(R u60 (R u56 Z2646 56) 60),(R (R Z4513 u96 96) u100 100)⟩,⟨⟨Z558,(R (R (R Z5732 u42 42) u96 96) u106 106),Z558,Z558⟩,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z3048 u124 124) u127 127),(R (R Z4914 u42 42) u106 106)⟩,⟨⟨Z960,(R (R Z7447 u16 16) u80 80),Z960,Z960⟩,(R u103 Z2021 103),Z3505,(R Z5104 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R (R Z7556 u64 64) u128 128),Z1005,Z1005⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3618⟩,⟨⟨Z270,(R Z5367 u96 96),Z270,Z270⟩,(R u93 Z1281 93),(R (R Z2460 u16 16) u64 64),(R Z4172 u112 112)⟩,⟨⟨Z460,(R Z5587 u96 96),Z460,Z460⟩,(R u60 Z1429 60),Z2769,(R (R Z4651 u42 42) u106 106)⟩,⟨⟨Z671,(R (R Z6784 u16 16) u80 80),Z671,Z671⟩,(R Z1788 u39 39),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5185 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z7748,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2240,Z3760⟩,⟨⟨Z293,(R Z5438 u112 112),Z293,Z293⟩,Z1348,(R u113 Z2521 113),Z4306⟩,⟨⟨(R Z508 u106 106),(R (R Z5632 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,(R u29 Z1477 29),(R (R Z2835 u120 120) u127 127),Z4749⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z6940 u16 16) u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1838,Z3372,(R (R (R Z5037 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5242 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 Z1134 88),(R u45 Z2303 45),Z3874⟩,⟨⟨Z331,(R (R Z5488 u42 42) u106 106),Z331,Z331⟩,(R Z1381 u31 31),Z2575,(R Z4426 u96 96)⟩,⟨⟨Z541,(R (R (R Z5688 u42 42) u106 106) u112 112),Z541,Z541⟩,(R u29 Z1508 29),(R Z2994 u124 124),(R (R Z4842 u42 42) u106 106)⟩,⟨⟨Z920,(R (R Z7352 u64 64) u128 128),Z920,Z920⟩,Z1971,Z3456,Z5082⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5279,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u88 Z1181 88),(R u109 Z2363 109),(R (R Z4024 u42 42) u106 106)⟩,⟨⟨Z366,(R (R (R Z5535 u42 42) u96 96) u106 106),Z366,Z366⟩,Z1412,(R (R Z2678 u100 100) u124 124),(R (R (R Z4526 u42 42) u96 96) u106 106)⟩,⟨⟨Z567,(R (R Z5745 u96 96) u112 112),Z567,Z567⟩,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u60 Z3056 60),Z4924⟩,⟨⟨Z971,(R (R Z7455 u16 16) u80 80),Z971,Z971⟩,(R u103 Z2025 103),Z3525,(R Z5110 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18164 ok18164)
