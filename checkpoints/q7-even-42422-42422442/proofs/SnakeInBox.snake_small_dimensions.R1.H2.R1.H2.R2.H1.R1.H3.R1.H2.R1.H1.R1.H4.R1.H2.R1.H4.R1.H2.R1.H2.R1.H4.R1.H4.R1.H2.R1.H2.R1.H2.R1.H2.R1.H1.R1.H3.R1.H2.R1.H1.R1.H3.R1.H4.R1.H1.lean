import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s32514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 882806687403638840) (lf 57349)) (node (lf 11611234443) (lf 1008885489690476560) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 1130522263255973902) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1062927584633159694) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899151881) (lf 3473791) (lf 140751984590928) (lf 4899151881)) (node (lf 7583834161) (lf 1144031961552699416) (lf 7583834161) (lf 7583834161)) (node (lf 1062962225558880396) (lf 1130512371275055172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 8707601875600417259542) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 1080958476085649452) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322663) (lf 8265060175009817395246) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 675614716265152520) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050110474928310) (lf 1153012775078117412) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 120958896734348) (lf 1144037459110920259) (lf 120958896734348) (lf 120958896734348)) (node (lf 8523358271) (lf 8855401031261475225664) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 140746615816200) (lf 778327) (lf 778327)) (node (lf 3211535) (lf 8707691956389057855526) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3359067) (lf 8707836081472738623544) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 810743593928343576) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99135164195684672269221896) (lf 1062931983686795286) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461640) (lf 9076861011850404134926) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 909820592747806859) (lf 1008885487810928656) (lf 8781713156148537688168) (lf 909820592747806859)) (node (lf 31339638579237) (lf 8855247897879028072492) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 140754334302278) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 1098960780235505686) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161191059) (lf 1008906383028650038) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 8265042163909842763828) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 9076536749378697986056) (lf 6510288969) (lf 6510288969)) (node (lf 1024123) (lf 8560118002699601379364) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 1143993478645219344) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 9372026963314640552008) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668572) (lf 738667307924226060) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 9003056034351061729318) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 61026184060943) (lf 1080962874132037656) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 1130538757407031332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478765) (lf 7231952420594004721684) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552868493) (lf 107214597963800) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573461) (lf 8265042159511796252716) (lf 134702322573461) (lf 134702322573461)) (node (lf 712787) (lf 1130534363923857512) (lf 712787) (lf 712787)) (node (lf 16309182643) (lf 9002893895968383074326) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 1080969471201927232) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 9372026952319524274228) (lf 499755) (lf 499755)) (node (lf 761939) (lf 1062924286098276360) (lf 761939) (lf 761939)) (node (lf 141304358953199) (lf 972867685371740196) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059360903) (lf 7896017190651223769104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 9372026976508780085344) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1153030365653811212) (lf 1925315) (lf 1925315)) (node (lf 3522869) (lf 972885277557686320) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 1153051260133146692) (lf 4765048839)) (node (lf 1071961176664227982) (lf 105561438289944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162573) (lf 138001997414448) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 1098959680724140052) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1187857) (lf 8321785880) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 9372026947921477763116) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 639585919246123016) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 9003074039953478221846) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 963882476215304259) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 1008906380411404342) (lf 1548349) (lf 1548349)) (node (lf 1126021967398977738) (lf 8560172030501967134728) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141303352131776) (lf 1153049058962374692) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 7046750217) (lf 7527172381168909221904) (lf 7046750217) (lf 7046750217)) (node (lf 98531217821732469624815622) (lf 140754333794312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 738668407435853838) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 1062968266563715120) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 1153029269094957112) (lf 286739)) (node (lf 15771984011) (lf 1143993478646038544) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 140754333843470) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 8560117990604973473806) (lf 16577847527) (lf 16577847527))) (node (node (lf 79174032212100) (lf 89619861536784) (lf 140753058463824) (lf 79174032212100)) (node (lf 1466419) (lf 131949717749784) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 1130533261996294212) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 1153011674626949142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 810743601377476654) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 9371909855430677545006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 8781325793804024987656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 90165322580004) (lf 7986815065) (lf 7986815065))) (node (node (lf 204817) (lf 139646433460291) (lf 204817) (lf 204817)) (node (lf 516143) (lf 1008911877969543232) (lf 516143) (lf 516143)) (node (lf 17114603743) (lf 8707908112678497615880) (lf 17114603743) (lf 17114603743)) (node (lf 3227927) (lf 1153030367398641702) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 1153040264211398712) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 918829986595848216) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 140754333909014) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033582792) (lf 9002686729286012026900) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9887797121270329483274) (lf 1080943082922860560) (lf 1153052362060709992) (lf 9887797121270329483274)) (node (lf 64325255864357) (lf 7527091331768779194412) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 138004682096720) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363561) (lf 7305739397988488773654) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 945853788350218387) (lf 900825489529700416) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543129) (lf 8265060178308352278580) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 7305658325498614562824) (lf 5973286937) (lf 5973286937)) (node (lf 2056427) (lf 1153022670682914852) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 7527046280379342618640) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 1008918475039309900) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 828739301008605196) (lf 876647) (lf 876647)) (node (lf 3375405) (lf 1153052357631524902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3211631) (lf 1062957271447371844) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 900819985864507416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679563) (lf 1130511269750145062) (lf 1679563) (lf 1679563)) (node (lf 68726792429613) (lf 9002839851673342902292) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7527046280383705464964) (lf 109962102112280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 7896125292435443646508) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1130537662727225452) (lf 16309182611) (lf 16309182611)) (node (lf 8389566517) (lf 1153030366324899862) (lf 8389566517) (lf 8389566517))) (node (node (lf 117659959222418) (lf 1144019869408149568) (lf 117659959222418) (lf 117659959222418)) (node (lf 11585104751533025017898) (lf 8855301946572114755638) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 680011) (lf 7231952413996934955016) (lf 680011) (lf 680011)) (node (lf 9445881521099734106302) (lf 1098968476817162276) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1035923583015338118) (lf 9371756716550672252944) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 1130494775062216712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 8707836057283482812428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 140750642249776) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 1098987168514834502) (lf 13355786375)) (node (lf 62125695688749) (lf 1008916274136809496) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827885064449117683724) (lf 138004547862576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324271) (lf 8707908119275567382548) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140973577) (lf 139646432993304) (lf 1140973577) (lf 1140973577)) (node (lf 93696104703966975552176150) (lf 7896026214343152943150) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 666607514862911496) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 9076897045045469675542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48932092846101) (lf 1080976068271767619) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 1144014369366966326) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 891787498379329544) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 9076897052742051069988) (lf 3449251) (lf 3449251))) (node (node (lf 3825508361) (lf 900799098633388048) (lf 3825508361) (lf 3825508361)) (node (lf 13490512007) (lf 1130494775330652172) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 7969732108252646506510) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 1071984262045827120) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 9002902921859335503928) (lf 1204357)) (node (lf 26941055082509) (lf 864785690750451736) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 1130504671472320532) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1153030365788028942) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960827576454) (lf 864780748316999696) (lf 140753326932048) (lf 109960827576454)) (node (lf 12282405043) (lf 7379481350381815316524) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 140754334285892) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913457) (lf 8707610882799672016918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731948680) (lf 1144009973803499566) (lf 9731948680) (lf 9731948680)) (node (lf 31339772813337) (lf 7084369478396991160372) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 738665108900970504) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 1071946878650023972) (lf 7852597305) (lf 7852597305))) (node (node (lf 794641) (lf 819734300642705424) (lf 794641) (lf 794641)) (node (lf 12953575599) (lf 8265060189303468556360) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 8781713103371979554824) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 1071947978161913894) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 9076861034940148318264) (lf 4630585349)) (node (lf 846771849111306380) (lf 95665833492504) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 1130511269615927332) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 7231871355800711905300) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 1143993478645571600) (lf 1153056760375722092) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 7379562415175108132908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192721) (lf 1130531064315183192) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541484) (lf 8781478923887937257494) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12147925125) (lf 918839882200670272) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 8265105214304626065460) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288921) (lf 8707610875103090622472) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050138345532) (lf 8560172045895129923620) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1026919682631049378) (lf 774698309066784784) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441906360) (lf 1144026463994871884) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990885) (lf 140746883989516) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 972878680487821360) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3342703) (lf 8707836088069808390212) (lf 1543577607)) (node (lf 131403384971431) (lf 1080963973643681816) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 1130531060959739942) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 8560172037099036901396) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96216999387275) (lf 117658683621400) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 8265105209906579554348) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852466197) (lf 140754334679156) (lf 7852466197) (lf 7852466197)) (node (lf 16443654372) (lf 140747555340310) (lf 16443654372) (lf 16443654372))) (node (node (lf 48929945346069) (lf 963880282359513160) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 8855337975369133785142) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635)) (node (lf 141304358904033) (lf 8707836070477622345764) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3825524773) (lf 8855256889685120040976) (lf 3825524773) (lf 3825524773)) (node (lf 918844288368394372) (lf 1130512367248523272) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 9076861010750892507148) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 140750776483888) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 9003056051943247773766) (lf 11208417415)) (node (lf 62126769446959) (lf 963882476215304216) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713566560397) (lf 17181925424) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 9076861015148939018260) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 819749701120606252) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669491) (lf 7896071250339426730030) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 8707529810309797806088) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310323415) (lf 7305658340891777351716) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48932092846089) (lf 117658683932758) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559213) (lf 8855337980866691924032) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 9002902895471056437256) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 972868784883105830) (lf 3178761) (lf 3178761))) (node (node (lf 7046897713) (lf 8855355968876922372112) (lf 7046897713) (lf 7046897713)) (node (lf 14430036103) (lf 1130522263121756172) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 9002749776382260445198) (lf 7986815079) (lf 7986815079)) (node (lf 3293511) (lf 1099008059235991600) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1062950674377605176) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 1008900880973791256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852041) (lf 1130537656821645332) (lf 48933703852041) (lf 48933703852041)) (node (lf 925801) (lf 9002983963562884136974) (lf 925801) (lf 925801))) (node (node (lf 11476770955) (lf 900799095143686160) (lf 9003074076237361938520) (lf 11476770955)) (node (lf 16308953267) (lf 7379508371979579588652) (lf 16308953267) (lf 16308953267)) (node (lf 130855441318030) (lf 1130533262130511942) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722499121) (lf 82468741185558) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422740499) (lf 98966986260532) (lf 3422740499) (lf 3422740499)) (node (lf 3825655833) (lf 7896071253637961613364) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 7969732104954111623176) (lf 5973401625) (lf 5973401625)) (node (lf 1693418338862825528) (lf 7231952429390097743908) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 417827) (lf 963849490866044944) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 8855446071655795523656) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490649) (lf 639588116121894924) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 9002983976757023670310) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 891820483728162884) (lf 9463472261)) (node (lf 1062952877763625100) (lf 900818886352863256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 1130531060825522212) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 81369229557780) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 107214061027352) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 8855301941074556616748) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716473473078755344) (lf 1130538760896692312) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577896691) (lf 7305793441184017317910) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838675991) (lf 1008911880586788928) (lf 5838675991) (lf 5838675991)) (node (lf 12886417590) (lf 8855446060660679245876) (lf 12886417590) (lf 12886417590)) (node (lf 14564376776) (lf 882780298319101960) (lf 14564376776) (lf 14564376776)) (node (lf 14093884496544902529086) (lf 8560181053094384680996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368103) (lf 7895990169053459496976) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 1080981566635507798) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 9002839847275296391180) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 1098979471933243440) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 9003056050843736145988) (lf 2617368583)) (node (lf 855780147877691534) (lf 918839882200645656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388921869) (lf 1130538757541249062) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994218402152652) (lf 8560181044298291658772) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745239183) (lf 123151745310744) (lf 11745239183) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 8855446056262632734764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262711205908) (lf 6789032397843495747592) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16443539636) (lf 1153040261929697302) (lf 16443539636) (lf 16443539636))) (node (node (lf 31337759301641) (lf 1080973869248479299) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 918834387863830582) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1153022668803866632) (lf 2056415) (lf 2056415)) (node (lf 141304291786976) (lf 8707908128071660404772) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 3288653833) (lf 8265006115321614434320) (lf 3288653833) (lf 3288653833)) (node (lf 1630279) (lf 1130533257969762312) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 6051198666989325418510) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 130849266335792) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1153056757825585222) (lf 1122313)) (node (lf 7583703085) (lf 1144026463994478616) (lf 7583703085) (lf 7583703085)) (node (lf 130305886822541) (lf 1130522266074546232) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 7305649325995941199894) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 900814488306475052) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 7527172397661583638574) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 675614714117668872) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280365782) (lf 8707610890496253411364) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12617678988) (lf 1080987063388209219) (lf 12617678988) (lf 12617678988)) (node (lf 1548461) (lf 8265060184905422045248) (lf 1548461) (lf 1548461)) (node (lf 6510338135) (lf 1062924286098538504) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 1107976775717486630) (lf 3178765) (lf 3178765))) (node (node (lf 10920940896786177097736) (lf 8855401004873196158992) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933166964805) (lf 1130538755796418572) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 8560036925811680657422) (lf 7449927719) (lf 7449927719)) (node (lf 3457353) (lf 140753461166128) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 8560172056890246201400) (lf 90117)) (node (lf 15772000427) (lf 9371954874934276915216) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 1130531059349127182) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1098956382188994574) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 1062977062656868432) (lf 79791760533807327459983364)) (node (lf 7583703057) (lf 1080987063388209176) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472097464460) (lf 138001863278660) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 8781388851895389683734) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957257) (lf 94568939749420) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 8855355985369596788782) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 7969669054559328321544) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 828752495148138532) (lf 7986913385) (lf 7986913385))) (node (node (lf 188431) (lf 1144037463741677664) (lf 188431) (lf 188431)) (node (lf 4228309039) (lf 963875881695756352) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 8560262102494514708488) (lf 1040479) (lf 1040479)) (node (lf 3260687) (lf 1153022670817132582) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3391835) (lf 8781623057767711047736) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 819750793317302296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877768) (lf 1130533258909286422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957033582820) (lf 1153052356020912142) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1155085) (lf 1008895936393117712) (lf 9003074085033454960744) (lf 1155085)) (node (lf 29140480991253) (lf 810742499248603180) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 138003205521488) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 1107967979624464406) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 8855337974269622157364) (lf 3825639449) (lf 3825639449)) (node (lf 794713) (lf 1153011673687425032) (lf 794713) (lf 794713)) (node (lf 1040507) (lf 8707691955289546227748) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 6420241635954756255760) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 8265105227498765598796) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668568) (lf 6789140486433576091660) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408169) (lf 1153049059096592422) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 1153030369411907652) (lf 11074117765)) (node (lf 61026049810471) (lf 98964368424984) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258696) (lf 140754334023716) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930637) (lf 828743700665794580) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11610988677) (lf 105564055535640) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447589) (lf 8855337969871575646252) (lf 103916265447589) (lf 103916265447589)) (node (lf 679955) (lf 1130537662458789992) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 1153029266813255702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 105564056027200) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 1144013269855338548) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1071931485487235080) (lf 761931) (lf 761931)) (node (lf 141304358953151) (lf 1044925280483409956) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 127005875364007) (lf 8264952072126085890064) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1144037459111149664) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 972854491232206860) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 1044942872669356080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 972886377069412422) (lf 9597689991)) (node (lf 3288719405) (lf 1144019866924613656) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 16844980272) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 140747421122580) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 8322048024) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 1144008871808827436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 8559928836122088685576) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800631) (lf 9076861016248450646038) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 1008918477656555596) (lf 5972893717) (lf 5972893717)) (node (lf 4362575925) (lf 9371954895824997842998) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 9003074047650059616292) (lf 3162371) (lf 3162371))) (node (node (lf 3825606693) (lf 7896107262643771342864) (lf 3825606693) (lf 3825606693)) (node (lf 12027736550504384708614) (lf 1130481581190922252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 6789140487533087719438) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 1098997064119550000) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 891813886658396216) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 783720896249823256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 1130493676355878932) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 9002839848374808018958) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 107212047581200) (lf 1071986461069115472) (lf 900799099506311300)) (node (lf 3691421747) (lf 1144046255204073496) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 1130534361507938372) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946257) (lf 747680004737122326) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724123619464) (lf 819750800632234030) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 8855446057362144362542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 9002686722688942260232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815033) (lf 972867685371478052) (lf 7986815033) (lf 7986815033))) (node (node (lf 532505) (lf 774698303697911824) (lf 532505) (lf 532505)) (node (lf 8523341871) (lf 9371954901322555981888) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 8781695088973470040072) (lf 1827031) (lf 1827031)) (node (lf 3277079) (lf 972868784883367974) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3375457) (lf 8707908139066776682552) (lf 1089541)) (node (lf 103915460010125) (lf 963865983540641816) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 1130494776941264932) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033566408) (lf 738671705970737172) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9887797121270329483268) (lf 89619862355984) (lf 9076870070726705397868) (lf 9887797121270329483268)) (node (lf 64325255864341) (lf 7896026213243641315372) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418129) (lf 138005084799056) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347177) (lf 828744800177422358) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 900825483422752832) (lf 1220629) (lf 1220629)) (node (lf 532537) (lf 8855355988668131672116) (lf 532537) (lf 532537)) (node (lf 729113) (lf 747672310303211528) (lf 729113) (lf 729113)) (node (lf 14020088513050675347548) (lf 7305793448880598712356) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229502117) (lf 7895981161854204739600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 9371954907919625748556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 76971183046668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 9076897053841562697766) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 1098986069003206724) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 918834384642424856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 1130512369261789222) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1153022669609173012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 109964249595928) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 8265060173910305767468) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771729391762) (lf 1130538762238869612) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 958565) (lf 1044917583902015510) (lf 958565) (lf 958565))) (node (node (lf 117659959222406) (lf 1144019866924638272) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564861) (lf 864791192335286326) (lf 1564861) (lf 1564861)) (node (lf 12765696389844770111562) (lf 7305739390291907379208) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9445881521099733975230) (lf 1107975676206120996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035927981061849222) (lf 7527091316375616405520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 137997836484616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 9002983962463372509196) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 108857020432432) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 140750776565830) (lf 10134610055)) (node (lf 4362477615) (lf 1080973869248479256) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 138004682096688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995246) (lf 9003056024455457079316) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 26939175854089) (lf 139651063988248) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 8264961095818015064110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 6789068426640514777096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310421719) (lf 1153056754604359702) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3825410057) (lf 1080976073842098252) (lf 3825410057) (lf 3825410057)) (node (lf 8389107765) (lf 7527172407557188288576) (lf 8389107765) (lf 8389107765)) (node (lf 761933) (lf 7969885227341442498568) (lf 761933) (lf 761933)) (node (lf 3482023) (lf 1153056755543883812) (lf 3482023) (lf 3482023))) (node (node (lf 7046897701) (lf 9371846788543219826704) (lf 7046897701) (lf 7046897701)) (node (lf 127008023060679) (lf 137998104920076) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 8560027918612425900046) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211591) (lf 1099005860212703280) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 9076689898154307928120) (lf 1335429)) (node (lf 59926672416805) (lf 900814488306286616) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 1130522263658627092) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1062927584633421838) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960827576452) (lf 864770297789153296) (lf 140753863868496) (lf 109960827576452)) (node (lf 12148170899) (lf 7895990184446622285868) (lf 12148170899) (lf 12148170899)) (node (lf 16040845455) (lf 138001997496390) (lf 16040845455) (lf 16040845455)) (node (lf 62129856716849) (lf 9002758787979561713686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731932296) (lf 819754099167117364) (lf 9731932296) (lf 9731932296)) (node (lf 3825655861) (lf 8264961099116549947444) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 6789140484234552836104) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 1098968476816900132) (lf 7852466233) (lf 7852466233))) (node (node (lf 794689) (lf 864770297587499024) (lf 794689) (lf 794689)) (node (lf 17114341567) (lf 8855355999663247949896) (lf 17114341567) (lf 17114341567)) (node (lf 6510338129) (lf 9003074032256896827400) (lf 6510338129) (lf 6510338129)) (node (lf 3408159) (lf 140748629082150) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 1153051259327840312) (lf 4630618117)) (node (lf 1062952877763674276) (lf 1144009971319816216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 1130512369127571492) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 8707610881700160389140) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988683) (lf 94568939094040) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 7527136367765052981292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755400) (lf 1130533263338471512) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140753663541480) (lf 9002839852772854530070) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 98966046916740) (lf 918841539252813888) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 8855401024664405458996) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973286937) (lf 9002758780282980319240) (lf 5973286937) (lf 5973286937)) (node (lf 114852565098911132447113276) (lf 1153029267752779812) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026915284114751620) (lf 7084333429808762830864) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 8855446079352376918102) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 7231952416195958210572) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 1044936275599491120) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 9002983993249698086980) (lf 2617319431)) (node (lf 131403384971407) (lf 100063880069144) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1130533259983028262) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 9002893894868871446548) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956875) (lf 117653516083224) (lf 9731956875) (lf 9731956875)) (node (lf 6936804533563976614036) (lf 8855401020266358947884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852302357) (lf 140754334695542) (lf 7852302357) (lf 7852302357)) (node (lf 134706416615604) (lf 8707836062781040951318) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910025) (lf 963880277192015939) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 900819989354315830) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 8707691939896383438856) (lf 2056413) (lf 2056413)) (node (lf 141304358904001) (lf 9002983975657512042532) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 2617548809) (lf 7379562399781945344016) (lf 2617548809) (lf 2617548809)) (node (lf 8412634141899923931268) (lf 137997836746760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1153051256375050252) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 118753162035248) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 1153049061244076102) (lf 13355901063)) (node (lf 62125695688721) (lf 1008918473160097816) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886871693) (lf 1130511270958104632) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058031) (lf 6125057705276382412822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44533509398543) (lf 864785697394393132) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015777091751) (lf 8265006131814288850990) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 9002677715489687502856) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323383) (lf 747687703466000420) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 84628054252196339615170568) (lf 117656066375747) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581245) (lf 900825486912454720) (lf 1581245) (lf 1581245)) (node (lf 1843421) (lf 1153030365385375752) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 1044926379994775590) (lf 3211529) (lf 3211529))) (node (node (lf 7046832137) (lf 918813497142902800) (lf 7046832137) (lf 7046832137)) (node (lf 8486466154191170060422) (lf 1130531059214909452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 9076536752677232869390) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 1108015258624950320) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1098979471933440056) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 1080958476085461016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874249) (lf 140754333892628) (lf 57729796874249) (lf 57729796874249)) (node (lf 860233) (lf 9076770939857856561166) (lf 860233) (lf 860233))) (node (node (lf 13624254603) (lf 900827137522073616) (lf 9076861052532334362712) (lf 13624254603)) (node (lf 16308920467) (lf 7527082324569524437036) (lf 16308920467) (lf 16308920467)) (node (lf 130856783528078) (lf 1130534361642156102) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129454063665) (lf 972859988790083606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570453523) (lf 1144013272338382900) (lf 5570453523) (lf 5570453523)) (node (lf 466999) (lf 8265006135112823734324) (lf 466999) (lf 466999)) (node (lf 6510288983) (lf 8560027915313891016712) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 7305739405685070168100) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1351843) (lf 1008885487810838544) (lf 1351843) (lf 1351843)) (node (lf 1144019871287656622) (lf 1008916276016054344) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 141302345474265) (lf 639588118269378572) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227943) (lf 9076770953051996094502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 7969885260326791331908) (lf 10000343173)) (node (lf 1433647) (lf 918833285130780696) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 1130533259848810532) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 1044916484390125588) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 98966985670680) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 864785694777147436) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078722576) (lf 140751984877656) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443662547) (lf 882787995705966614) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 1008911876090257472) (lf 47832447000599) (lf 47832447000599)) (node (lf 12886417588) (lf 1008905280899776564) (lf 12886417588) (lf 12886417588)) (node (lf 123159866687688) (lf 74772159791112) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544902398014) (lf 9002902910864219226148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691372583) (lf 8264925050528321617936) (lf 3691372583) (lf 3691372583)) (node (lf 1614019) (lf 9372026971011221946454) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1153022669072302092) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 140749836845104) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 1153049061109858372) (lf 4764852231)) (node (lf 1071961176664260774) (lf 963875879145439256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551710789) (lf 140754334040102) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152620) (lf 1153030366190682132) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745222795) (lf 123158389325848) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 1008900882853265452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063285182484) (lf 630578719991365640) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2023543) (lf 8707908120375079010326) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 1080973874818842696) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056371) (lf 8265105215404137693238) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 7305793433487435923464) (lf 1728715) (lf 1728715)) (node (lf 141304291786944) (lf 8781695104366632828964) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 7046832167) (lf 8855301925681393827856) (lf 7046832167) (lf 7046832167)) (node (lf 12027736550504451858498) (lf 1130534357481406472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 6051207674188580175886) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 134148203872304) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1677860873) (lf 3383707) (lf 1044953867785797712) (lf 1677860873)) (node (lf 62126769446957) (lf 1008923970718318616) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306960629901) (lf 1130531062167699512) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718443) (lf 738672807629848598) (lf 17114718443) (lf 17114718443))) (node (node (lf 3288473613) (lf 963864889196724268) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 8265042160611307880494) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 6789077433839769534472) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365750) (lf 8781397866791225835556) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14765162636) (lf 1080987068958376032) (lf 14765162636) (lf 14765162636)) (node (lf 1564735) (lf 8855355995265201438784) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 1071931485487497224) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 140748628820006) (lf 3195149) (lf 3195149))) (node (node (lf 1400875) (lf 963849493416689680) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1130493675953225742) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1153012773601722382) (lf 7986798663) (lf 7986798663)) (node (lf 3539273) (lf 140753863868464) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 8707746009480191049784) (lf 155653)) (node (lf 11745452171) (lf 1080943083728535568) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 1130533258372415502) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 140747018207246) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499207) (lf 3539327) (lf 1071984262045827152) (lf 110510650499207)) (node (lf 62126769446929) (lf 123153624596504) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854107422429315212) (lf 1130522266879852612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762366017710) (lf 9002749780780306956310) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44533509398537) (lf 94566322036780) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 8265105211006091182126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 8559964864919107715080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913369) (lf 882795691481890852) (lf 7986913369) (lf 7986913369))) (node (node (lf 778255) (lf 131949717749827) (lf 778255) (lf 778255)) (node (lf 516151) (lf 9371909865326282195008) (lf 516151) (lf 516151)) (node (lf 15101321431) (lf 8707836055084459556872) (lf 15101321431) (lf 15101321431)) (node (lf 3326223) (lf 8560172046994641551398) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3440987) (lf 9002983986652628320312) (lf 1335443)) (node (lf 95119232770189) (lf 864786790262095896) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485861384) (lf 1130537656955863062) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 6789077440436839301140) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217707533) (lf 1008913528579162128) (lf 9076861061328427384936) (lf 42334217707533)) (node (lf 64324987412517) (lf 9371756731943835041836) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 138004279394384) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107241) (lf 140747555078166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 1144014371850010678) (lf 14161207443) (lf 14161207443)) (node (lf 466997) (lf 900818889842688052) (lf 466997) (lf 466997)) (node (lf 6510288921) (lf 747672308155727880) (lf 6510288921) (lf 6510288921)) (node (lf 2089211) (lf 9002839860469435924516) (lf 2089211) (lf 2089211))) (node (node (lf 3557138469) (lf 7084324422609508073488) (lf 3557138469) (lf 3557138469)) (node (lf 141300197728441) (lf 8855401037858544992332) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589652184) (lf 738667310071709708) (lf 140752589652184) (lf 140752589652184)) (node (lf 3457321) (lf 9076861025044543668262) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 972885277557784644) (lf 13221601413)) (node (lf 61026049777679) (lf 1144013269854748696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296242312) (lf 137999849750566) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930605) (lf 7969822183543728963604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758472325) (lf 105557613084696) (lf 13758472325) (lf 13758472325)) (node (lf 103916265447573) (lf 900814491796176940) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 1130538761970434152) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 891795194960723990) (lf 2007157) (lf 2007157))) (node (node (lf 100065692762246) (lf 105561438314560) (lf 100065692762246) (lf 100065692762246)) (node (lf 516139) (lf 7896071254737473241142) (lf 516139) (lf 516139)) (node (lf 778323) (lf 1098953083654111240) (lf 778323) (lf 778323)) (node (lf 141304358887615) (lf 1062939679261327396) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 819750800901554310) (lf 8855247882485865283600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5167980613) (lf 1144046255204171888) (lf 5167980613) (lf 5167980613)) (node (lf 1990851) (lf 1062926485121794060) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 1062957271447273520) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 1044943972181082182) (lf 10134560903)) (node (lf 35737416622125) (lf 918844280247222296) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 138003205521456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574827) (lf 9002983966861419020308) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 26939175854093) (lf 13087244312) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855654) (lf 7896017207143898185774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 8707502788712033533960) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1153051257046138902) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759285257) (lf 1008918473160097859) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 1080963974449463350) (lf 4362575917) (lf 4362575917)) (node (lf 794717) (lf 9002893888271801679880) (lf 794717) (lf 794717)) (node (lf 3187075) (lf 9076861023945032040484) (lf 3187075) (lf 3187075))) (node (node (lf 3288637449) (lf 8265042144118633463824) (lf 3288637449) (lf 3288637449)) (node (lf 14430052551) (lf 1130484879725854732) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 7305649321597894688782) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 140751984590896) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 7969885253729721565240) (lf 1106053)) (node (lf 1417261) (lf 810742494416699416) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1130494775867523092) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 9076626824669780443150) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 783715955024183312) (lf 1099008059235991632) (lf 900799099506311300)) (node (lf 7717953587) (lf 139646433460248) (lf 7717953587) (lf 7717953587)) (node (lf 16040681615) (lf 1130537660042870852) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946225) (lf 7305658333195195957270) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724123619464) (lf 864786796906020910) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 1008901982364893230) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1153003977105915912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986683961) (lf 1044925280483147812) (lf 7986683961) (lf 7986683961))) (node (node (lf 794649) (lf 783705503086870544) (lf 794649) (lf 794649)) (node (lf 1040447) (lf 1080969472007602240) (lf 1040447) (lf 1040447)) (node (lf 17114587351) (lf 9003056017858387312648) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 1044926379995037734) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3408225) (lf 9003056044246666379320) (lf 872488965)) (node (lf 130304812884133) (lf 1008901980485435416) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 137999715532836) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 7305649324896429572116) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 79173159247888) (lf 9076897092324469669996) (lf 9731940491)) (node (lf 64325524299813) (lf 8264961094718503436332) (lf 64325524299813) (lf 64325524299813)) (node (lf 62128917192777) (lf 138005219033168) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837160) (lf 7969822184643240591382) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3556974613) (lf 900827140743299136) (lf 3556974613) (lf 3556974613)) (node (lf 4362543129) (lf 918833288352202804) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 7969741112153366380552) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347516) (lf 882795692287361060) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125906229436549) (lf 8264916043329066860560) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922748) (lf 1080976069077368908) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 1062926485121531916) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 882806686598234160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3285391) (lf 140750642348100) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 963870381587218456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980235) (lf 137999850012710) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 7305793440084505690132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154255887) (lf 112155286855704) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 8855355984270085161004) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852466245) (lf 1130537662861443182) (lf 7852466245) (lf 7852466245)) (node (lf 958517) (lf 1062931982679932950) (lf 958517) (lf 958517))) (node (node (lf 1677910037) (lf 1144021520621748288) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 7527172402059630149686) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 828737103596027912) (lf 1827037) (lf 1827037)) (node (lf 9445881521099197104318) (lf 140748494864420) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322024707295297670) (lf 7896026197850478526480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 1130504670667014152) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 8707908114877520871436) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 1044943972181000240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 8560262136579375169606) (lf 11208351879)) (node (lf 3288719377) (lf 109959484866584) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939107644646129676) (lf 138005084799024) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194347) (lf 1153049057888632852) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898505) (lf 783720904101576748) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 9371765740242601426990) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 7969660047360073564168) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421687) (lf 747687701318516772) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5972893705) (lf 112158508154947) (lf 5972893705) (lf 5972893705)) (node (lf 8389107757) (lf 7896107289032050409536) (lf 8389107757) (lf 8389107757)) (node (lf 1024093) (lf 8560181037701221892104) (lf 1024093) (lf 1024093)) (node (lf 3547567) (lf 828753594659766310) (lf 3547567) (lf 3547567))) (node (node (lf 7046733833) (lf 7896125277042280857616) (lf 7046733833) (lf 7046733833)) (node (lf 118210990497927) (lf 1130511268005314572) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 8707601871202370748430) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 140753058463792) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1153030368606601272) (lf 1597573)) (node (lf 59926672416781) (lf 918828887084204056) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 1130531059751780372) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1107963581578215438) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 900799095143424016) (lf 8707908156658962727000) (lf 1006739467)) (node (lf 16308936883) (lf 8264925065921484406828) (lf 16308936883) (lf 16308936883)) (node (lf 130856783528134) (lf 1130522267014070342) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722695761) (lf 9076545764274534137878) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 1008905279020367907) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 8855256909476329340980) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 7305649318299359805448) (lf 5973401673) (lf 5973401673)) (node (lf 7047159865) (lf 1107975676205858852) (lf 7047159865) (lf 7047159865))) (node (node (lf 303139) (lf 900799095143333904) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 918844283468480584) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 9076861008551869251592) (lf 6510288977) (lf 6510288977)) (node (lf 3440927) (lf 8560262118987189125158) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 9003083065844430651448) (lf 4630683653)) (node (lf 1062944631225090188) (lf 819754091852234776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 137999715794980) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 828743699055116308) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472331) (lf 107213926793240) (lf 13758472331) (lf 13758472331)) (node (lf 93091568007182266614972436) (lf 7896071249239915102252) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396644407632368042000) (lf 1130534362850115672) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140753663525096) (lf 9076626829067826954262) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237015) (lf 963875884313002048) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 963869284625989684) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 1153012773199069192) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089087) (lf 891802891542118436) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682161262724) (lf 7379481334988652527632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 1008923972597448790) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 828739302619283468) (lf 1876131) (lf 1876131)) (node (lf 3309873) (lf 1062950674377408560) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 1153040265016705092) (lf 4764803079)) (node (lf 131404458746023) (lf 1144014369366392856) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388921925) (lf 1130534359494672422) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 1153029266679037972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387271) (lf 117660831105048) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 963864886579478572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711205956) (lf 5239505895649074839560) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16443654324) (lf 9002983967960930648086) (lf 16443654324) (lf 16443654324))) (node (node (lf 3825410071) (lf 1008916280780783688) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 8265060179407863906358) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 8781478916191355863048) (lf 1827027) (lf 1827027)) (node (lf 141304358772929) (lf 9076770951952484466724) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7046750245) (lf 7527136352371890192400) (lf 7046750245) (lf 7046750245)) (node (lf 1026930679425286276) (lf 1130522262853320712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1153052355886694412) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 127550328799280) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 9003074066341757288518) (lf 13356032135)) (node (lf 4362477613) (lf 1080976068271767576) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 1130512370469748792) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114734831) (lf 738672805482364950) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140957193) (lf 864785690951942188) (lf 1140957193) (lf 1140957193)) (node (lf 135802505339063) (lf 864786794288775214) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 1153002877594271752) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 7969741127546529169444) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684796045) (lf 1144031961552699459) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 9371846814931498893376) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 972852292208951304) (lf 1810637) (lf 1810637)) (node (lf 3227913) (lf 1062940778772693030) (lf 3227913) (lf 3227913))) (node (node (lf 7046897673) (lf 9371864802941729341456) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 1130533258238197772) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1153011674090078222) (lf 7986864231) (lf 7986864231)) (node (lf 3408201) (lf 140753326932016) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 140749837041720) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 94566321848344) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745161) (lf 1130493676490096662) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 8707908115977032499214) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 918813493921603600) (lf 9076897081329353392216) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 7896017206044386557996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783495310) (lf 1130537660177088582) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312605488510992432) (lf 1062931982679670806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 8855301945472603127860) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 8707601867903835865096) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338057388088) (lf 828752496758816804) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1368227) (lf 1080943082922508304) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9371954905720602493000) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 1153002877862707212) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 1153040263003439142) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 8560181070686570725444) (lf 11074084997)) (node (lf 26941189316623) (lf 963869282075574296) (lf 26941189316623) (lf 26941189316623)) (node (lf 972888033719779464) (lf 1130534359360454692) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 1062930883168043028) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 107214463729688) (lf 11611021453) (lf 11611021453)) (node (lf 134702591025331) (lf 7527172396562072010796) (lf 134702591025331) (lf 134702591025331)) (node (lf 101553901350691461164236816) (lf 140754334449752) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577880275) (lf 8560172038198548529174) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 1008913531800387648) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 9371954894725486215220) (lf 516157) (lf 516157)) (node (lf 15034163400) (lf 972852292208689160) (lf 15034163400) (lf 15034163400)) (node (lf 14093884496544365527102) (lf 9076689887159191650340) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6912598055) (lf 7084360451406527102992) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 1144031961553010774) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7969876222341210996748) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 891820483057057840) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 9003074065242245660740) (lf 2617434119)) (node (lf 1071952929991475342) (lf 1008911876090232856) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162629) (lf 138001057775664) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 1044916484390387732) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11745222791) (lf 131948912074776) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 9371954890327439704108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262308438036) (lf 6124958618387998687240) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 8523800691) (lf 1153049058022850582) (lf 8523800691) (lf 8523800691))) (node (node (lf 48932092846103) (lf 109959484866627) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056363) (lf 8855401025763917086774) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 882780299124572168) (lf 2056403) (lf 2056403)) (node (lf 141304291655872) (lf 9003056033251550101540) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 3825524745) (lf 864770301614358544) (lf 3825524745) (lf 3825524745)) (node (lf 12027664485213765386246) (lf 1130537656016338952) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 1153003977508569102) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 17180524592) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 1062968266563715152) (lf 40133852274697)) (node (lf 62125695672337) (lf 1080981565829988376) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062970472097464516) (lf 1130537659237564472) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943791) (lf 7969732112650693017622) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 1008900880973979692) (lf 5435957261) (lf 5435957261)) (node (lf 135801968418983) (lf 900815591307804718) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 7231799291609604079624) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280234678) (lf 9002758795676143108132) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14765490324) (lf 123153624596547) (lf 14765490324) (lf 14765490324)) (node (lf 4362592303) (lf 918839885421969472) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 1098953083654373384) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 7969822193439333613606) (lf 3244301) (lf 3244301))) (node (node (lf 3154485291) (lf 9371909838938003128336) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1130494775464869902) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 78070694674446) (lf 7986798631) (lf 7986798631)) (node (lf 3375437) (lf 140753998102576) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286731) (lf 3178833) (lf 9002893914660080746552) (lf 286731)) (node (lf 15772016811) (lf 9372026932528314974224) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 1130537656418992142) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 7969822180245194080270) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499205) (lf 79167186206736) (lf 1099005860212703312) (lf 110510650499205)) (node (lf 91882494649641645491191824) (lf 1144037459110920216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1062970472097415308) (lf 1130531062973005892) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 9076536757075279380502) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1144008874291871788) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 8855401021365870575662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 8707538817509052563464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913337) (lf 891802890870849572) (lf 7986913337) (lf 7986913337))) (node (node (lf 1288081174635397134) (lf 1144046255204073539) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8523341879) (lf 8855446067257749012544) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 1153040260990173192) (lf 1843423) (lf 1843423)) (node (lf 3162391) (lf 8560181054193896308774) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3490139) (lf 9076770962947600744504) (lf 1597587)) (node (lf 130303739125925) (lf 900815587817930776) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 1130538756467507222) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 8707538824106122330132) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 1080953530431176720) (lf 1153051262549065832) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 7379517379178834346028) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 138004547862608) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 7231952421693516349462) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161436819) (lf 900825483422728227) (lf 14161436819) (lf 14161436819)) (node (lf 3825639449) (lf 7896125296833490157620) (lf 3825639449) (lf 3825639449)) (node (lf 729161) (lf 6789149491433807593480) (lf 729161) (lf 729161)) (node (lf 2056435) (lf 9076626836764408348708) (lf 2056435) (lf 2056435))) (node (node (lf 6778363941) (lf 7379472327789397770256) (lf 6778363941) (lf 6778363941)) (node (lf 106115624304824) (lf 8855446073854818779212) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 9002749775282748817420) (lf 843877) (lf 843877)) (node (lf 3522857) (lf 1153051258119880742) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 1044942872669454404) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 864791188308672536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 1130504672680280102) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 8707691946493453205524) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758734477) (lf 107215269134360) (lf 13758734477) (lf 13758734477)) (node (lf 134702859493557) (lf 9371846803936382615596) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 140754334580840) (lf 14430134419) (lf 14430134419)) (node (lf 1024117) (lf 8560181045397803286550) (lf 1024117) (lf 1024117))) (node (node (lf 117657878806662) (lf 107215269625920) (lf 117657878806662) (lf 117657878806662)) (node (lf 417835) (lf 8265006136212335362102) (lf 417835) (lf 417835)) (node (lf 778315) (lf 140746615554056) (lf 778315) (lf 778315)) (node (lf 9445881521099734106334) (lf 1071946878650286116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1035927981531652258) (lf 810727106085814288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6778626117) (lf 1130493675550572552) (lf 6778626117) (lf 6778626117)) (node (lf 1990819) (lf 140746884251660) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 1098986069003108400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 1062958370958999622) (lf 11208302727)) (node (lf 26941189365777) (lf 963880277192015896) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 138004279394352) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574767) (lf 1153040261795479572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898509) (lf 139648916504600) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 8264952088618760306734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 9076437670186895654920) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 1153052356557783062) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 1008918479804039244) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389140541) (lf 9372026953419035902006) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 1153029265873731592) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 1153051257985663012) (lf 3318163) (lf 3318163))) (node (node (lf 7046832165) (lf 8855337954478412857360) (lf 7046832165) (lf 7046832165)) (node (lf 15503794375) (lf 1130493675819008012) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 738668409583337486) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 1062977062656868400) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 8560181064089500958776) (lf 1138821)) (node (lf 26941055131685) (lf 819749693805658136) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 137998641790996) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 9002893891570336563214) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 819744752043212816) (lf 1108015258624950352) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 7084333445201925619756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14966907023) (lf 1130538759554515012) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 7969741119849947774998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731948684) (lf 1008913530592428078) (lf 9731948684) (lf 9731948684)) (node (lf 3825655861) (lf 9371954891426951331886) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 6125057697579801018376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 1062939679261065252) (lf 7852597337) (lf 7852597337))) (node (node (lf 532497) (lf 810727101253746704) (lf 532497) (lf 532497)) (node (lf 12953575607) (lf 1144019866925105216) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 1153049057083326472) (lf 2089183) (lf 2089183)) (node (lf 3424537) (lf 1062940778772955174) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1153049060304551992) (lf 1409359877)) (node (lf 130303739076749) (lf 1080959575597105176) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 1130504672546062372) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960491) (lf 738671708118220820) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743115) (lf 1144003925214478352) (lf 1153055660864077932) (lf 95117487743115)) (node (lf 64324987297813) (lf 8855256905078282829868) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843385361) (lf 17181925456) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507124990184) (lf 8707691947592964833302) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12147925139) (lf 918839888039215168) (lf 12147925139) (lf 12147925139)) (node (lf 466969) (lf 9371864822732938641460) (lf 466969) (lf 466969)) (node (lf 53332287234073) (lf 8560036922513145774088) (lf 53332287234073) (lf 53332287234073)) (node (lf 14020088513050675216444) (lf 7969876235535350530084) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 810742502000967812) (lf 8855211853688846254096) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441922744) (lf 9372026965513663807564) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 1098955282677366796) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 101160438923312) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3309935) (lf 8560262135479863541828) (lf 1006706695)) (node (lf 96218744414351) (lf 1008906378532012056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 1130522264866586662) (lf 1925323) (lf 1925323)) (node (lf 132507057873101) (lf 882786896194338836) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961448974183116652550) (lf 112163272884248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 9371864818334892130348) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973254165) (lf 1130538762775740532) (lf 5973254165) (lf 5973254165)) (node (lf 8389566517) (lf 1098960780235767830) (lf 8389566517) (lf 8389566517))) (node (node (lf 13745439023113) (lf 918844280247222339) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 8265042165009354391606) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 7969822176946659196936) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 8560262117887677497380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3288653861) (lf 8264961079325340647440) (lf 3288653861) (lf 3288653861)) (node (lf 1026932878649893058) (lf 1130511267736879112) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 9003074034455920082956) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 1062958370958917680) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 8707908146763358076998) (lf 13355835527)) (node (lf 7583703087) (lf 1144024264971190296) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 138005219033136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090799) (lf 9003074038853966594068) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473615) (lf 810742501865848876) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 7379562416274619760686) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 8559955857719852957704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 6789149506826970382372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5973155865) (lf 1144026463994478659) (lf 5973155865) (lf 5973155865)) (node (lf 12953559221) (lf 8265042170506912530496) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 8707754990291166740488) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 91264834207782) (lf 3383707) (lf 3383707))) (node (node (lf 3825606665) (lf 8265060158517142978576) (lf 3825606665) (lf 3825606665)) (node (lf 15503909063) (lf 137998105182220) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 8781388847497343172622) (lf 7449944167) (lf 7449944167)) (node (lf 3260743) (lf 1071986461069115440) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1044936275599687736) (lf 1138823)) (node (lf 59926403915789) (lf 963864884028997656) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 1098959681194197012) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 8560262105793049591822) (lf 7584161865) (lf 7584161865))) (node (node (lf 9597722763) (lf 900809545336029200) (lf 1153049062452035672) (lf 9597722763)) (node (lf 12282388627) (lf 7084360466799689891884) (lf 12282388627) (lf 12282388627)) (node (lf 122059348295822) (lf 1130531063107223622) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695729) (lf 882787994900496406) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 1008913530995081268) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 7379562419573154644020) (lf 4362543159) (lf 4362543159)) (node (lf 729175) (lf 738665111048454152) (lf 729175) (lf 729175)) (node (lf 1693418338862825560) (lf 140748494602276) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 319523) (lf 918813493921251344) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9371864833728054919240) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1153051256106614792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 8707836071577133973542) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 1153055657374416952) (lf 4630814725)) (node (lf 1062952877763674252) (lf 864790088797028376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 1130522264732368932) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 882786895388868628) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 95668450738200) (lf 9731940485) (lf 9731940485)) (node (lf 93091568025198314593222676) (lf 8265006130714777223212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716465226405969936) (lf 1130537661385048152) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986913395) (lf 1153022669743390742) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691192343) (lf 963875879145463872) (lf 3691192343) (lf 3691192343)) (node (lf 12416630964) (lf 9371909858729212428340) (lf 12416630964) (lf 12416630964)) (node (lf 15034163414) (lf 828737101985349640) (lf 15034163414) (lf 15034163414)) (node (lf 14093884496544902529118) (lf 7969885242734605287460) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113556504708) (lf 7527055287578597376016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 9371954913417183887446) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 1071957873766367280) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543626759) (lf 3457393) (lf 8707908145663846449220) (lf 1543626759)) (node (lf 131403384938639) (lf 900825483422728216) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162635) (lf 1130537658029604902) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057627309) (lf 891794095449096212) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956871) (lf 123156241842200) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759956) (lf 9371909854331165917228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200349672228290580) (lf 630578717843881992) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 134706416615604) (lf 9076770944255903072278) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5972893719) (lf 1080973872671359048) (lf 5972893719) (lf 5972893719)) (node (lf 2056383) (lf 8855355989767643299894) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 9002839845076273135624) (lf 1827019) (lf 1827019)) (node (lf 141303419248833) (lf 1153040262869221412) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 3825606695) (lf 7896071233846752313360) (lf 3825606695) (lf 3825606695)) (node (lf 1026932878448541828) (lf 1130531058946473992) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 1153055654421626892) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 129749620490288) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 9076861042636729712710) (lf 7305658333200028598407)) (node (lf 3288702993) (lf 112158508154904) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 138001057972280) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735727) (lf 6789140491931134230550) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 26939175837705) (lf 878307491996762156) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 9371810776238875213870) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 6124994647185017716744) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805189939383) (lf 8560036937906308562980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832279693) (lf 1080987066810892384) (lf 14832279693) (lf 14832279693)) (node (lf 1548469) (lf 7896125303430559924288) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 1044909887320621064) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 1098969576328527910) (lf 3326217) (lf 3326217))) (node (node (lf 10920940896786848202788) (lf 8265105194513416765456) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 44535120453701) (lf 1130537656284774412) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 747675606690611214) (lf 7449927751) (lf 7449927751)) (node (lf 3424585) (lf 1108016358136594480) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 8560262128882793775160) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1144008871808172056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135754527527676485877828) (lf 137998776008726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 9003074035555431710734) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 963849490866397200) (lf 1153055659521900632) (lf 13624270987)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 1071978770662473870) (lf 1130538759688732742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510795824) (lf 1071939182068629526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013707411) (lf 963870386754863158) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 864790092823658548) (lf 4362543157) (lf 4362543157)) (node (lf 5973401625) (lf 9002749773083725561864) (lf 5973401625) (lf 5973401625)) (node (lf 1693417238545760312) (lf 7969822192339821985828) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1400995) (lf 79173158895632) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 1080973870054113352) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095064) (lf 1153003977374351372) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 8707908129171172032550) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 8707755023276515573828) (lf 13221568645)) (node (lf 61026184060967) (lf 1008905279020367896) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044945627757707400) (lf 1130537657895387172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 1071938082557001748) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13758505101) (lf 100066497314840) (lf 13758505101) (lf 13758505101)) (node (lf 99517816152213) (lf 7896107278036934131756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 1130533264412213352) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 8707745990788493377558) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 1080969474624847936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499763) (lf 1080962874937835572) (lf 499763) (lf 499763)) (node (lf 778333) (lf 1044909887320358920) (lf 778333) (lf 778333)) (node (lf 115457101795695841518534718) (lf 1153030367264423972) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120685952352403462) (lf 7527082309176361648144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1080987064193646688) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1153029266142167052) (lf 1990891) (lf 1990891)) (node (lf 3473717) (lf 107757508788272) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 9076861041537218084932) (lf 4764917767)) (node (lf 1071961176664260750) (lf 1080969471201902616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 138001863180336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 1062930883168305172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783705509597364358) (lf 131954482479128) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499191) (lf 1080958476891324460) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711091220) (lf 639585917098639368) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8523800679) (lf 8781713111068560949270) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677893641) (lf 963882481382768716) (lf 1677893641) (lf 1677893641)) (node (lf 1126004373065187498) (lf 8855446061760190873654) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 7969876220142187741192) (lf 2056395) (lf 2056395)) (node (lf 1157564758318907584) (lf 9076843009546522525732) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 7046897703) (lf 9371810759746200797200) (lf 7046897703) (lf 7046897703)) (node (lf 12027736542807803314182) (lf 1130538755527983112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 6125057700878335901710) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 1044953867785797680) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899086345) (lf 3441023) (lf 1098997064119550032) (lf 4899086345)) (node (lf 4362477585) (lf 117656066375704) (lf 4362477585) (lf 4362477585)) (node (lf 990904631520952460) (lf 140754334187576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718439) (lf 8560027923010472411158) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398541) (lf 1008913530458210348) (lf 44533509398541) (lf 44533509398541)) (node (lf 135801968418967) (lf 7896125293534955274286) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 7305586267904576503816) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 9076545771971115532324) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14765490316) (lf 123158389555296) (lf 14765490316) (lf 14765490316)) (node (lf 532543) (lf 8265105220901695832128) (lf 532543) (lf 532543)) (node (lf 8523604055) (lf 1107960283043332104) (lf 8523604055) (lf 8523604055)) (node (lf 3162383) (lf 8560118003799113007142) (lf 3162383) (lf 3162383))) (node (node (lf 11745468587) (lf 8855446040869469945872) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 137998239137806) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 1044913185855242254) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 7305793459875714990136) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p32514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d040ad80058106001409f520780aa481c0a98082a44b07bc78452238bae188a90dc5d7243548863868f4aa43f0be40e552058776481290ec6ab0c45486e31192198d563d3290bcf4b0e0a477c7a452158bb6189a380c4cd099e1c047a482cd1c5d484e06c8110a423081c1af520f89220442380c4cd1e921764380520d8bb21b5a902c0492409482e3039138a41306740e55207805600c479683bb0bb6481621983d4a4071aa47a65201876a17ec27183e0a3ff060c6f35121a2423d228fed1030fd547ee3ea87f2a3f30b3409951f780c6379c03281831cf547d62ab847ca3e716fc34244f989f213d42b051f18b7e1b428b2c7131e9114361de842b22c9142e28585550a1947be06c8de6a3d30ecc02f83fb09d2479c8f4813ea3db14f41f28536a3d717948b34837877620da8f4d1d70fdd479e2fd84e907c14796032808ea3c7183c03483f2a3c300e408491aaa3bf176431351dd89fa0fca8edc011001a05128ecc00d028d475e426878a85bb10e404842d985ba0d3416c51d58b160f9428251d38b0a167a880c075220147462c385a08e8f163c33a8746a21f0e64887414b86ce0d8c1b28aa28293052c00c8148a39f0c7c8e551cd8336010c0d751cb865e0cac51b46d98892125a36ac6d90b621b52330c01f016a433a32ec6610b5e19728e4c571090d471e390856f014a11bc32591c5843e470e43987ad90b21eb28e0c17b023a433a04fc49d092a027c06f41b78bd206da8dfc189031e297a8dec189031e230a8ddc11d028d46e62d691b78b5e1a128dac189032228b28d9c559092d432e12587232195466635c9198a363047409951af812e037a8d6c58b0ac146ae04b80c8a3531c943ae47018d721b5a37ec6fd0b721c028d3c18914313f667eb8fd90d123f528afc28b0692457c43551a58312064454141cd8c2207328d1c571228946861c89110a33f15342a884948b4b0eec2b883d68b4716942a685a2a33b15cc8a247d386921f7c3e947c790c61f1a8cdc6e70dc229528ccc6090e821bea8cbc3bb0bca0f5a8cac1910312063c52e519385f6141a8c8c74507221a128c7c19f040200a28c6c391074d462e00d85c8a31317fc1efc3b507bd0f3e1dd83cea30f0ed403083e0a30b0eec01f83d6a307067430685c8a3031d141d1875a8ecf1e7c3b387f107c545fe09284f5099545f62c38496a2f7183403381c8a2f3023c0488063021d45de36686c7138d45d68ab8806a2e71fa4433877090f321e443d880ea2e331b48b7c70318dd45b63818cac983307fc12c42a798fa0a9c60c516b89aa45a6438881390c6204a862c7212189459e1dd843522cb00fc1ea51638b921c9c35e8560a2c31804311515f90f61f328aec37d07412186438871b0ed31da4430515b8ad21caa8acc3b307910f6e1da83daa2af219c3f4515596e2062c535472d8e421cb28a9c0f5020604046d54e2582be054c0b58e24a29711ec8a5515180c601a424b472b8e421caa8a7c999027a26428a6c72106d61cb28a5c6d122871c9c8a151498bbe1a9c32c90b90cb5451e1d985cf081a0f228a2c5870b3d450e35d8560a28307fc04e80de8a871c942c686f50e9511be1b6864b0e6111a6234854308dd44fe2b285210b2d386e2b7864321891e561c9874c876320743ca43af833600f42f382cb0369024e1d8834b075d0246049800d0121386603280909c1b01241e84e09a18220aa3c7c8630f1d381e30a86131c12383470d8e070a060c0c37f87110d723862706c6130e2a1c3c7068e0b2267140c899513d87321d3a89dc5db079d44e60ce82f7039544de27d83f2a26b067430381c8a2670c0c8905131813a093c06f512f8bb2188a896c60f0d720bec37f512b85320d7a894c291060d385e02481329c13382470b870b1c0d382638687091c111d3e392874e88eb178423a83d6a24f07fc11851258bd2012c1e9512390521f9a890c6b90dfd3fde08f835e8be317bc2f88ff6a23f15c488ec44908fd446e30881caa23306740e651178246051288ac11d0289444e2b990b6a22307fc12f510f8e4a163c341874ca21b067430981cca2170dcc1d651098fca1df642d877ca20f441c3aa875116f5441e5d3875316f1211642d8844a20b1ae436847c18ae211fa3b6c76d0f81440e43487e2a203184c0e5481990f620623d5c86f0f5543fe436882c903f20d440f481d8ed2207287ec81f106a1f2287dc57521f30dcc0bf50b98aea42e23a4c7250e9143de364836b0e5d43d6318865aa1e7215c34f50f18f7a218c43850ef83fe096a315c5ad0df518a631485ad0c5543b630486fa90af21e443d88528ed71dac42b50eba18221aa874c371074d439e062817ea1cb067c0d0835ea1c707fc11b50e18c321a823b7c76f0f860b9a86fd0d107411eee43787ba91370efc1e08560912f226c44b8028a1bb145c26084d8a1b71304277485590aa1a8a86cc645043d435e14890d583fe0dd41af50d38e420c8436483a10e5a434643687d8a19f05fc0bd83770265433614582e6906f17941ea47dd8eda1f723b2c765106e16aa865c73d11021ece42c87b2a193092c42987af90f61eba863c11d0051431634f873110ab2154436c86f10d91e4643d8790a187220c3cbc8350f2d430643d8878a17f0dbc1d350bd86ea08ca85dc87910f61f5a85cc0c7216f0de40bf50b5889611f2859c44f0929) (ReplayFast.packedGroup 6 0x1a43b347858f0a48ba3f5c3d5000a0fd47a1860523bd1e161ea800507ea3d0c30280751e3a189c2ec8f49109e3d0c00283f507aa18143f547679e3a181400283f510a247da004c5ab001204fa1eac785009a3cd41da8f4307aa345c032806700c639ec7798de7032e17fc42186010c063d1c7a5824509d20b843b348439e120f5468b8f43000a3cd41fa86270bae3d14314878500c6379c0338ef300ca39ec0269203047a17fc0cb83b51086212c42d87ed0f360f8c09e81be908718b4346866a87ab1e140028f3507fa3cb47a183f50bb6007400683d48f3b21a442147678ece06fa24ec4490ac1126624c855709391e163c28f348f3300fc047477f90ce1dfa3c2c00507ea3d0c78491f90c52490404786871c5e004401f80391e5a369444a85ed0c0e18043018ef31e8e3d2c0cb823f0f3a018473d9243037e1e6443488430f0a491610a85d108c64862921c2df02891e760cb805f022e0b8427481bf0f3a21343c5814d027d225600283f51e86225431351f99e123d0c68b91f90c0e076477951f9a3f2345a920c03b011d48162ed9204a47f0eec02283d4a3f33d0c00283fd1e5a176c8fc523d8ea248ee2c485a0a473163c44d52378392485606c8090a3f30fd431347cd90f61f341a451f79e96477c90a4005800a47dc8fc523587261d4c1d651f9a3f20012919c6b90df147e68fc8ef30fd2345a44ac5db0bb2225479651f980e247e473d45a78b4e0f7a1eec3b507b948be7798f1d03ba345a8fcc06d23fd1fae8ef87ea823300ec04540058232038400291f91a2d48b62db8658a3f3022401c8da501f63c2208cc0051a2e3d0c8fc8118a3f7067488051f98c0a10c48ef87731e923cb4047803b09a638ba427c7131e811fae7a48f1d10a248b23cfc03b01110a1e1cf827914b643a450b41199e6a001468b8f43050e04648fd8e7b0f3e10e421b8f411e5a1fac044803b02c638ba3f5c08702c638bc08e84cd23f23d223cfd1fb1cf6023c01d8e2f0f3e058c7a0479fa4163bcc3148f09011e00e46d2803f1e5a00ac2ff8061076a213c1f087eb0fe221a4414877b0f3e48bc16f91daa45f17fc0308197037e08fc1318f47245e02aa8fdc7bf0872055c7a047bf811e00ec3d2c14d1c5d04667a180051a2e48cc21c84371e5a04647a080051a2e022401d87be82333d0c0028d171e6a0a1c91984371e5a10e47a081191e12482c77987a5066e1efc16684cd1e911efe2678e2e8f4b01848fd823f1e8e13347a48f4d056b1764354916082333d0c0028d171e6a0a1c91984371e5a021c21c8f41076a39ec02f84e5023217fc1f087ef109a1e2c2668f49099e38bc166833705be04fc08a813282333cd47a08e7b09ca017c7a18005061a0ed4779819d0c0e072c16f82f91e96142c8f387ef03f21c1442687a51e921e2c42c813f0f7e046408b82b51c5e0b3451e51fb8bfe065c16f82fb037e3d2c3d091fb240148ce047803f007600e47968e2f2466133c7a0523382f615cc29e523187760f52917c4630d4a3d12427c4e10a710a1e78e82870b96213c21c84371e823cb42e88f450e1a3d347a586ab244d213e3138607109d489e3018622a443156c2ab8504a42b1c1c7a44287850e213e77992211e391f9e1ac8258850f3cd44278da51e3a0a1c21c8f410e261c347a48f4b0f6b176488243c98c461724103866f04bd0a1e90a8f2d0066181c0ce81c904760ed431486270d0e175c7a2846307921f9c41487b51e1208541cf8286909f3c744278ef32443075c78447e38fc621a40309226909f3c740ce8607039648bc21c8f41109e39ec1819220909f3cd491784391e82181c0ce81c904763c74272805f076a1c4c7a48f4d0bb2188c34386ab0d523d147a385f70c5a213c1f0522f8c0e06740e580391e3a023431381090bb2379c7a481831cf60c0c916c7071e95480e9018f46a42b181c003c437242900160038004a453156c28251ef877601148f742c5858a489615d835ea437112424d52198c5a19328eec605077a10b48ee520785de0d7a8f7c47907a544de23b84710ac122562698f4890a30ef4301842d226d1e1e2fb83de800f040478440059e86001c00292288ee316e436840058b96067430381cb0c46189c16f87711e96489478e91391cf6001479685d10f0b48647a24005886610a47a080051e691dc630387848603015490042fd85fa0c041af4007800e3d0a002c15b0bf60012003c0072436181c914470190d220e42d54007a452481c00387011e961dcc7968f410c0a0ef47a2819d0396072491082df072a3c7489c82ed1cf6139c3b847018ee63cb47a087871de607743808f1c8f0f18143c2c19d0f0a072a3b9c605085248523b8c15b00a230d41d9803101061dcc3b8886910ce1f8c3c383c9027e118c26781151b4a38bc0208029013205d41af478585f2489478e4007a40e18141de8f45085a0fcc313862923be13f427d85b50bb63d2473d8f4b1e5a1adc02883b3000e072491440078d0e08ec33c8f470c5a17d4335884910a221a43ea88390f0a16ac0038895019e47ba427c7f10cd620a442752079e6a48949038f1ca4570b3436b5207a40e48a677987e983b23c22002c055076a13941f087e90fde219c42687710f160012913c7eb2311481e02a83b5033a181c89c81cb1cf60b7c17c8f4b23ce13a43f487ef10ce21343b8878b240e)) (q (ReplayFast.packedGroup 6 0x48de8f28011245701940a35217882e102c798520b8a3614c453351e788a2126a8f1d17f1c19473e30583f2a38f0fcc2d69230a31317cc34d83df22ff45d425d517b9bd2105c6f551498d361a4c7ad513b9e4e1c2479048678d0e1a644338deca273117c8a351318bc20f4a892c70d0e2a3d7a88dc69b0d323d62886c5550ab6125a880c395060d43de78381f11e71439e0568028a1b31d5c0494f4d8ae60ddc0bf4f4b8ae605ea7a4c6a90c513d1670687ed101612ec7a0c6870c513c7678e81df03e23bb279ad1450b0e1efa78ecf0d03ae3bda784c60d03913bce7798f3707ee3cba779c40b07fe3caa70dc4bb0b2214ea43dc70b1e2921be2c386d890d30b7c0a448678bae1882431c61307e5216e07881071bc1216630283f2909b1c8470d483f8c123d1241ec36d238d20ee3189148906b0db486c48338d1a4912414c3b523cd209e1ce91ce88df1c8423748258aea439a399c7210e6506fe0cb81be87c30ed41f047398e461ce239fc7230e7d1cee391873a8e6f1c8c39b47df8e4243da397c7210e5d0f8e1da83e28e631c84398473d8e461cf23e5c7df0f951f3e41a87ce902f20d44194805906a205a3eac83510091dde3ea87768fe320a43f8480390b2200a3fcc8590ff11fde43187f68f7b218c3de47b990de1ee23dbc86f0f6d1ffe43787fe8fa321ec3e847c390f61f0a3b1c84d0ec5202e42d880a851f21a4147477b90d21dea005c867001516ae41f85aa904720f42d54821907616aa2a5c8250a951f46410854a8f9f209c2a547b99046152a1a4c7d106911ede3e78348851f1edc14747638f720a3a005c76300151e1e2df865a880f016c3c34301880e0c020dbc19b036d39ee0ce917a9c5f0f048bf47478e4a1d1a706c0612311379e1dd8e0c9b4b0e4487447958e4a1e5223ac3bb08e9212e1dd913a908701c489c47e980da44c2361c7270d85082e0cf820a8e971c943a5474d8e4a1d320e4c19d0391071e0ce81c6836b066c0da41b1833606c20d9c19b036507160ce81c487a30eec1e843d787760f5a31dc7290c750fce1de83f2853b068414e44cb8782132a0d7c19b035d0f4e1dd83d28f0701c488d47678b1e1d9a0fcc60f03f1150e038920a8a070e5c2a143d580ea443211cc3bb2249072e01485bb039100160e58783047200147a38f4084730f542178f41000b1e0c00287150e121c3c78e8f4b1e92140c8964235846a0d3c11c47bf8aa2126a3c1c1cb07aa1e0c78e80050f7e1fa47a047bf8f06210a3c5c6790d5d1e0e1ea924300ce39ec4258f410f16072c3c1842f0f7d1e2e1ea884b1e82490c033819d1cf6017c02b8f351bce184c21792368f070f544258f412486019c0ce8e7b03960ef43099101085e072416f9241011e02441f9823b242a38bc01c80e109c2379c08b8da5027e02543c58783019d212e1ea92431e5a212a3c1c84d0f051efe3df83d48fd31e943f44c3581b2043a3d2c42f077a13ec8f141cb9e12001490b8f4b03963bca181c6310cb1072e3d283031e3a0f5400287031e923d340328c35033a0bdc19c8337038a072c1d183a5057a1834915521786063c7400283d51e5a3bca181c32f06051e961818e7b0f4a3c2400292171de7076c779521787aa001490b8f1d1e5a3d2c3818f49245f0b3436a521783e200128f7c54d0aa2125a8f4c5e123dd435e1ca90d6a2cb019c0ce917b0c1a094412a924c86070f5400283031e821c543848f1d1e96490c796c0670f110c0e18192428f431f543d04d178e821bf2181c3d522ca00ec79a800500ce0c0c73d92171e3a1e249208f4b086a1c0c7968f49059a0cdc09982df022a47a2181c005245e3c743858f4b0c2213fc1818d16a49f1134241524d8396492e176835ea493112424152478b161b628b2d1652487490c7794f438c123d0a921c00503b63c2290fc03f086a47928ffc6312165459690f800507aa019c3c48f4b22ca0f5490f80670f123d2c0ce8e2f000a3cd461a87031e9247ac796922f1cf6045c8f482df038a0cdc19c836f057a0e441af824f23fd48be00283d500ce1e247a587031e92067461a82f7038a072c19b83390c1a0dbc15e839124570d7c1278498a2370674181911aa43f3c7490bc00503e23c22901c55b0a1d47e617b807122290f561ea8f08a3ef0bdc0a451dd833a0be430881c6a2cb1c247a0512188921252330c5750cc11e260ce87889e8f13f429c481190de20427a2d1f30df13d0e3a086f8839b01c40ce83030399345e0028711224122562ef9104909f17cc1ef484b90960012421c84300091fae0ce87ea90971c247a5484981b600a2421c7151e3920e60ce82f922011fee0ce830322011fae17b91008fd31c2c7a543d587aa345a3d3c6b90bca48aa3c4c611243d1e163718a6e8ecf1a0c89e43d583e60012004c11702a204fa002c00507ea002468b83d500d23d0c9208e2f0c0a2252004c7e9001119ae03991dc8847123c2b041f9877a01cc28183f280130f547a18605000a0fd477980750ece06740e582f907b2002418681f90f4e1f7c3fd921708450026002808107aa01d47a186050ece44e473d805107ea477c7a4819d03960be47a586b705be072411d83bd07e613843b986290c4e3cb434386790b96175c1d98f471e8a17d4316866b1092212c434885b10721e2400447678ece3d0478e87eb22c91d9e7a183d50f0a) (ReplayFast.packedGroup 6 0x117c2d3c4b71012201c88191570b4d1b9608e8e1687931a6c3478f10840f081c2e4439f8bfa1c1c796839f00b6001443383f5079210e42a1879b10761fb41ef83dd0dca49ac2728f549077150c078880b1d0621ea1e4c0050bfa1c1c1cf806710ce0fd441d83c90c1a482417b879b01e2016c0c18e7f2526462241dc7070bfa20ec43dc18323ee39f241dc00501e217f43838f2d073e016c43383f50b2a37b461c8f5f10761c148b28f5d1e6e3d8241dcc331e191c1e1cf85fd10ce1c1c21c883b0db61e0c1e4866324be49143898183250520ee43383f50bfa0e7c3838439086e181c00280f100b63bec94c883b1e5e3d547858f510bf6117434c8f4507bd20ee94c859510763c9c7818f191e46480422e8699250a1fb241dc7130e1a3da47b585d90d52188a383c5fd1ce621ec7908f0d0e0e3d7c3c192528e0f219c21a8f31000a03c41cf805b07ea17ec38383df1eba3d843f6880b1df620ec88d8f5908ba12da77dc3c9073d21ee43385fd073e39cc21a800501e2016c1ec83f50be60f7c3f6880b1df621ec34d81f1096e3c9c78c8f2908ba1c0c7918f251076126277dc783030649bc922487b90f63c0a739ce731e3e3d3c3858f550f06497a739d1250f06494c38a92449bdb46246f64e2da2ea0f7a619cf5b229245fc20343c987b212621cfc5fd10ce38b41cf8e73079230cc77d8f2d1e7a1c0c79d8f3f21ef12648b28f37858e0e9419d4efb8c2a43da73cc6370ff7026410543c98bfa219c21781f11e3e1fac92f439f8bfa3bec71680050b2a1fec79c860700ce48240e48395033a0e7c73c87130e1a3cec79f8f3d0bb248cc35c86230ea60f243a8893c873f0e7c73ccf1b0a8639e23fdc5fd10ce10c43fd87eb24a51fee89287fb24a53bee2fe86151df64a443848f2d1e793bee2fe86150e2a1c240c18efb0fd63cb47434efba24a1fec73b4e739ce63ce421c8f369ce710bc2188f4e9c5b219c7168f07085e3c2a716c8670bfa3c1c2188f0d1bdb1c543848f031e5a3c526efcef308be4a32434c7151e0517f6002885b0bfa377c4338ded1bd2378421c88688a6314c428d8a7c9bdb001443383f50bfa377c6f08e2d1bca37b42ca91e29bdb1a6c34c86931bd637b494c8dee9c5b3784218886983b637aa2fec5fd00b6001443383f501e221a47768e2d1dee10e477a85951ce612ec40391570a2e0f72739c0050d321a4c77c92991df538b602d83f50be61a6c1ef87ed101612ec2c885950a6e3bd2434c00501e217f402d886707ea17fc70687f30f4238b421c84371ce608f4434925f00b638343f987a10bfe08f43f6886910163a0e741859509753a0e34c86931d06060c94c8e809d07060c7414e739c1a1fcc3d080f11e163c142ca928908ba3c3c3cd85ff00b621a412292991e2138b643383f50bfa38343f987a10bfe016c716823d10d2076c9294e2d90ce0fd42fe800501e23c34716927d1e1538b6786886707ea17f40028e0d0fda202c07883d90a22165421d92890976114c34386950d1e3c3c78885e106051e062e8809500660854053910922b1016611e80f300b20254019845f019e1e043bf877b100e029c13c84b68bfb219c2fe8ef1085e10c477b928b030639ca2fec8670bfa10c473c88670bfa10e4218843700ca46ec7958f37099e38b22fec8670bfa490c21792628bfb17f4934479b830639d22fecf1d2486016400280f110ce0fd42ca912d1e1a08f40a4800505be0bec7af85fd0e0a06fc7ae8f610f36202c25d911b10764522896c1db0e121c3c78a912d1e2521a643481bea53318042eb86a50c454a5e0ed8f4ea52b175c8b04e1b8aea49b2388c70b0e2237cc6f88e1b1be94a4e2c88536a5074a0c743528b9dee4a2c77a52919e721c5478d527d9c1a1fb440585370b2249f2947c45d228d4a3690b84b6a5171c5477752899c1a45d425a5287872e0d7a942c80b09794a0e7418e891c363a12940c5e107ad49fe35e8f42a4f714c428d89989ce739cc77a87090e1e3bfc8968efca4f315c423e486790ce019c92ec091249b023c89cc039021d3d168ba84b69de700cc89c4e1b8d723d0a433cf451bc249ec92e8de51bbe48dc6ed8ef31c1a1fb4405809101c20014433815724f237a2433cde5000a299c27284991bd218044338e1a9e8b48dc926927f000a48dc779927b030638343f6880b012203847a292798c5214ec3439278a4ff49ec92e92371cf149ee93d8ddf1bd6076c6f0527d8c3212ea93dd2370306499a93cc59109750f4e01f85db07a549de33c84989de714e477952758aae1682939c573219d45ee14882d49de70014779917b1bd249741ff8de4a4ab180c3134ef3800a48dc779818324a93bce779803f00d2023a938c373074d49be0f88e74a4db0dcc0be4f459cfa39cc2ca8f44a4d739f42718e869cf3060c73c5267a4ce39ca934c18324cd498e9318f4ea4cf39fc0ed8e74a4cb0a4c094526383b63c2a310c6a90c4148ce30192329e3b3c747908eef03b63c0a8fec0330be644e48fe83e0a4c3155c2cf521790161f92779cef300d2216490b8f2f081a3d3a92fc1831cf9471e2f09248a27700fc03491c6a24b449489d525d80d2216292dc6010931496601f92578bb648c292ace7d07fe39e2929c1831cfd49463858de2a49b060c7395245830639da2d3c5a722b143de87b8f1aa4873ce477881db1e0d))) (q (q (ReplayFast.packedGroup 6 0x3a3467f806100be33da67fce8d1a52017467f4e8d80a2014c02a8e8c9e4f177401e81b29df701040994ee380d6431a73fc7d1101e13726f4c11f053936566e8835e873f01b41cf428780da0a1a388c5e9009606ca08bc043036500ae02387108017045c8528de9001636547f9802b1cfe07947b24e7f8bba458273ec5e90096381a739c1c921ae482223bc4771ce301141e84e21884e0f426f6c5e900960f5a6f4cff3005637a485286a9216137a600581f31b293766105835e9ba318dc10542d1808e0b4441d4ccb859606d2619c5e9009648c227bc4f709e61582112c22506bd20de02488368847122c21147118bba175616481b4814f17548ac409585220c2202cc5db0866189a015d0ab0016365402c8117214a029c0158dd100860252015c117214a00ac0058d951fe607640f781e501ee3e948188f650a86012c0238ee320be39c4028814f01061dd4405908f0016365407b869308be12da203c605045710b431340a7814e41dc0058d950ee6417c207908e822f002c6ca81f31fe5015e30981c8805b17dc02a802d01f2015c1ef40a780163654201908e80b3002c6ca8059012b3d940f28ff280b3002c6ca8095206201647d281d91fe502560058d9503de3fca02cd0ab1fe6423c0058d95199604140f990a50bba39cc2a181b5009a01d40368ee3059241dc7108e71080600bc0a7840700af45cc041400b99963fcc3888dd92062002c01c8057085e10e485281e703b63d947d280670112042461982c30455015e00580391fe6023c034806700c63e940e781db1eca42942ee925b0c4d002e8478711001600fc21a917880173fcc6e880ff1bd23b8c82f83b30066117c6f68e7d1c42025402b800b00d2019c83b8fa507ee0162005cde91dc637447f99241011e39c401e81171eca0654108800b0ef2029a73ecde91dc6018c920808f1ce200f40a68e7f1ec937b63888ff307ea10bc21c9077214a017c34d85a69bd337443888ff3243e417c6f483f50872423c85280ff08be3bcc34d928c9bd33fcc8f2803d1cfa3d926eccff31bb2078c7b24dd99bb23fcc6658f2703ae3e926ecd0a503e23fca55fc8130a9520ee2f381b48e23332c84d8abf1eca00f438880691bb2429441d8fa523f637a430981c921ae3bea6f4cdd9214a2afc7b2803d213637a40da483b9bb220ec8524dd98e222afc7b2887b8bba10c430286269053030424047119052332c55f8f651e4e3e9401e85dd036a21ec7f98dd91c4204246f6871106ea2afc7b282c902f1376655f8f65007a37640c191e51dc53c9e01e80671ce53c662ee81b28e232afc7b2803d213606cc2ee85e70e22429277dc1b31bd3179c3884dd99bb221ec0428abf1eca00f47f98ccb087639cc2ee8fa5036a37a46f6c1d7206137a66ec905f157e3d9484d82c91bd1376621b88299052429255fcff31bda2afc21b8dd8957f426c43d8efb211e37b408481a3046a3fcc6e882111e4e2afc78c4f27807e10ac24892571fe6423c8558693214a1abc20b8ac29df73fcc77d8f199cfa3b8a77dce211bda00fc43d80e12136015c84785951df63c6492b90a49e33079c7f94efb9fe60fd4215843720ee46248524abf826a426c83b850b09ca0ffc55f4e838bb614326f6cded1dc6426c0ab887b211e060c71081091cff417c0d18ff31ba208d4240821108be28526f6ce7d1fe521ee43d8ff31cfa3d9401e8dec9cfb079c0e781e3214a3e942a190309bb3079c852422b845606ba414c829213521ee43d8dd91dc521ee031887b1ba239de01c80889bd3133c73846218c02188243dd09b1bd2388473b806301463fcc046803f007a417c7b28235042221ec07d89a69cef37a4710806301463fcc73b8e7d20ee10ac218905f214a423c240869b08be27c435781db050e3e9273ed09b1dc639dc1ec84e50a1639f441490a49cfb028c21b905f211e120422f89ec90533fcc0f881e7105139de07d8ff29ce7181c2ee8e07a41207240da90d7036537d62f481b49be70dc41d38355046d37be01f83d09bdb01940444deb807a06ba6f4c1831dc537962c5921a9bc710bc0474ddb80ce02226ecc1831c412fee044800f01bd21ee205908e90cf04248d7483ba13607540ef88299eca40c41d787118e1e42b2243c7610eb20e8c3a744818902154424345fd8cae1aba1cfc2570c1a4462143c2571e11095612a885b000909561cf85fd10ce0fd441d8de510f6376c02f87111bd2139412a8f2d1be620a43f791d709322fec033860d22ca482416f80091bb200ec0448175021d09561cf883b1bca21ec6ed87111bd213942fe8de302ba12646f180670c1a07246f0825503e237ac6f6828714f937b63548df48e23219c2fe839f10762fec21c8deb0e22378c7968df30e0637c487b8df49867459424c4711873e219c41d849908721c446f5487b873e20ec6f285fd00ce219c00287831be621ec6f484391bd630cc306920905ee4942619c83b093121ee3c18df307ea21ec6f585430e1a378a43dc7831be6138c2ca85fb00ce21ec30692091bc20bdc0f88de290f737bc347917f07b520ee2fe80670c260e7c43384311bd610bc6f480051866376c0ab81c910f619e46f0869b107629f243dcde902ae00142ca8f3510f629ea619c7eb1c0d20ee27381f1107637ca43dc4e71be61c5441dc7891bc51e6e2728e7687530e3c1d447078066) (ReplayFast.packedGroup 6 0xcc41488f3a97430dcc9938a650ade45e45378583268d2c8e38d91250e752c86861818692af1e14590857312ae497c53549578f0a2c842b9818912ae497c4f349579e5e02b4993857320a62b0c5c98b9f0c9615bc4ab8ba112b71d5491d4957973e0db44ab895b1e5e0dcc2b9817d008204ac1c685830e6221ac43890c10f7a426c39d8b510db60e3c5918331052204bc184830700e200a2591cb9f0d8e0db45918327268b069415b4b21a6922e645348ac106e606244f29327246a2e445ce858317360db4325856f0e6221ac438887321821ef43d6909b169e0e3c79f83a7268a2c829a4c1910afa06344ca8a1314d60dcc91a8a6f264e29942b38a6d268f192c1b683730e6221ac438887321821ef43d6909b14920e3c79f83a714724d1618686c9034a0adc158812b068e05e40518220a687028c99653418f9a1ea410d4b958c8a191c4f480bf17294cfe2c78794a67b01c40e241b18bc606c2123c1bb048d4cee2b891d0a1e343c415853398ae6474299bc57124794cd6322836d0d921cb443888730f7a1eb4999c279034a086c998c34705614cbe1b9932d825605e2995c5652653148c2cb5327817e43ea992c0a3263d4c8e295871aa643148c26c531f83fa09a410f531d834a0ac298dc64b0ade1cca98cc56f08dd4c5e224847ca62b205c26f845d0b2d083e1a3820f05614c4e1b2827b106a0d1486953118cf2036424d52ef84f64bba987c6c70e354c36260851709dd4c2e2c285a0a61316842d185850a714b261d087d721824b223b6c76d10c94c1e40984d8a5d3114497453058dda1bcc328c6550ca21722981c57f25914c061c0873aa5ff14f428452fd8c321a8a97dc57b21354be675981831c1521e626085170dc2136443c873aa5ef19d435852f58ae2167a979c6190d394bae05c92eaa5e307fc06c86830732097a977c32b07414bb6333873ca5d702bc01452e981a60282973c7d110264b9622a84d4a5c7178491852e18f9e21d296fd0df0e5d4b7614586cf257d4b6e2c1909aa0bf15b438d905f0e5d4b6632192d78742434439852d58ea2168a969c28b257f0dac95f52d18c1a071a967c57302f94b1e33b839904b601b412f525b81aa044238cc6e30e76449438c47858f0a4b1c92d8a56a58f4b1c929529b86f24a6a963c37924b61e1494d92c6a59b074c7b952cb87421f7443252c98dc21cea963ca57032629a2962c86b0fbd4b0e0c18246a583178c0da52bf85661ef495ec8710e5d4aee30c82830d454ae630c86c70ada12ac32192b790aa1caa95ac371075949f6255927ca5670dc488452b18d9a1c6a957c1bb05c94ab6095817ca5570a2c37181bb05ca1f1c43f909aa553186438c52a780da00a2879c66721e54a96321872aa54715ac3ef5291895621323c2d25b0f0a29ac1b8929114d206442be89951ed642e42b18a6514da129c32186c70a464a7c3955291a4b61e141b8917914de160c1c68a6b21723cbc53280bd132a29b42b7864324c621ac860873d2136198c3338a49144e0e3c6d281ff04b618a4176835f0c320a0c6334785a4b61e144ca819114d2414e2b9925e8f0b496c82987570b4629b41b88757075a0e3c524851121b248d45378583061a1b1c3c2505386e248d4537858314d242e47b580bd14ca158c0bc8a6d1bce4a441d3830d0a7a1b1c291878514923cfc36a8a391b96414c3ef845f253f21d440b85968f0b29bc3c2912d21354a461b8923514de0d541c78237149218f4941d09b0d8e49ae43e886d22b5496e0c5818d06f249ac92d929125063dac05e856302f22e6c91a8b9d0b064a7c1d3838f169e4a7618e929ca53f48d45ce812b25464a7c5a752a3861a2e6c79f8b210daa14f4367836b0fbe14ac4388fe30f7a1da415b92a183ce1c7a94fc583061a2e6c94ec6e321361b1c295912ca52342e494852938ada1f7a948d29125062e42948d29125064a4a94dc5731ed54a4e39a8f6b017a15342a8817917364a4c3ac853d0d8e14ac917909ea5272e642c1838d074e36941aa838f15f608dc1188b4f0cce011c2f181370e7a196444186310f2e061c065810b011e01a424f5291a5064a445cc525ba4b615cc5b75291a5062e747b583930ac60e9c5cd830d0c861b1c295928b8e564a1643887690c321c7a941c0bd1e5d49f632190f3a1e61cf2935c189031a279488980b306f215cc0be80410316274c8bc89eb24be279c93586630cce26d48d081ff0722037444b808b023a047c097835f0daa45dc937cbdd02a63092935d17913d6160c1c690b913c21cf44f4887d0ade190c934c86d24c71b1c395525f8eae474292dc3791ed6494c52b818913a5494e0c7818b132949468e1821aa48b43c4159524390fa21b43ef523385b648061ac8232a3c70d54119517987261d541d651738ada4596363872ea29343ac397512d8e3644963b4887ea237204c26a510987220eb287bc39104bd431e26084eaa16304ac856c57324d942ae374873aa14b04ec173509b870e1b8c39d508f9eb247346e650778c0e071a82fc76910e140c640f88828fab1f5443a4ff390e21da438f4fa590e6200c2354f6b817a05fa7b2c2311eb7080c32c4f55809244c27a2c5df0da616fc32c4f3f871e0cc485f4f3d808e06ba79dc38d030e1cec09a86db06113cde2ee81b09e5f15cc87c4e8d836206bc2d6800d039133fe2b9817e99ef)) (q (ReplayFast.packedGroup 6 0x73c002492d8c2601d473e464f8c9e194c2e448cb8a7a142a464c20504bd20de1dd83bf08f91b5e2dc85ad0dad1e162f288372462088e0628180843b088c1a0821c8c5f162c901849e8c13411c6bb83fd20c911be1fb840f1a950a3e14787850316284c1b292530c124d1c5b7857308de3d2c0be80a3017e29b41a5834f06ee29943258a390d9e4c6c43987ad2562289c989932922a911be23784e10c124d1c5b785730a724512237c28f03161e14509836511962324929837f0c124d1c5b7857314ce29b4363917310d621c443b90c10f7a1f742379155247a29bc4f48663098624b43178029015a433a496c0b7124f00ec089462f825604bc44b8a388987035c1f8849888df0d9497742c186ee028c67f428f8c124d1c5b78a570312274c14782c0878f15b4367873322d24d22160cb6b017e33fc1bb8b1716e63d2c095836114ae1b242b6852b22e621c440984df0786447a147c609268e2dbc2b991d10c120b045ba8583071a1c8c52b8189124e24ac3c28ab1268e2dbc2b9892d0d0e2dcc1b6856f0c9611bc435887110e621dc86087bd10261eb484d873b13d21b8436e86df16da16142cf85110d8e278c577817d0256136426f854909860f1c7d284bb10121c0431787d3044206941474aef86ee2c5c096889693c7028c67f8f4b06ee04ac44b8b16925b1824160875a92530cec184474589ee125a160c4530582182452b818913a624b4494878515624d1c5b785730e8a1d445b9865d22aa0db42b7864b08de21c443988130f5a278c1bb8cff02fa028c05680b7025604bc36393490a564c7c0148b6d21322bbc06a8e1f03063b8427f876693c72dcc2b7846f10e61eb443887bd0c960db458b86c913c51d16304934726722dba160c6d50c121e149a38b6f0ae6295c0c489d306ee05f467f80ad058202fc5b58929125a02dc097802916e6295c2b5812b0d8a2ac41b6931b10d621c4860881326922db42c2930901ae0fc424b84990abe113c33189e916ea1a0c3a28dd8a693130428c84d89f4b15bc7d2931a96430e345905347831a064c52b4b6f96de062c5345333869e4ca2958c36504ca4ac298ad2e3223920162b3880526290986341825d84c20d5412e532981b219e412f53078a464bce2b3929f08dd4b2613192b183fa087a8c8c6772321474e2b991d2a4771cec8928321256147ce370930ca3230e643a651798b064b22879c6cd0e3d430e363872ca11f02fc0bd4f3b8c22071a5cdc5690fbd2e5e2be836d0ad2426c5cac6c7229120f60fe826710792e46263812895fb0da413c8afc96a7162c1f886d895fb06941114afb86da160c84d8ac590fa21b48b94ac180da071255ec36d22e52a9e8fd849895333b6c0c18e1c94934c1c43849eb8cce27a61c685830e7927962c3921a93c70c9499949e18f7a0ac24abc7bd112f0da40d28325056d028622880a08d3b028c10c46218bc606ca304c78512ae29240c6818913ca3cbc3048b9b264e2e5455e8643158918263c28957149206240c689e51e5e0dcc2b9817d0082028c4f58583071a18244d38621016a27a41b6917310d621cc3c890c10f5a1cf439d931f0cc61b844da8587089245144f1849b092a032c06e84f7030e022c44b86c702a604bc36a8bdc8c43269c02089e12356032404d89e90b060e341b6856f0e6221ac860873d0cc6161c24d460986e61e144ab8a49031206344f58583071a1a1c993865d158214443048391074e2bec310873d10fe22043b4876b0c320c3434e871d0e3e1b8c5538f3f04f22b143648a988c431a1c32e86210d0e197457e4afb8d0e21ac860873d15f62bf67eb86910c52420a57dc6870c431a4c34786291fcd182656085110f0a255c5248189031a27941b989eb0ae63cbc0be93270256028c304866715222bf457c836d0ade1cc4438887310261da440186c709b21524235868f065e1c7a304c78512ae29240c4818d13ca0dcc4f585731e5e05f499391d10d0e197402080a30b060e3439e887d10da2bec73c8609065e188480c46098e6a1a1c1d186090d0a1ca45a7c35f0576047c09946098d0e197430686010c12002c3718aa7066218647f38f9f039e423a5a6c5b923e5188634383a71f6a1a6c81586010c4216bc8c84afb92ae1e1499386870cba422c343865d1fde1a6c31490a0954f2d4c5538b4d06da2b1e2b7873095831e144ab8a49031206348ce89e593d62b044f293271722191c2c1838d06e62b1c8848afb04d2199c39e88810ed64bca563c7350d0e1d624f5cb4f13d62e7456089e50c8e4c9c5c849eb93d62b1c9938647172d2e6e5ca89a6969f2d3c2b98b9b12b627aa5cdc3730d0e4c9c32e8b9a973b15cc4ad4b9ba2f22b1c343862904f218647f34b4f86e61a1c4f29327169e05e45cd865d0a7a14ac36390990daa0b341979020969f4c9c5c88b9d15820dcc0518b9b07260db42b7873110d621cc3e187ad263e2bec1d387670d06036418686db04c206e417c8b4f070a04dc1754a499426292453481910afa26549938a650c8e129c2b38a6d06da1cc443a8de9902e4ca25d0c26921e529265098a6d1e5e028c1b9857302fa0db43228ba1132a09f48b988730f5a4c7c41a8a2703f60e445248a6f0e4a1d542c4835f07561d2c15d82f10d7e37a2524c3910b0609f4322836d10d621cc3c890c10f5a1dac84d82231492069495d8a3901e2) (q (ReplayFast.packedGroup 6 0x15d41bb8222a8f31ae431586d0a8ef297428f8b7ea14b1b9c8525475a06213aa9d9c4c70ac14dde0dc93768cc30ddc2ba88250cc24ecc9b8496392c6259c0145473a8de045c169547190d645caa37c2d30bce0b5aa36c37702620b640218178a8d7152426a546986da087c8e18732a8cf0b542f193bca8cb13542a48464a8c7112c1af47c380d60512121c38321821f0c12187cca8a70e4ca2954618e461c845e1545f88ba029a125c38b0cce092aa2ec6170d45516e37384c10a2e04f4277545987261d32a2bc1eb1ee551566938d0f03d634baa29c7530e9951462a2881109b1506e300941aa8871b8c17452cda8863c349668d3ea887510c0f081ed1dd9513e9688f7aa89b018c0338258a8970cac1978a5ca8931b8c38d5447845e0602a22cd471ef6074c78b542d86ea0ae4a1654439a220754692544187ae37b40228230a87f0c6c1978a4ea87b09b41418b0aa87707bc0f981d91efd50e61f38498a7734ee42e454378892505aa1ac55326e12d6e3708b5aa8671a0c3b38611089935a61fd8d689b1f34d46a381db1b1d50c61488304a85f12ac235542d844e0d7aa15c3750262030c0bc4dfd811239dc01d81789b3345a43954cdf99be366407c8dfca853509c5e681f117ad509e5e58c5d03ea319aa12ccdf19ae039c69d542380ca0512a10cc5d188a07745e5541fa2c25076311941b8c061d3aa0cd141235e08daa0bc3e50b161252a0ac0390115504e36882daa7d7162c9f54bfb80c62feaa08c6030df5503e30b86a09db30e2c98142bf857e0d7a0acd0291db205646c3540d8f8e0ba2900c1ab24011e36408878ca817019c90454099a8e4e347bd53358caa4cd2a03c13705cd501633a86b2a80704d418554018b160e5c37a93f0a7ef4b449fb53ff8ade1184398462f80e218ba9fec0c727f715d492453f99e760f540e280710a154fde1ea8ac109314f8e9f18b60a7eb0d9c39753f38dea1d3a9f8c6750e9d4fbe36d93668487090c39c53ed8cae08d29f5d3af0a0d4fa6227867b0c754f9e1f2843ca7cb1b6c3b3474d8cea1d329f1c1bb16194f861f28498a7bf12941e28468a7bb06849db53db838643ba9ecc46320014f5e394820306bd4ed606393b48e9b163c3a64243868e090c172484981ba212286ac29321a9417e363852b20bd088e0988222a7ab1f2c43b53d3a1ca17229e8d1af001a46aa9e7c6d105a94f3603881c8a7971b4416b53c9825e04c401453c7865a0c5c52753c58bce1b42958c0a325614f0e09e8a7a893f0efc24f53c1949e04e45ad53bf852a1b0a9dec2d505ae011c0d9497792ee25ec2e453bb8c8a2b2a9dcc44f0c754ede1498028a6471b1c99153b58aea06029bfc6f326fd4ece0978028a76312fc27753af8ab61252226c25b274e097a225c44b089a082a89ec60f0dfd1406392913d0ac2183c35e85010dfd4eb60be93a502fd081e872820706bd4eae0218f18a75301b43c453a780da48229d2c04101914e8e1bb93a182fe05f402091aaa60b19d42c78397260a1d3a9cfc29506bd4e762d885ad0dfd4e6e1af90e50406172273ec3bf1cf94e1e1ba9386a73306ac11a5397811210fa9cac04507ad4e4e35e85c8a72306ec7bd538f9a823dd49c6c06703894e2e04e820aa71306a411a538784664e1615c835ea7070dd42ba80c703024e061648234a6ff1bb42e448558c8612ac42a8ac6a6fb156c23e4ac78c862b1a9bdc1ff21794de638881b3007a11129bbc66304914dd61f48498a6e719b433885c8a6e30ddc0be536f8b16126a99ac375035607fc119466f8cde19cc2e44ba187162e8238cc3870e311c1e1fb8706a13303cc84c53218aca4c82107c369041d4a0e2bd9282a3fb10048fe4661801e19823c2c5e50f094bb61c592eca38f11248e350db8af2436a977c05525dd0f1e1b583c68f0303943c0520b864a4cd2016c40300591d8e296920a833306643b153678b064d9a855c387215516762c3859ca6db15c492440a7806e029a9b5c06523754c6e1b6931a9ed70de47b550d386ce434a671c5e519c50f4e21b83d290c701d443141b7809606da998d33104314da611c91e904614d9e1c6873aa15715fc8554785879e15d43c251c7a38e11fa9b2c761221d4d8e1ba80bd21ae154c0c0536197e215822cec5710b394d7e3ab85a0a1b7144c86d52a784b6097c04b92a6a4030dd490082d4a6bb0d9c8b94df79bee126a6ffc04925c537e62ba817e9bef46bc037849485d70e6433b874885d30bac1a182e899c701241eb4cdd99ba338c0f981e11bed338e6ff81d91bf1337666e8cdf03b6338a2e7d1030b9d4d6e03580dea6b3030432c5357881a0a3a9aac109092d14ee28785a10a75462e00e918aa6a71784022847907ad173e2e79158a68f010c9a3521d8bae48729a8c0730a094d3e3b88622a69b186c147534b8bc20f3a9a3c5e3045e06ca989c18d031624f2665c5e719954c2620a828ea5df0ff41ef525387fa0a3a901c0cb092d4626201828ea2ab106c147405780ea015a84cc40123113e969468ef29cfb0ef424a43c7825a0f1a6ecc0d90219352e34984b696eb181c3114b6f8da62db62df865e96d718c48c14b17835208c2577c3f7051d2ac62db865e94db1fc41f14a6788320a3a51cd28d22b11e062318780944f211c891915894270bdc8ed49e389f60c220e5c19d0395127e1de849e93a7) (ReplayFast.packedGroup 6 0x163c39290e50e9e408c1bb80d901ae034c73e8a9127924dc40bc854f0aa202dc89e8495005207e493250238ea61ae2548c3770b7e4e2c9cf452f952214bc5054f7d9f623df411f9022a27b505c89e84948de70e0c95741ada8de4f2c2c78675093e0e5c3a781ad0de61bb41bb872521ca0a441af8753294204bca12950526fe082aa82d46f0b1e19d4227849aa9434f2c2c78675093e0e5c3a786f30dda0ddc39290e505220d7c16b82f904ba52849eb937f8ca24dfc0d58235017a1ae29e5c4512795528610585af282551be1bb8725072e0a441af809d035a43943a9946f025e5414a5086b92a1302f408955058cea163c0318e7d005151be1bb8725072e0a441af809d0cea163c3a786ed21ca0b5ca3782fb2a0a1ae62c89195031a1ae2a82c6750b1e02f406b8e7d29f30604014854f025152860d686750b1e0e5c3a786ed06ee1c94872829106be1d4ca37812f29420364a128591232a52ee0c6888aa94319d42c783970e9e1bb41bb872505220d7c87281ad28de04bc04e820b0b8200a403790b2a8df0a441bb82d705f6504c2d985af27165094094854f26e1504e0d99412835b04c40d693cb0aa24dc29e5c6750b1e126a0d6c0150cea163c1cb874f0de61bb41bb872521ca06b432881a9018608d20d6c3770262088c0d691e102f11ae60c98992835b0ddc33a858f072e1d3c14881310dda005437987250d72081c0d682db112a17643c546b9801a003c06f80b702250b5e16b86b92795268e135827513454f2ea3793ca934b09b413189a4a9132844530931914b151862c0813d030d5176251945ca2f30e048bc47a98f524c7a150c37d0b061c8c13d836303fa4bb443e88850f56501c3ee94a105420e829a0c00f02650c3ea7c830ea557098ca30527da9121f7a187c373061e2ce459e910915ce52ec93e8b12861f0dcc38c830f1782280c8848b0f0712542ca868b0f16c60a2c1378add034a0da40fe92aa861f0dcc38c950b2682543495989cf070e0c3c4dd5341a6820dcca829327221253eca8481a515962a5456d95038b06540aa87c373061a0eaaa82c7192a094d0639183730e3227fc9939109071a2c2ca858b5f05164d04a86c0bd02f2442c1aa8231258308dc02392c0a683539c56c836904c607f45d49340aa170dcca5d5509975219747b3546183fa092293ec26f0cce49f2187c583061d4aaea308bc30c8a4d02187c30f2555541e38881b1239a1202a5dc38f07591ea6a5d87a8aa0b28044e1920b135946de8b08601236d540e1b59501a5da43ac56354ffa1d61cc238cc719232953f61459406a9f7473479e81788e331c64a7cc39322154f0636a94f31ff536566ca93c0a9ef185c14754f58bce1b4aa79c6c70d9a2ceaa27c7e905f94f0ea69944f0b911f0ea6487c29b2b04dc9e14cd9803e0a5c6ca42ff8d2a3f72091c2ff024503ee8a98cdb01f634ea07ac0f501fa040c66c40f59b6a03d46a654f187264ad2a77c03d0111532600f801901bd4e4e44d93930ac1513e8c5802301bd048e091943d8d7e0a72962c135030d1c6638c8189150d49f67fc81bb289d090e12192c4a34f532498c47198e324652868d0d122b91c66a79871925664694a78943d0cce0e2c85c91a7031229ca892d1250e39469e2c1927c8e3346948d394f301260c34a7a94ef03121c62a7ac3312416062451f54f383122a12a78c189145953be0c48a4ea9db0d4ca3953b586f24ed2a75c61910a953a60f08f7aa9cf069456c54e5848a3deaa71c64521a553861b38730a9bf01148d5424386d6090aa6ec4c50ac1536ea4d9414a2c7183c8b154d9825a4d22a45c385071a2d8aa03c1fd06d21eda9ddc28b0622501a399c36b0e6543d687a863113c12ea69dd8ba915b6191c5df53bba916190c9dd548ba9162b62a6bc1250ac153562f18658a9a7008400d80dea9a31b9c28b871aa99f0c4417354cd90e24532a65c58f0b924dfc33f874ea99343ac96d47bf8a9a1efaa63c39521dd1b0e26486c2a98b1c9c14d835ea9871b3c2b6812d257d53063ac92b284870a2c12149e18b5a1a12121c7230dc6090a1a4c9e1069152fe43e9302a7e70e5c9f954bd8c0a1722a5dd0c125d90866151821899bf094c66f54b98bc652caa5bc0430bba06d2a5ac1ed1f6552ce01e81b4a96343ac98154af8bb2188c2dc86d2a95b181c9d342b38db614220a8c28b10fa21fc3dd87c70ed20acc17381510e3552ae79d92d10e9d37d692192da8097012c6fa54a9a9522c4c18f8b46a9530c3c18a8b1aa94f004400c8088907708dc1198043107552962ab847ea947010c02082d296b7528c5ad8b62a9471b8c3738bb6a9430d9410d549f8dc644b2a4ec365043d526e00b800d01915266a3f803d05a5029e1fa80a6a92f14ac2938a68a92b0db4a46c619291a45ca38cca871506160c30c86c70e31524e32584a5078a524623487d52631523e33c921aa91b14ac3638ff2a917192c5d354898a8213ba553caa704b921962df85b70dfd1f2e3e58864a90f184437f5485833e067412d542590925092a41d1c30e5952062c6874e9b533ed478182171b5151fe169946f0365484639492108cfb19f434085c8a8fb175c31185b70cb551ee1ac825ea84b097446481c100514e7e393939e85b3010402182d89ba318349044dab8aa211449d64cdf813a3742071d42519be038c0768daa8447))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c9669141244b0014695c1cf03ca34aa8a0c1072a2227a443e881109ad43b62c882cd232e51e49b8843f0a9e14f42828f8b8ec63d3a64ac2871ee5232e0cd951e8f871f0c08086a92a1a3cfc1cf8f728f87040466f866d0ce2124424686790d4e06b4a86836f07460cc43e18f8b273e4f0c87685910aea54540be83cb057614f4465835f0ec6328c5ea918919293e2e9e88f8a9f8337b421f4f8ba74605e42a992249a5b4b341618c6717960784622447588ea509a4dbc5590abe12524dac36f231917f61ac8291089914be68c951a8a5b0794002449f882a411223dc52f0a5a127c13189b488eb50a40f781f318f5040623d837508ea04048a080dd0bfa195c22480df28324f2c037919e844b0dd415c82c926e205e42a98224820311d48a0806b00de040428893eb0ec504068a0806f233e11d400683d100da01ac06e847b2a1a06b49d381010d56164429e8d2c82030dd49d383a706a63cfc2c886af2a2614f43138603051e142c7e08101136e12847c553a78b2214f41478fc11a320b249b8514188f6543479f83752282036c1c890ef290a47ec9d3919f0b7646be9e4817ca28311ec8a0950d1e7e0dd423a8591283246bc3558ac10462148c7b983a3285a14f45ea943118c93e2e7e08f8b03b235d2a90c3c10b8a16ec37d850eaa3b547482783fd20d9547e0cf82329ad70fec6b5551d8812105481d551b9f6234f40f48f0aa9f3178c32f42d985b246aa7cdc37727924f74a7c4f739f363dca9d7d3af0a1d34b66968f72a03f407c0f781f11b05407e6a781f3203d50de44d93c888f711ec2c88475035a0ddca8c8223089215d49e5817f0d5e4d1c3ae8f3f286e0e9aa8cc3770eba0e9c1a987710d5e47c4a335517a6961aba8f8c5df23e2197a3b8d5130c4e1dc49de55138bb2177416a4dab9b5634b6696943183b207cc7ca4d2d9a5a076c6c14dab9a7a3f7c0f08f708a5f09b413b852e88f711ec2c5950d06de50c424a84491b5550c623d950d06620e8c23a951307de148c8fd85910a7a50c435793471e9d50c68fd86270bba2db2a09ccd707a111eea8684750ec60e8c1b785910a7a11ec8cf817f26e2025c16482bb02624eb422484950ab20d7c3f48f4f27971aac92b847c88f70ef4245848f00de21641f995130d5e16f42d68ab1012e11ec9a393c904464f74a0945258a4a144c52d53b78dce3b5a940c38f07220f5223ac475279650c49db843f0d5e17f494053b78c3e187435586152a1a50c49e58475233e06b42c893fd07ae10f428885370b16505c73e90b30ab64dc479f93b706f60e443e1850f0db60644a88857b0e7621fc3b4818d133e1b1c38b53b786ea0e9c9db830d059a4efc36d81912a2244949b35511831a2682a86c1ad0b221d72a1bc39115825092a18d3cb08ea467c2c883772862110c0bf91ab286e14daa18c377279611d48cf85910c3a3c640bf91ab0892505c29b85230d723cfc9d38b6ca79711d48cf813126e1454e29194311e9d335e1bb8131008a05e207dc0fb22a603f40838cd69f3750ec7cd81db03e2349a7cdd43b1a5e075c6a84b6d9a324f2a51cc5b116d911e622e85d1147111d62c891ed2a220ddc7cd86af088a11d42f083d708f205fa7cdd51100de06b42c886ab0eba54347cd8df31b4a46ba7cdcf3f23f601bc1d1951721de46ba080c107020235d268ccf9b1a5a073c68c4f9b83ca076477a49b793ea272c4f689b70dd206ec7cd550d89161dcca8a8f3f23f6148c78c950caa2f0e8ca8955158aea11f2a89c37700de0ef40bc817f0576154c1af90e5013a4f22a88c59123da088c0988377035a1644291875d1e7e50ac0bc91fb008654369e5950d000a07946ba550d820e06344d0899f1316265c4c895058c964a0a05dc0bb005152862da85c30cbd2ac62d68ab0a9131bc43b340df801e003406f539b86ea4e6aa09c2db2286504a9ecd3d9203151be67182d4a4670dd49195229a45212529cac03b05b54e16089939508790236034803d01190b0e1619384a50f1c941489286a8ab4e7488254318e2253bc2225425a84a51bca1881d503da5152a37d42503ea077ca2a54319a2607847775425a84a50c40e881e928a950c67bf81d31aa150967908ef703ba346a7a7cf4f284a07540f68d2ca84b34640f08ef49e9f3d3c6c181d31f294f3e2f286d09ee74f3c7b68f7303ea34929e7d3cf1a7e077c69b53cf83c207747d953cb9ee234f40e98f0aa76f1724a4293c2a04737b416d4a8f80d601b4a1849a786ca0d9c48149a389424bca24fc52d134d09fe13f89a283f315a42b38b7c835b07e433a90230ea606b424f49b386ee269687293b706bd127e19c858f093611442a88499093e0ddc93289b3030202f44d249b3a79201a408849a586ee163c0c09473016e0d4c14982950e9e00a430784c30dfd268e4d28a8f04ee26ca13fc27f13454dfe2dc85ad0da14abe1f483f10ec549960cd81a124c944f632b93fc83f31d4c0fc86b928560ddc33a858f017a035c0698e7d02f204bc9e4918f033608c20fcc1ad06ee1d4c33a858f03f20d4c1bd9023227a37e605f8df8a4cb171c2da93cea27b39f406980d706ee44f49e4819b0b8e16d4368833905a93f4e0c688c29f833f4c69e840f1f8144f673e80d301ae032c1bb937102f2153c05b81930afa06344619489005221ac0948791258907e60d683770cea) (ReplayFast.packedGroup 6 0x16ae0cb86b705c216ac0dfc7a1037d4e9e9d793a717ae0fd49e1c069277300f404753af8336177492353a7881e32924f1d1fb13c6218a15dc7290e4e0ef415d53a38e4e4f129c2c7270e4a184437c536f8e4e1c9495753318d362f4a957c60f09f61be2953cc8d0e1e3212940c727059653d2590d3670b062c82932c4ff0df1491e3948727077a52f291dc7290abe15642a98c8f190248ce1de9162a4531c9c368522588c64562900c3f518652bb657486e115d947a63938725282146a62f4850ca30f32b43858c76a2a7454c200840d1901454e64983fb1905452e2cf91a8a2831ca4393819b077617a42e44bfd83b62ff2876d0ed140a192c4f850ed8c8e19144f94e6786e605e267ac3f708ba17441ef800122b105a6032924082cb05946c3816919e905960b881651ccd426605f8480a03f018c0454fd38bfe461a513c4630066289c4194f8d9a9e055c67d4f8ba9ce2ce27a7c067039117ae1b785eb0755385604983930eb120ae43093f488b7148c363856f0e4213042bc932b105620b4408886d09aa1cac22d87d09b571dac4184d8384f60e823a4c3990e9135fe1c6930294934a4c3678a489abf01b489a4d3d871a061a278c6e109e10af615e8498992b50b42a98c9481df03bca864d198b02516a548c05b213121e61c294608d8717645ba429b85361b0a3e1d485254d1d161b493308c77162c3a245a78afe21e2247c3f70b4d0a5603591ba84130e0491d40ef852a03bc9938f3f0746044c0889509015a02dc06c80d704121aa473c84910586123c21f83bb232e0f5c2da8cda891f1644a09853d0f850b0e1649435058508260899509015a02dc08880d70c7603645488ac106ee164435793ab0412123c30f93850da20ef42918cdb21ca3464632448f891e16d42de8626891f123c2a6919f1cfa18148ef8cda891f0ddc9b891af091e33762d98626841314dc8f6853d0b1608244db90b30c3e39f49e9463ba68e52848f8863b19b70ddc9e493dd05b533560f381cf1f192db61dd83bd087d08262c58e7d0b6e1814104820b136e476c4d2429581de542414a44938bb2480214ac29501de06b42c881130222035c06984930eba0ddc1d3926506a60d5ca398177286d01ce27e80728ec7162c9144295852a543231dc5b30b82197a247c5bb0b7a4f2214ac0ef06de335406b80d3052a18ec1de848b091e044c1d38353294651fca3385df229652849e4463b852a1aac0778cdd035a1644221811323d2546422484950b161d8c31d47719abe10346c1429581de0a541de8cd501a6035c1b78d3d24ca4f2214ac0ef0d5e335406b80d919ba467c14a9317226a1c442918b6c852b1abc1b78cdd0ee2187430f843d07761c4414a8cda8ee31abc1b783a706a61dc26b5c36d0e5d34f61b7811329da0e9a66ec1ad0b2233743ae4ce783263f4a66ec59123da0dbc0778cd501a6035c0d68591233e33741d38f3f06a651cc29b91150b164994a9091ae99bb044c0774cd783e207bc0f18d1a99ab044407742259a76074c7b742098b16181430193ae8203489496640ef835a16443ae82250ce219e43548209020206b42c880ef23da491c29b40ef8cc6164466a830d0662071c8f6853d0a6e47bc21f858b26e20eec6f68cd7092e0f5c22885b5279201dc09a8cdd259a03bca8889e910fe1f1c0c6898d132208f4a214cd58b22335266dd46f05a533561bb83a723da14f48f7843f26e237b467185ea8aab040c0788ce681d335fc0748e14844b0824080859123da1262075c8630931039607180eb01ca03cc66d4209844a1ae479f89b504121aa433881c71ee5082611282090a4634f2104c20906ea089435c83a706a6040423d95130c0a155431345578ab2157c24d422582020894104942b2172155c1e8847b0aae1f0e291863b8f860a3a2abc44308f71aa424c4225841206b42c8875d044a1aa423d422586620e8c8fd82250a463d3a23dc209285642e4080855507a20ef41ba86ab0c0a11ec3df88cb016646bc03a92af274d15561de90b928560dd41f487bf02fe4dc405993c90b6a232c1eb86ab088914be2c5850688f708d40d58626858f041407f8cd480e701cc1f942bb8c26172214ac1a10529082629182bb0d52082215dc523057508261048d3c8577082415d8d3c857b4dbc1f942bb82021efc24c82090d720dbc1d3928126e205fc0208f190a5d0a561ac82952771082610486790d52543419892d10a4636aa104c1010932040410486ab0f7e54341988aa723f60aec9b882c91e9e11ec96642bb87d2454a104c20902021abc3df950d066247ec3b982bb0b161d8c9d342bb86de1efc24d937105761552104c209059a0af42a69370857b082415e82c7020206b42c8849b0eba1556228844f0abe0e8c198835f154e082a104c6af0852187c080943907ca0ef40d685911ad615542a685570ab211f43ae836f07460cc487286fd277e17249d682090c7535ae1f483bd035a164424d85510abe11443ae836f074643948d74d3da03e3f7c69e81f51f6132561ba82c9288d1f0ea8e8d5f1ad6360a336c5ad07e517ae1a9834b05a90e7e00f8011019104063e181010cda19c433c86a90d4e06b4a868c9527fa15941ba849309221234331859107460cc4112942b073e08cc11a835d21da48cc09581770ac212fc8a08de70a7a17ac9e184c51f154506221843f0a22)) (q (ReplayFast.packedGroup 6 0x32621f5c3eb019e325c630848f285a26da247c1db18950fae0cd848f07d6183c5ec85e305764f12326c1db1791183e32683bd27a21c9c0cd93a30d121c3c3848cc9199e50641d7860f0ca11a261de87290abe15642a9819b196632dc2f1870322c632e2326c7a10d110fae24783bd01ce4f443d0872906ba1c9c1ab819b197e321c5eb93470bc62fcc15d85c918ce117c628860b1982096c11f8af9085e0fac6588aff0a3228a2247c3bd0f421ca4393819b091e19343858c871982182c2e485e719861a242668cb08e171e843858c8b0d12066c3938729077a182c2e485e7254d1c2e01e870b0eff01a46f1470b83361c2c15d85e70efe31b4666828703360aec2f38c0703e2060c63e87eb18491dfe385877f099a32d23bfc03d0f42157c2ac85530aba0a1c26984cd18263194600878126c21dfc164942723991dfe63281f118f11c2e01e83bd0e521c9c0cd870b0c1617242f3877f18ae1e243878c4e8f13315c034842f2482134c606477f80d2076c636870f1bc63192385cc5503b631aa344c42f051d193624783bd0e521c9c0cd8bd717b6182c2e485e717ba1736381870f17be4dbc5ea448f891e2f2c073848f179e11745eb868b0cc618f49e8835d06ae19343578b03108e096c23a806f0f124a049e58bde891f039c34586630c7a4f443d0803d00d21c2c2e686890d5e1dfc22e8a27172610bc423879d091e2fc42f3870f17ed211e331835d06ae097c02b8b0304822ff23bfc0690d16198c1ae83570efe1e7412f805703b631223cec10901111dfe31e835d06a208dc5f68461042a2b32344c0e727a21e8434485e70d16198c31e8c5f0d5e31b422e8b93085e1334632468981ce1a2c331863d077a4f443d087290e4e066c2e48c5f0d5e11741f38b92891f033c0cd848f007a06cc1068559077a066c2a987290abe458c2e6806901ce1174344884722463bcc9478bf9006a1c249148be5085e4902385c0e70d1618f4643845d18ce321c33193d10f421abc5c9842f19621c2c2f384cd19851c2e3d093d11726198c1ab819b05764de462890ef047e2c0a0cbc5ed0c02180c3038c9b193e312c31686b7032e1d92383c61508e9193611d823f00ae2f222d4c1f318c1123e385923a81cf033c64993af194a039c0678c93275e32941de87290abe15642a9819b0bce458c9409186875f1ca4a7c40e799561c0c3878cad26de328a067c0cf01ce03ce65280f31956318c0f981f103b62f4c63b8c4d1e5a45b2079cc6303e607c45e983af18ed039e1ec89b7019e17748b086a9195d033e63993d10f421ca4393819b2886039c2ee86012316172400a8f1901e645841ae83510d0e1aa411b848f08ba31c40678c09050e4abc07e8be0891f31a48d9828718a607645ec80fd821239da079c7290d4a1962073cc7301ce117422f80f3197e4d1c5f940f3a88631cc073845f1f49039ea218c7327a20f643d080e7283203cc65f8c8f18ce032c34c8b93087e018ca778109198e30545f940f3a7a2039ca0c944318e60f643d08c8f050e2ffc77987e10fca455c40580fd1c1a12dc34a8c5281cf510c07380f3268e2fcc3838bff17c503ce0738687288631cc3d09171197e319c5f980cf18060a1c62881d9190a2f5a067c5d100b603cc25b848f1012201c001879d2206455c3bf8cf5019e16a4131864ca2e3510c0738fa587b2157c2ac849717ff0a1c5ff8fa5188a07cc6428bc89f4b07840ed8bcb190b018ca1a4bff97d6076c5f4470787b2157c2ac920281cf510c6398707190a1ad434380e70f421c9c6348c6717fe174491282870fc231148ab81e103be3f4c5e58c5d09c20ebc7a19170990b1c1c639868701ce510c9e887a101fe1ad47d28c1581460d741a882370e4e1c9465f8c030ba2489410a82870fc22b3c62891571fa613843708f4319891c1ea2186a70bc6510ca1b8c5b0e0e0784642470798b631c40ed8bd703b6075c63d83af0baa330c9fa8c1481cf016c073870697fb300c5fe8bfea86f0f64a16c55f0ab250b2a0cc72929a931ce9e883d90e5231cc64385dd286e50646445437a86e510e1ec89b6a86f46cc31e8c73190e1774394835d0e4e0d440cd86010b9200540d9823718e6321c2ee87270e5218041438c492316317c0ec8bcf286b0424a7751b387b2323e2af91b298e7317c0f881f303b631cc5e78c4900ce1e24647543180b6213aa16c287092d323e3858c8ea85318044db5183a30626daa13c133017a529a912c0332449506632c86a5136d4d262608abf26915046387871518f94ff60c8899ea7eb134c64353eb83e631129eec7270e4a184417c86faa7a7529c09945d5808e1752914c703245232da957cc5b03b231c2641c28f0f430fd495793d304721e849ee840307fa320a9eecbd307ee2f3a3d0d2af07ea4f4c11c87a117a232042078c92a7a70fd461993d18abe154c23f934708f94f0e392875893b31ae48ca899b03162762957d2af00c615643d0855f092d4ee664b8c8707ee3292957c3f527711e861fa87a127864f428d4d3af2352321a900d3af033617a415d8c8d98a232160ec8c668f4332149d787a12402321a642c7a107ea107461987270e4a321438592af191d1c2e385870318e64a0464646898c5a1a2432653d18f4248045e753cb8e062f729e2cbc903b62f2a9d3cc6503b6313a3d0d3a7081a10541fa93c317a5) (ReplayFast.packedGroup 6 0x5de5e8893d121e05dc4bf86c711b614ac2b688a50ea6260c1fc886b10e243043de881309b2151484d89231e7e245c58188fe82ef16cc2e286810da205da340c8a50eb21c9491c417797a224f41b9890f1bf21a042e085b30cb200540138023003a258c4bf83f907761b1c737905d02ee373c22f908c914b229446d8bd1127a0dcc2dd8027003a17141d69235071e260c37d8923028a1b8c09b8eea914b2f4449e83730b8216cc38c88a51bf21964340897b0b7616cc3118bdb8c32429a5eac02d1c0d2f461ce931311b52e6636690dc9607009c00a837916052db61df83bb0aea02fc23f4b03817a2bfe099817895f34e046f949678cee097a47fc89711fd0fe648783f90256236c096891706ee0ef41df937102f215349aa49558aea02fc0c043f987f2243e46d818911490fe61de83bb121e0fe421e8954921f243c5b6853c921f236c57f8af90b6616ec31188db065e1444581893d17a22e6439285bb003a0eec35586a92132259c5ea827504d623fc4878e73073243ba5eacd3b1a7211746a04bd18a22236c19785b30b76188c57c8b030eba2e6649e88db065e04ac6ac83391a8e09d413588ff26c6243a581c3771e7e248c91a897f13061b1c2c1864c87530cc41d44aff825a245a57cc15f11b527862ba908e92ef2b1c3218873100611a24b5c6c7108924b67898efd03b2347a433c3c5108f128c824484586ce4b7a41bc36b21be4a4a3f1c4631b8d1e861488331071e0c123cec97f0c9623fa3c4ce090b2d0fae1f585bb0b66188a3c0c18f118d12de2b984b68e0f43ac9ae43eb87f20ef41dd83ea8d13079c0e78f94880b0e4460c43f98e0e0fe4344840487f31c1c205841107f20fd42dd85b3077a189c8324405877a0eec202903d082e40e2202c40507fe411a383c3f50b7616cc1de87070f02189c8364781877a1c1c1dd903b081a418a383c3f50b7616cc31387068e170dc491a470787761c1c82283fb20f51c1e20083f7209d1a261fa85bb19b91a062e085bb0b6617144bb89670c8625fa326d49f2135183e2b888368c03161c73e45e78dc2002a2e6c5870ac1105620a8d688b530dbc1d6450d8cea125225bc7250b12226a179c2f32495123e033924087d710ec14743af86e64422168c36d0c8a15a439842cb83ce065c0f58fae832f405c0f18fd481e70fdc3f1945e81cf18c44f08658819f186430d8b98811b24b4016c08d005a328c0679141009603cc63b82cb19561c3c38280e681e71c3438a80e7995a180c652408d811a00b4079408d819e10cc619402d805a033c2f483bb0e521c9c2869183019e17a40169167011a4e9c06785e9011a039c0cb82d10baa5042073c0cf0bd2023439384d10da2039a0cbcc0f03b63032073cc6d03b6315a046c02d011a033c025871106ae320c21b8cbf192a00b40678c83086e319c07385e907761ca43938c7b03ae460c62840e7819e0f0c8d4402d819e00b407381972402033c8a08c970c0e31840ec8c4a832f039c01685a9019e012c073819b0bd20aec30a819681cf033c02580e7059600b45e88bdd275e17345eb40e7805a033c2f4819b01ce2f449d785e681cf00b40678707240231840f78c74805b0f6439480cf07761c9c2f49183019e450401680e717964cc43498bd70c022f6a073c02d01ce1a6c34983eb019e0ebc8a040e781ce00b4343808d0f4231a4a0c8453188a1a1c3928c71251216443ac402d811a033c8a087a1091e183c073868118d2319c62293470c022fac635802d2842383401587ed181e202c0b384b718ca114c3264681819e4504247860f0d020ebe30083ae8d03039c02a808d019e45042f687a103b231446298c55268e07bc5f483df188e00b43f6802b101630346a5816708a6313c326c4330471183e1ec942917ad123e9e28615019e065c02540e7811a041407c8c69268e2faa046c0cf228217a42af85590336039c247808d17ae2f2c2f384950c1a19322f3cbcb17ae0aec326408d819e1c4431e835d06a208dc2f3808d019e45042af8559092e1a0403188668bcf033c388863d06ba0d4411b89b7011b033c388842b011a030411c448f819e45049d79428888715642a9914a87d731ac0ec8c5481cf039c03c80cf22820fac90094290886320a1f5cc830c2a039c03c80cf22820f9c22140e7819e4504073860d190610cc0258197019e4504073860d190610cc646419780f20d741ab847503e634b2073c0cf1906109c4db40cf8336033c24782bb0b96065c9d783eb01ce1e842f38c8718ce00c422e9159020a1a6494645e78336033c24782bb0bce47ec9d783eb00f207cc636847505f245ba247c3eb019e4ebc64681e127d50ebe0ec8c50832f065c06793af07d6066c6338c6903c2178c15d8c44832f033c9d783bd07d64f44393819b03e6076465f8c5128320ebc3098650819f0fac06781970b52325a0cbc3eb019e320401880e727a21e840cd85dd0c1e32642e8845d22b21f944228197041a123c64d86890d0e4582247c68b2431065e0678c8101ce183c64c845d07d600c43d085d122b21f842ee83b30e521c9c0cd8f371e3200542e48607032e312c64e81dd059631d21f5c0e727a2033c0cd83eb0bba4ebc640848f0c1e326422e89b70d131ca439386010b9225ac3548ca08c1f033c9d793d128321aac650448f819e0fac9d78c6101ce4f4434386992832))) (q (q (ReplayFast.packedGroup 6 0x8445fa476583b600b40f38c2a8c5b07945eb45ab839e3142268d0c113d10b8601c808e83030054004802d0e520d74393835105c2067430393dd0b9218a490e91df0b96176c354823309a2357c2d5828f00da154c2af847d0c5a06040168c3103ca2f3a316c0150aa6157c23e87270e5206742e485cb27ba226c6538cab195a1adc654802d000a06541d9862d0bea1d94420883317de07948f08bd29137103c44d921517b1226e036802d0abe156422e8181178e084c9888107135106061a88553248247840c045f9842a2f9a2d5c02d18c630b46358c6918be31b463781950c5a0ecc2fa86b71046448ca2f84d3081e303c2478bca89a3002431486a90aad0b8600484d11e9218141708773243a477c2d58c6518be133463645ab86ba181431385cb005a0d4411985530abe1dcc23e85ab00d20af48f085f9113600140e78c4c913700b444d8c3d039e315244dc967039e226a4b3cc5318922fa42058a268bf300b461b81cf189d16ae499889a85c34dbc3358605005a0d741a88773243a477c31382330b960b844a88c3d185630ec6208c1d186230fc11f85f90c5a01741d985aa92a3154c2af847d06b60d5c1858725039e313462c8c531892084c22e8acf0dc62aa2170c5530abe11f41ad8357061631146318c6918de317c60f8c6d08ba0b843638b58927b31146318c6901e6317a499c1cf03ca2f2229dc02d188a30b40e98bca89a3002431486a9136d00262688cbd1266306c00484cf192113464b38cc7127a13440168c4318e2073c62d897b0a7100264b38cc709a200b462185590aa615742ed9255001201643038c5b03a62f8490f853a801300542688ca112ce331c49e85db24aa334c2fd8933183600b462187290e4e15642ae8cbd0a0a138c4c1897f12a21fbc2e491d70c0e316c0e9806117c200fc8f28c2905c200224c1ccbd09a232841ff8cae92f715642ae897a92ff3f4c1f08c5b00be150c614497b8a864f74287440988120a3a4b3c4d1194232bc4b1c401051d13460168c4309a2331c0f38c7089a324cc60d860523be334426884d31921134660d8cd100b2134465e493d98fe00b449e8c42860f1c9c1ab872506b60c1c182860324c91b4639385d90da1022e01d8065011525362d686f8927b078c6384933802a00b462187290e4e24cc5f081ed03a6331c62d819d0c0e17242ed8c91096e32ba499c55f0ab245449204923890637fc88e49178726520205dc7250eb502c600a80b1017523de00a80b721cd23ae7128ceb029a33ea472c52528ed237e00a85e316d5233e00891d8918323044678dc308ba36f2467c46108c64112460d07d1b92117c82842098dc2082245ec813100122e6363856d0b4d18063ad91d0802b00543008922916b1b1c2d345b3871e16ca3cec33122511a162bd92ec8b833814a728ff8877b0e4487741cb817a08c200ac0150395094e3c492fa802b005412983bd017a23aa2d9c331012908960e78f668397180434241b39e3a06cc0f181e7039e3dfa0d9c8c103a2515a0bbc7df0a364a7a013c0d904b9005630081770f3a4c9c00a40238c8e2e8200ac023002a0dcc12983bd233e4eb200ec24f05e500562e080150b6606cc0028253077a009c00e8023233e126406c90f90396478411245c1877a094c24c919f21f2478447b80d90c0205dc2e085b311be197c35880ef031a17042d9865f002a06cc46788b5117222f44728263034a192c78748df8c0205dc0c688cf094e237a47bc3bd04a6467c00a8023019243e2475d19f21f1226e0168c371862133461f460184a618023c0c35d12c5183e200841b1ab512de207828e87830014112cd2b0449094e12983c102ee15cc92f83c102ee12dc3c0894d0ae6259c44d802d06ba0d4449e82530cc6245c35382330c1e23dc49989e9111743ac98c478183160f040bb84b70cc623ac4f4887d10da25ec3c0888a92f724f41e0817725362db445a9319119d259e1e0858702ed251e2b684c1025a292249ec9470316239248bc3c1267205da47fc1e5039e079c69748d59dde3c0c0ec8d1291833db40ea8fb2914b117c6e643f98a26165a1e0c8ff0cc627a4441879710fa21b40c683c10f3a094c1fc83bd004e007445288e526324a4c45a88bd017a3dac79f810f0a9a23040a280cb10f2548446a43c18782063446748ff84a60fe40c688ea87530dbc1d448c79e2e16ee7b081db1e010fae1b891e325690f065b6879c87770db4177d4ff13d1094e12982ef096e248a177c253096e0fac29e8253072649c41298725077a12dc1c983bb07d614dc2c68373004e00741e0910b0e82143c0a28f3f05de1a0c46343bf84de43821ddc5bb0b660ef400e80150776245a129c8ff04a617042d983bf0776196ca8a48ff91fe094a342c79d02ed094e2dd85c10d0a0ef41df893d0b0e125c12980d9004e00540118967019249ca4b3c5c10b6619642b983791136258e0168232927b16ec2e086850eb20ebc491c8a502ed06fe0df87f2922f188c9cb490f805a0d741a8823291ff0efc1dd8575018e11fa46dc367158d231e2e0802306be2c0c10548a5831a064c463479d832252ea340c4091ab917161cc8966859706b43a641978596065a286c33107550fe61de83bf0b1e14320bbcbd1127a0dcc013801d002a008c4bf856d0d8e243c6fc896302ee1f7c39589170c7a1e7405e8af902f1) (ReplayFast.packedGroup 6 0x23c41c783911216098c1c98925069616f40ce801b0b8e06840cd86fb1226240c16a82db11da0e8ca228ffd24821c1437088ef1fca14d448f4913871e171c1c985bd0df616d40ce819b1dda3c5478b83a303663c0c31381dd0e1a344421c8f0a92131a947884903871e171c1c985bd0df60e444858263124a067400d80250336240c0e981d503a22424a228ffd1fda1b848ef8145123e10c421c850a92130e3c1c8890b0b7a16d40ce819b074606cc69b8623056a189c21c87571f5e3df42ca89209207171c1c9838f0b7a1bec2da819d03363dec7bc83a303663db431381e90e1a349421c8f7091db0d2c0d0819b05aa0e8c7fd46d38cb60e441c785b50b8e066c48186d311da23c4489890b04c6069478948ed8cb60e441c988ed1236259c48348ed8b6a171c369865b07260e3c2de86fb12060e440cd8bcf11da24240d286e31ed12f3e2da85c70da606740dd86e31f55259e488819d0336098c0dd81a51dd923be490818d117d170633185c1048208fc6fd465b8b6a171c16383510cb61b4c47783ad1206170c0cd8c3f18da084c664896703ce330a477c19b0cb616d42e382c70da623bc61f8c6d033a073c62b493d833a066c62d8c43039e31c232dc2c706a20e9c5e78331058e196c39288e7124a241c2de85b50c4606740cf801b004a001c131891104b61aa40a281371851196e2e387250b7a1bec2da8623033a066c003865b18b6073c621465b8b8616d40ce819f03361aa432d825b127a30f46158c41047e1b8c485493d833a073c62c8c530dc6084c47840078b7a16d431385c3033a066c616853b18e2001c218865b12792f3e1638765833a066c2d58c67185a075462245ab833a066c3b285ab18712f362de85b50c45085e5e68217042a3c4a5e6cda7042636ba5a4c1db1a3524b64968b491eee074c6a24bc9a52e3bd2463c19d0336231a5d0c19d03363d647cf81cf1fcd2db67ae81db1df92dae7918fb5042236da5b2c8d516bf34dc0e98f6c96b33dbc0ea8fd496a3067c0d0837106bd2d260f281cf1a652cb6596816302da05bc6754b2d965a353c0b08cec965b05ac0af8e44936305ac0a98eac868b21cc43b87ad0fba52741a283a0935f42ec8ae49a98b8616d485c83790cb2232a48cc19d03424402481c6cd0d8e2462477c8ef0d92240a3c0c38f058f0dcc87240f78516533a072c6770e9d038e07180e5058e338407b8d9a8abb43b44d489af0c8626c212cc25f0aba09621aec02d06ba1e0411886a70b912c0e2c583e50db12abe09e83130dce0e148664aa98e4215b43dc49b396be26cc0c98b489537149c1e2856b09bd2a5e132915c934b29444d989a4949315ac1e2846c944f43fc99549b394a226cc2b98a2693c71a0c8d049b394a2289c52889b3031227424d9c9e30eaa2d9c1c68b6506e605f4095932725362d5c557856f263221ac43890c110264c0c5ae91450d8e14ac29a89b309bd278e528818d13c5289e0c68b5e93c74ce45af46eb8de21bac0ef452f87ca14ba46fc1ff04b2438c46f8230814307fc05980db014126de2c4875507261d2a4d9c3c516a126960c58b4893071b24190882a845b089c116835e909f10042599175109d182e04b8041002915560ff90ef069608ca23fc6310c16077a074c55501d10f361e680c508fd25fe2b885a08dff1bfc94386f8802b0054771497b802a46ba4a8c01519b5226e00a939a909300547cd4841802a26923e1c01513651b4600a93c88cfb0054a65466f802a19f2330c0150cc1194600a93728c9f00544244207802a081a2fcc0152609172600a87c28abb00545b54559802a194223ac0150cdd110e00a864e860f005497542ab802a463a0efc0150b9100a600a8028830310048bf943080cf1d6438c4009830200240ef8067001218540c08474855352c49ae406783020aa4004828f0556185444d803f00ce023a15ec4c1055f15b452442ab8c260d6c1ab807313c50aa60048181005a0aa461b81eb18f10aa60048181005a0aa438a8c2e855300240c082a903ce3172154c7150011077e01681df055230ba0efc02d03d6077c61542a983d6075462342a7854e0aa454d864315410aa6325864516550a9e5968aa30c8e2cfa004c18100120a9c0168c5d185a07a45e542a7805a0a9c5e681e3178d0a9e01681e503de30ba004c841030200b41a8835b00121b4416a40098012210205dc7290bae1962004d25900120604153835706a20e9c05d86ab0aa6157c23e86a90ab21254016835d06a2002405d86ab04661aa42af860500d20af48f085f9141a062c54b42a786ae0d441d3802d06ba1c9c2ac855d053e483415382a90556481424780bb060e1aac8f48233055e110c03480630a1e254412a4443a4820a9a157c03b23610aae1ab8351074e110a154c02d18ba30b41548c6c854f00b41538c2f187e0aac60542a7854e0aa41578c1092cf175c32d45f9805a17e46168beb042e31a249ec93d18c1196e355865a908306040168c3918f6078c6334833805a079c419462d883a0a3a0c0c28f030218b4633862d03022104631841718c921066318841081a4dbc62f8c6f12ce1c9c9e749678e0631b244dd153277121066338c63080231822d5c1e70b5518b6316855f0ab2454431683510aa649040be462d830200b442081e70c59210661c883383e62f1a2fcc02d106617e461d48338426)) (q (ReplayFast.packedGroup 6 0x1a8429f84ed0ad6258434493270312227a350c85f0a6a14441d983b90d42160c2c0897512e61b1c26a881310e24d7449b89b70eaa0e4c36d950f26451a8640d851109da152c4b94689831624da2a5c3b307720edc39086c72236152a276c3b9076a04e4276454187720ed41db88d30b02150440d84eb0db61b8447489b7118a238c390935d0ada4b822a0c3b9076e2aa447144db89b6150426f467d8b1e4fc21a6c6891791045e148811705b5010e0ff834d052e08cc8718043003519be1db83b90f711986350885713d1196e18b831d062628da328c06f10b1193e01f843724ad182e1b28d828bfb15a492192fa8bf315cc91e41dd9a8e07747bd44e783b2079477f44e389ce138c75445c78b0e44820dfc061037e38321aecea91d6a138c7564007800e0d722e1c0070c1511fe003847e8b83001c37545bd800e23da058c0070161005600380148b6b001c9234559800e17f22aac00712a111d600388488887001c9c94315800e1b42183c00724650b1e003867c83bf001c33741a1800e19820cfc0070ca10676003864e8337001c2fc4145800e1562044c00708e900a60038442804b001c1834021800e077a00dc0070051004e5238a0f04ca288a003c025058e170418a8145118e009404485bd243a066c0cf82c7067642f400385b50c4e2f3430a81a1061a004c00d80210ea224e42b987c312420e5447388b711a1051601282c706760ddc3b28025058e0c5419d81a1033e231c2aa87510036004c0cd8089033a4b34047830d0b8616d401081cb0ae61f0c4908df902fe0e5432f80a3028a23cc45b88fa8aab0094163833b0342231c0cf8555250e1d6a2aac025058e0ddc19d4315804a0b1c46b40898342009416388c7121a02241ca94850d521d9448e41a1804a0b1c19c4145833a066c5d08f0f03aa3dd2044c1a1004a0b1c4b88279127d00962e3819d033606cc30a88c70b7a16d400d80250c46189c32d86ab0d5223b448c94850aaa0dec1c88315028a22cc46a808904ea10c421c850b11cd171e0ce819b0366231c2de85b50b8e188c354865b11da52141ca86fa8cb706740cd81b3118e16f42da86230d56067c32d808906560c9419788bb1222230a32dc1a1121a083432d40898026006c46a808901c206740cd81b30b7a16d4313843707ea231c31186a90d563c0c7da8faf1f6e2f1c7d64911a17a196a486c971121a098c0d042c7918e16f432d837112220b1a5f3cf131eee07547f542c7918e0e8c1634745834a1d124d3c5730b3d25c613a81a092bf079469a493d83b2348a463c8c70cb608340ce8013033e006c0cd81a1288a072c04448c7833a066c463893d12be075c0f18f0092bf06740cd8f29039e3e0a4a4c1d703c6343a49ec8c7034224f413a8263121a2476009819f0036008419c833b072a1f0a18ac31512922472463c5bd0b6a06740cd88d7118e51145f3862692930c6446149358716432a473c94911862f4449a48d18316234245bc9a711ce45e40d08265031622da47dc97112be192c47d48e78316239a49cc37f071a252246bc93919ce062c46b4be78872168a5f2c3771bf12f8e0518f4a849707f41254943817e4fea49ccce7127124be19291ca91e724344798943125e07f41b6864b238a4c6245fc36d2632192c9284315862a0ca445f4be18ad24a7c9494b5f878a383a5a8d1491afd0d0e190836721a645341a19244908b0c8442248d5833a066c46a8b5116bd2f4637093030a3e44925c8c29717212f1e22e945f0d164a322f4c5e90ba926a6325949092f715a436488610fbd04a617b82ed025124960258480832f065c00244f18afe13c2116c02d04590f362ba83cc882b103420a40e5873203923cec38f0f39232e2009430915f160c69e48ab8bba52ca15dc19d0575229e0168c2a914700b45e34891805a30e2447c02d188122360168c2c82a30c4c0a84889873250ca2fec37712f50d4e1a985fc8f0309eca71467d872e19f2352c31d2149124e2eb84928b570e149dd435d8b1a1bac3a541a1834222cc2d583790026067c012819b046202f4352835d111a062445b46a5833e066c11880bd0b8346f4448818b11110d76884839106ba24922d5c9a9116506860d088b284db03049f641a1834216ac135826d112116ae0cf819b039506860cd819f06e2232c45381cb0c7a068411d819d0b5609b445588af111e1e04a6985c10d4a231a3c0c7572506228a2d5c781071e0eb435585aa914f0dc45e8826d04de229a2e0c5c11c4608f47d441a1833e0684392839306bd2f761cc835e83970de40e548b38cb623cc0c588b297a3170c2da819f033608c49ac88ca918f06744638bcf1ef607547f64bcf839e079c7d14b51833a066c4b3c8d5039e079469348ed833a067c476492587222d42490c5352289247e7178560923734a40ea8d6c92270f9404748ed873223b2488c8cb243a1d92485c617214d241e251828e9207073c0f38fa0905715b43638517105523c614594c291df147c373871a91db19dc12d46d389f6126232dc6d30cb60e441c783930036009447689071222098c0a2819d11de239a476c5c70cb60e4c1c785bd0df61b4c1c8801b004a0514476819d03361b8c47888b7026e3a1c0e78e9491e3067413181bb116604dc74a48ed8dc623b2477c1bb026e3a2a476c19d1ef23a8c0dd8137116d1b4e369865b071e) (q (ReplayFast.packedGroup 6 0x54442c8a5b068229c425586430ade15cc1b98f2f173a2a042c38853142e4eb49d0836d04fa026c86286630935214e2c1838d06e629f453884ab0c8607fc6d2885321824b6c39e8a4d0cc63cfc1de8a3d05e6186436486d5121e02ec661485390a64aea1a0c89d10b2296c5158151173a033454085830682414c53e434184e6199c1a0893514e207f444c48bd8cf216742e388bb885a1aca458c587116122de321942e916319e4a4786b30ca2171a426c1fd04ce087a34fc75526750d0632184ab04e6213434f8341067a4322456c7510e9922a67388de71e95227e6cc84d8913b06240a846ffa73e1bfa44cd0b9142d21660a88859031229ea42cc19102a108b6871823111be0a641164845885e126241bc6c910891fd613a883682a305444eb818b1331054642c8b9d13f627f42c1838d133222644e0836b0fea26ac364889d139a426c3718150913b0dcc42c838f075a1d5c90589f88feb22644e0836b10b242b4095837313fa42e44f6856f064e1b2439792bf10d621c4145879121821da44e6838f0fea227c06589f9115e18640ab871e913327f42c18f3f253a2732449c6db20bd010e0a2804290b327dc0c6899890af148c363864d863619323ffc755221d1fe63ab83ae8feb0e3c4f48663075a1d5c4fc89eb241626e48d089aa8ddb2c0c00446d1872e1bd41d9467b885e218a003c67b000d1a861cb86ed0e9d19be26293be8b571bd407243b78136006a1d9c58f0d4101f61db807d11b214ac1d9454b8aea11242c58b03079a158406980d7098e006a062c0b5018a006a26ec6cf09b9108639d873d0db6198c42c43b983fa24d21dbc523076716ac2a588d1076616ac2108973076e04ac2bd87230cdd0ede2bd872307720edc4a2926d0aa2158c2ba838d12da1ee443e882d0e7a165c33184a1282e25722d5c3b300fa234c4be451d8dc60ed62d587c707690ece03e851d12fa159428e89890da20ecc1dc83b70afa06444569453264e26144b684a7265620b43ff881108ce135c051932e8a3b14742a5c57d0a951a863a5874f0cea1d8228ec07d1302147403e86a128a625e2350c56d00fa1a84363881310e235ac39588fd0c8642e44b246eba632099486846d183262512337c3b307720edc2b288c68843108433746898dc21baa2a0c12b13c1147603e8689127514560dd82e889db04b445b442189da01f40c6897c80fb01f42a085390b4614542b9926d02561474210858110ad108628e807d0842150436889528a3b14543aa807d0a8225cc28e89888da3149c36845158842251403e8421126e150449585150b02152a28ec95d071a1472375c3270e350ed643f936680fb224c03e83b523a614445ce932712de160c2a5896c80fb0ed403e889323a6144444e857112b622c446988ac876b0ed403e88930b0a150437588c50ae61fd2375c89323a614442c285731e5e49b494d85a1014604ac3ab83b307720edc2b584d7102a204c401887108da1bac32188c28dd7261498c8900876b0ed444991d30a220ecc1dc83b70ae63cbc93680a3025615ac23388bd09ad0ed644991d30a2216142a083b3076a1bac40a87f90ae622644a7841f0c2e4d7c4b44899912615cc03e91d30a2216142a083b3076a4c9c44c841f0c2e1fd69af88a88dd7224c2b9926d025601f48e9851107660ee426b856d12da4c9c456407da3a6144445d88dd11c61bac466807d0fea2044350896c8dd7224c8e9851107660ee42b588d5102a1baa46ac8dd11260ecc1db88d491cf028c79748e391ba22ec44991d30a2215041d983b7129e15ac4ae86a1102a235646a8f2e91bb22ec070854111ba238c4a788c512b1238e25284af12d1237682988928d430ecc1dc86a091a7160c2a548bb9176062447148bb912615c4936812b2172474c28883b307720ed42b684d7102a204c3fc88711176239c20f807d0a96185c2c188dd11d2234ca2c48e78a822af447c48bb912616142a085a10eae2af448084af11f1224e8e98511084215041d983b9125622ec4a2856d0d8e1354409887111ce25044768893094a24c489e8d6b11e923b621091d3128a15b428883b907661b1c26a881310e223b4498931b253623d2476c42123a625142b6851107720ecc36384d5102621c46fc836122e5239e363856d0842150449584a3095e24c4449872f11af0d846fc48bba3a610842889339128a10842a0892b07660ee41da856d0a961b1c2c184d5129620543a887f91176250246ac8030146119a469c7570eaa261a45bc6cd09b5147628e88b68843234c8ce407d87660ed403e842091a71444468c18b0d12238a336c3d1079e003433648c7957e135a462c4a309562262461c54112ba128c1d983b708ca119c32380a32226241245dc617083d22de1dc83b50dc24c0c2bf947491671ee4a5f489f8eae4ad2276c58107720edc28c8aa909d921661f29221282d13b640d84ec90af1c841d983b9076e15b43638e7e8fa31f44a384849a82e1d048ea45418a8246723b2c57312411b4649b87550a96160c4ba468987660ee4363856d22d64d72337c5810a96238a2a0c5110a6a19bc2a0454b8ada152a337c5350d12204436885110b02062c33783b9076e2aa42b5894512da4c9c0c488ac8cdf16040c5881107660ee43378721128a1bae85884d68da314441d983b912e61a86363856d09a91a2629a85111036) (ReplayFast.packedGroup 6 0x44d411f4973878a29ba0e6c1cd0a09259630e86b292bf129c254899c8a5314a4554495986f2256245bc56f116d11fe5a6847e859f1a644af4007800e4cfa15fc2cf057d092e134824a89db14ac27641bf8bfe06fa4a3c519128d24ee215913a81fb018c07e48ef9b4a07fc1c8837112e50d161b283449117243c9c347e3863a23ba326ca65095a29d20fcc19313ae1f8c0fc859389420a3a0fcc18d0fc61ae42ca859303f216445128a59157e0e2449d875d14c629841f2858b0b221b1c326888b146e1b543ef8cd110d61e44860936713d21b6c33193e1282e467c065855b115e04d41a9488b86ee222c06980d7062a25940bc488b86ee25a47b5817f1422222c4fc464d8d8e1934523493b94c21c841f286d10cea24ec52393e109863dac0698a110ab227b2560d319142124c62c58930957f29642538a5e9557190ca704aa9878a13b24b2c9650b792a5e1328a1a8fc7064c3f149fd94aa291450f86cf05160de405e932d257d27361b28a968dd70d9c375482d86f202f40bc810f01a6035c18a47e38b22273435c86d1031a16443ae857d03f22964530852325e6165c508882d06f202f4408886d02f204ac363915b0fc6136a4fcc58b0e7a1cec33186db098616f40a084c71223244428449cd8d7227340c689f893f7197484849f983f229645318a610afa148c97985970d8e2f84508882d146e0de405e881110da05e4235872b0256297c26f81ad0fc527de1bb813102f127b651b81fd26320db48af49cd83f227324ebc18d14b127360c689cd148d094e2bd8252939b15ec97d89c19bd2220a4dcd2fb141d26ae570864315c520f652c8a25107a298223fd1b908fd010e0ff8042847f08fc7c941dd8a7a162c8f6809f0e66505c9f0919f00d6156c1a941d79fca3e740e78f56838f071c7dd8f8303b235620e3c1dd03de075a0e2c05727f22b049c681c50a7a003403881c693330f542c5805723ba0bdc28749819302001211cc23926d208ca4c4c1f303b23e8a4acd3b5018e2562419c8331795261e34b9090930b1acc35884990bae0f941f78626930333545ac497d8bbe0b6a1f1c5ff07c5001e1c9800692f30e3c410497587ca143a021c1c100860d7a14cc58d0e82143a021c2990386010a4b9c2c3046125c637a879c92df15348fa496d8b1a4fca315c5b10c5507360e6850692d30f948f7496582822e421a6c34d1e163dc40ea8fde82cf3dec7f681d51e2d05960b28d5902ce40a24b0c5ad24591a467ec895f21061a44845495f8d1a1a5c842495d9eca08d20b3c1671c95256e03d895a8c5f15a42b38a7687ab0f5456092d1038a3cec317483390662f5a4add2cd11fe2d2468741d783ae34d24acc23112a708dc2ea40dfa992037c0994237846e178c11847338abe505c004441da1e21cca208c41d082235724a8c8ed2229253e9d9819c9297153c9be4945833e0fbc89045ab8b1a16aa4a0cc33046924fe25f84d48913122427b49178e4a07fc5ee41c780ee245c0e385ad07ad24ee33a919e926f0de40be4931a21a143a32dc9310cb624da49cc1430282006a49bc32d064228d2498c65b148e0c9c588492b8d9a1b1c58f491d85220c2a48bc07720ee10fa340c6c709b10afe01682be8c13182420a86812071056e8148eb702b635621a9c4230a1d0b5e1a982d691b302cc46c4911a3da143a482c3790a9e131c85b817d018604ca42bc33f0de70c6c379454783760b8a2a2d2d11e76245a226c37921720644486818d0a8a06340c890b9121a159c2a386b91b4a0e440ff8379089a215ca88899f120217f43ef899110d6208486089e90cc60ef447ec2f303860514487446b8a4611aa378c4a1227d11360ff858d073219dc07293f30de211322a3c6b921720de40c8890d11fa215c0c68545933a148c4cf846b894e159c363864322b621c443988751026200c40b85970a8e151423593432641215e3858f3f0afa54440c6899f10ae264247ec191120a42e4486890111fa24442538919831a2672488d0b9121a159c2be818d133e289c3ef4905831a263247ec1910d721c2ca88857d2172243447e838b120923f60c886b90e1623f4480490d831a265a482c56512021284147818d133e1f7c2c583e510d6430439e8663233e027c476926c91fb06344d0838911f924060c6898e91fb14844cf43ed87da10f2402c805110523ee19292848a4315ec9498be110d6144429090c111f3108414748f7846208d42eb8f5a91eb0cdc93848f1862223c2479c95f1e0123b600c800d026523a601d93d291c7148c2958a7a91bf149c87948dd865a0c8451e436380320fca10cc7ab06c60df40fe8219280d2366061801a91ab14dc7f248d397761b8c5ae489d913a2b5a35fc67706be43bc33e82fd85fa1afca4348d18daa06943668f12919b503443f47878b621e1a41dcf451075231e1b694ea918b470c41a48c38c324ada45ec0c521f522c63a99190913b1b8c55548998c320c9438f485996121b8c57648538c86191456448238242385a04dc09b113a29fa04dc151031e026a410c727225501f603e88228e0301f4380434180fa208204dc85902a2227452d83410136214c3ab88bd1161214e53e8f2f215a2e7485c80a3016a2a0450b838d0b06191413e8abd10d621cc86087ad0e7a087433185c713ca01bc0d283151479026e1a0889d14b621643fc889d14fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35400d422d872a0de40ff80bd045a4442021c02d00850afe9b182bf0395243634187d291f3008c468c0d90cf2044408787d309860b82458c32323951a8e3b586a28fdf07fc39d8aec8fa703649f0473b817a23ba39bc0d90cf22a9a351c27925f91a162c688b08c6f036433c8984877f0cc44da41f9894e4bca04ac39103fe4ca2011c0950b2607e4011945306e602541c98725031a28a453a8a770afa0e2439083bf142a07f4322836d05a221ac43988750f9a1eb440b8289263e0d7c05190f92656193439b8cdf12d10efe0fc80230c5e025453b945314ea28a41c987250b2202f49388e67061a04ac3638523077e292c969863714750efe79f83bf147518de2a287d2877f1864155cff30fbd02560fc8023012a0dcc0c693fd28a611ac1294095804607e404a818d1462514c09f8a2e812b07e4011818d28a60e4c39285910afa02541df854505562a24253852304de186499587d31b561a8a155c373055619742358a51143606ec34242ab86e602f4a1592711cce0b14164812f059a23dc15585910d8e148c1a6873b12590efe0fc8023031a1fbc04ad45307261c9437a896d012a198c2be86371512129c9958dab077d18de2b3813f0e42198c1c4837314820dac3ef86c910d621c43d787bd0ed2234466c8a1b03fa1f34144835f1cf218dc10593411ccd234652080bd24e2399c576830d0256148c0fd82b70e3e079c0ea824890af09bc97e47ef872623d23e9c373017a50ac9388e67058a0b2409788f7055609bc1a692cd0e77021429e46858c9615ee1318f7487170e0c2bd402380461a141c5818d14511a16011818d14f10e2e011838b0b270644486457b83764aaa1c5c18d004607e453b85910c5e164c50a836d071615ec8b985230d8e21ac3c890c113d24d9c97d86630db6292c39987891e7e14f436a82631fc5164e7b580bd0a9e15342a88e670b2621ac86089e926ce198c36d87bf282e044c069803b002a4bfa2c9d2931476017657c863d24c5008e0c68023146207e41b9805d08d606345174023831a008c546805d151607e409fc37308d5008e2bd818d00ba04fc22681c50046094e2c891a5123104fe2b3857b027e129c4e08684827f0e2c2bd818d00ba07e409f84a1051e094c4eb886b0f22430439e873b0cc61b6c290c7330f11094e1f283731ed602f40898969233e399c042803b01a646e418a81b512b904fe02e818d03f2159c2c887592216148c129838f14a1008e253802280bb017409f837b831a0ac60c8898c827f01740fc818d146228cc09f8a0b0c960db498c886b10e221cc86087bd0f5a4bec511838f1e7e49c4510830d047f069436482b1056e0d1c110c12b03bb08840518e66827f0e342bd80bd1cce04ac363852303ba04fc51141dd8a4602f47b5854f0ace0e3c79f927115da288418683590fbe25ec087886b0db6032c3c889992806061a0e2c191131503be06582631269017602e818d03ba063429080ef00ba07e4049830d038a287c5468a5503fa4c6443887690a461b1c13181bb0e3e22fc0f69408838b07e4077805d0a420634885837b06ae024c1868591047e21ac2c98a1d14a607143e94593a6321fba11fc57b0f2243044f493670cc608fc36d87890b251fbe50789b90dc621fc3b48523261d1f4e13193908a4303bca8581f881df063402e81f90a421fbc50f8a8d14aa07f498c864b06da1c841c488770fa60a2c0778a448fdf0e2c3f78a1d14a607f497d86e310fe22043e387b30636098c0dd92c305d11fbe1c5857b10ae4c644358791218227a49b386630db61ccc3f787898b160f94a0b93e1233e1e2242bca0f13722016371887d10fe21b43e3885722e507769fe81dd0de30644a8841dd871615ec2c8819113164c6443588752182205c4f493670cc61b6c0ee86f111f1148679f8521143e2a3423a8a448a433cfc1b994fb0a422874521826311a1148639183890afa0dcc1c783a71e7e14840fe931906da21ac86087cd13d20a24331873306be1cdc3f7c52313460a3a39bc58b07ca27e49f045218b160c342b38a0d0a461f7c4bd852110d61b6c25090c1051e27a41f2866321661ccca0b93e1233e4e2c39b40ef8d8e03bc03c83d504c606ec9c791f11eed1cde2ad920706a511d60fe8263034a22fa126c9912a0a262a08ac3a506bd01760fc8371089a017495a809306aa02f40e589531ccd01760fc818d00ba045209fd2fb100a4a0a08ac44d017a399c23a844d017a3dac2a8820d0ace04545468a4514aa0c4c4fe41158afa04fc14784a10a46159c129811514a504fea0b86a7066e37ca08ac25317c228d202ec44d017a399c7b585510a9e0dc427082df071e3cfc1d38aed061a043c0fd8359019626640898b1100760fd4a0b83e5236204cc33186a90d4e0c2c29781150db6144421a805d151a25ec522405d871215f42b3873d0e6e24d444088830f661e5c126818700ba04fc8eb87ef1c1a076c81e845d20dd1e262ad80cb258a0d4a23ad42b025e044c087942300c6034c23a47378af61e2439b4b4d8c962f125a4c3e513f225a2588ce67022623b49204aed86e602f40e592c11ccd2aa618c851494cb0e2c39194fc93f3337c859938a8fe31fc403e49ed9cf20b1232ac655273102561c9809493af286c98c8a888d471a8c4b8c6430c8e287204ac9710662025433f93cc847f198c35984c31fba) (ReplayFast.packedGroup 6 0x3d2c4908377025624ac86e8a5a85d715bc555887706ce1f74195915c85cb1b1c86e42c1a37e2672150c18f134102260338089045b1cd4110c5730c0102260448a8914c22a345188573143a09ec1b2837f228a1d9c28886db0c320cac965871c8113022453b420f94c2052e0c7899e811302245448a61143a25c41b2858305421ea41608a42812b025454b8a5e812b09c41348a1081132a340448a8914c2197450e8a5312e209c41be8365062e3ed41d083350fb20ddc3d5932519fd022611d87250b120e5c5448a610cba25c4138808905220ddc67f835f0c321fec73c8fe70b5e5072044ca61151209c45218a8914c228744b8814b064245743ec87db0f5620443b58573263e5174051828f1e9604ac4908a6b14fd019e044806714e602544cd8a85041e28643858a870ade088452786e325b621f443f886d0f8e1f7c51f91730d8e0cfc395863d0de628b41c881ff11163692110c373041e28643858a870ade0e3c79f83a7147e0dac36487df16a221ac53d8791218224149b389e90db6198c1108a2d03fe0ef44bc88fc844303344578135122102560448067150a08843858a8714e615bc1168095149e201496d4095812a28b2116c70b150e0dc41c78f3f074e28fc186836b0d921f7c5a8886b10e229ec3c890c10ed24d9c4f486db0cc60e342c187330f120a3c30d88de844329cc04480671432083e1b6864b05ca28fc364822d263621c443987bd0f5a0c940d28897041e0882172c36f1e7e48d45888a4e845b1b2498d88710f7a0db41168347064a4c7216ac38f0ea619dc37882ea845b4c6c43987ad06da192c3e9408997922a1452e82e5150e0224527870725b5022652e82d5045a019c044826b14590b9616a822d1ed6154c2a680bd06f205e452e806704d628b40ff8089004a245c1cc80e51fee50f216aca5d06fe2a14539856f14ba512c4b5429982923a92116ca1914ba09d41164261814611b2116ca8514e62864325856f14ba0d9c39888770fba0dfca2583a080cf29cc11682610532266c54182d5145a2a14321856f150a3694186837100ce245c3b3868305121b6c17883bd149e06e41c286c705ca4f5439542d5933609cc95c8a84853308b413087ef145a2a0c5398299150e160c54286430ade25f49764299845a09845418a7329e22a142b78643017a3dac733854f0aa204ac363872b10e221cc409876b21ba29ec42b84a3021e044c53480d300760f94a0b8015053109865398a83143209844cd827d118e2a12130c22d05aa0ebc3ac82d5045a0e44938876701b20984796811085ab28645418a2d14e6191c11682d5150e199c542856f07750b56516838914322a141b6872107261c941b981fd1506191c2c78ac710d621cc3e687ad05124c7c1af80a321f2399c0958a1906da2b1c439876b10e2204c2b78a2d04d2191c363945d21ba29a45a48a7a845b2f2446d82d506f202f487189c10b6e18c406c822d1201236e5168a5d150a0d9c541827114e6236c43b87dd2896457216aca5d150629cc50c82d5150e0e0446d88770fba512c30542d5a6ca0b525e4d19513350b565398a2d14ba28641b28a8305aa2a1c2c1950115090b565168a19150629740fe837d06ca09ec54288db0ec21c843c0856f117e1bac43588710f9a28fc0d1830d278e204c144837705a60b54281812b0d8a437453d4bc78ca2126a5d0c6e1142d2e463708a2a96bb1b8453f44218a6a1082102c34f040a4eb25acc67901b2451412e810f0932044403a80b71bc52c5e1bb9371025e16f40bf48b38e4613044594b11a34e2a1a55fc49b093211441f4831494d715ac5cc4a2781aa1a0c9ba428584f60a144c549fd8a6a4f9a4fdd04720f6104c6bb4995894612ac4ca49f9a01236ec22f901c931b190c2b7898d13d625f6934887c92bb25741ac897c8da71a0c3b3914501b21b4a47cc8d92225236e5418a8511b62972420c0a30c8a0b448e18afc90630e5c3a79377061514361b7850c8f9f233c8d840d185160342378d10901260d3c17c825a8b8b21ac973887088ab11549a44319a5ca1f3a068c38306310096392839921aa07fc1ba85c5258e03440128b171081151e19389bc86330c642a346a38d4620c2326c38f13f1164e06b8085021908fe06b89fc804708fc011818d03262962011c23f0b2608fc0c680230afa1bc453a87ef142a23e453c864d14ee289c168490d834a09e43228f0e91f3008c2c886f10722442c39a87588c9b08fc011890d0c991f4e0d2821a8de323e411f85928d0b191c5c644a1864e0da49a2423f80461a1411f859126ca08fc0c8857d031a128422681c512be4c1c4cf44a18d0a008c1cc823f0afa06342c887ef24e21974250897101b21d9c34182610fa63cb414785230a7a042c73883c520a1128601187ef09422a249838a1a8d0b08fc0c685910d0a1d7c378490184ba502c08546f18326298452f8643157e27ec1bc846a8d0b008c1c8823f0b2227e2126c279034a3c3a11fc191031a008c47c844d038a1ae41c8868524e2267c378830d049a192c1b693191e7e21c443989010f7a1eb411f49fd810a0442250c0230942129c4868a6a9223162c48849f98eb2442a4b2c0d924ed19ce339896493830de405e90e30cb208de1bc81ff017a08da4dcc1ff0395268e7fb813281130e541bc81ff017a438c11b8821028a02249ed495381a2)) (q (ReplayFast.packedGroup 6 0x160c53a856b1436275c325886b10e221cc86088131006108414788e705810876003821900ce087418b929b14290c5e53b856d0c8a0db417786630cce130c18b8a2901b2043c1708110843b019c94d821c862f0f948cf8920843b004c03382190cba0872172c913092d08764b885731e5e24847388867051d001e10c801300ce4a6c0038b9d1515001e32e821d14f2285453b8755045a001c32286c7215e0a3c2ec890a843b19744b885731e5e2e744908e7114de25cc423421980ce4a6c10c821d14e2285453b836d158a35fa10ec0130432087403342a98ade35fc43e881105c908762b991450a72197479780a30ae64514288821d215a04ac154823f162d0aa6154886b10e243043de8d7f142e1b1c44b8a3c843b0dcc39a8b5d151228749b3897110fa21fc00587ab0ed21bf413c861915fa087438b871d1486068c362830d22f50866033929b00ce004c5ce8a791502287c856812b173a15cc8a28a8d0a2202962b7931910e2204c044c4c10d01004e03380890026086405283170bf2298c2b9892114c2002452c899314ae12941bc817d0256444c051838d0b0615bc2c291450a2222a436383c52096136c36a880f102a4304401909b0e7a119c5238663088e435c6fb40a5862e28444c98a590ae6248452b80a52926298218bca590bf2298c18b832101350d1626087d0864329842b7857306f20e340be812b11690c5e04d85f914c629645088a6105d70e3410742198026022410c806685830f14293946b1491086652c929b142229841b6864b043215bc2b985851242167c52b85110d8e45cc1e2887110e6204c40182c0843317e4531838d14b2298452d929b1422083e1b6930310fa21b410c40138112019c009820f05d50bc69ff845925c10aa62b793190fbe2832107c573228a48f41078511054215bc2b986c726ba090c43888730136204c4018921051e0f1426a84db0a9204ac7a5817d01460de452484670c9612944c5424387020aa2009c08900ce004c2fc8a790b064a6c50a83650ae60dfc8a28a770ada1b1c9ae8b5110d629c486082430e7a28a43318265098620dc58b8a3a8027019c94d8012850b4d3438f40138112004c03342198ade4592009c285002608642b991450a22090c2b7837f141628cc2c1864b263221ac43888732182204c4018d7f1456108414786c7078a0b0626d84d5025615241308f4a848719e406c88d104ba044433d8498843328c42b98b5880270a141788219062e15bc11d839b0ae60c8406b8b170cb60b04375801304862832190c573228a144414282f1062e08ec1a28377162e33fc11f853909860fc43388e7902224e7c03286fb12610c5e50e8a5306ca09943718317135e4d9a10cc28505e20df42c38573228a144410c856f0776032c06b8b170582099450685830fbe1b244c1886b10e21b6c5d087912182204c21088af051e002409a83c5127e0d4a160c321058228321ddc2190ade0d9c2b991450a220a14178837d068a2c5c11f85390986050c1f8866312621b6c5ca8738868b15bc14282f106fa0d145068583106e1f7c364898310d62e8408790c108421cf436a8e71051e09045af4345904e1baa190c56f06fa20da10cc573228a144414282f1143a07f4132821914862c5c11f8583051e14e4a0983c50986050c331893503063a5a10cc58304ca0d94391837d064227348bc87d70fb229fc860881108420a3c36683c509b604ac5f1821885e3287c54682c186561baa142c751247a4b5445686750e8e1efc1cb919f01ae13ec4288865273a197c356408980ce0224110828514b24a6c4c9857306f205f4095911301460b04530856f0c860bc414783198ade1b1c9ef87d50e550bc611691450136144426086c7113d0a1694d82eb2536063c10785730c020b04321856f06ce2b1c43888130ae60de40be812b05e20a3c4ca828485e308b4172809a80fb185c1e2852708d21ff440090c10fee204c9b389e9083e109426d86df0dba199402a86cb14da01f2116c9210a6a153c2a888490b4502562c0851709820c62044c06701120254160822d14b20bae0c78996845b08b4508899304fa0294255836d12e215cc32e9319107a215494888730b0e185c3318803051e22dc8a284470a6a47446538dc5092a15843ad839f0a021a8426542858ade2aac439880310e2204c1b38573078a11944bb8549014605fc7a58377025613744c7422d8ade2aac43b87dd10e61dac438881310d6430414289710ae6063c1bf898b0c16434ca2e8317131e0a3c4c8837726e233fc9d6812b01321b1c94390dd1342026c2c18420812b0224033809514ea296450a864504f60dfc8698a3b06ee33fc05182eb26b902560448067012a08b45178573267203648a2875b0ece1a0c24c87a5022108b60338089045a02545128a11263221ac40c8573267203648a2875b0a221b4c3b3868314b61b6c178849885d70cac1a2422d8112019c116856f155621ac40c8971012a0bac50f8a0b0ae645143b3868301b21b4c28886db0932285c178c3d90b02431a175c37f26721d6c2b78aab10ee1f74305827b0ae621cc3b58871102651741478921104e4dc458b812b144e0b945154095812a15bc1758a5f14360dfc325883729c2290443983770f5a4ac467f42eb92e20bac508857306da15bc98c887110e6204c3d6876b263e5174051828f02fe) (ReplayFast.packedGroup 6 0x2e5c4c8450d87220cc436f850c8d47191c25386a30b2d1be6569885315a91bce4d58ace8de3112498846eb8eba40a236fc9b50eb90afe1ca81ff057d1b4e5608a588d970e540e0891c87db10941f646c5871a0e1452a46c181b22c0a356c139229d16ee2c58449129d059e0b385bb179e059a340c1ff12b119ee01e93948b67363c4c494e91fd9149ea8993bc8953257c254899688b710e431441ad93a63e4a05ac0b5035a0dea22bc31502f106b60c681ad0b660e2427085230b2214dc2bc8527264e18bc79f81490dfa18045298a55149635fc36388b308b6115c93545278b66064429195110cf60e3c2934601827a4eda2d9c4e10b221ae45f285370a461d743178cbb0326298c52c8a611afe1b1c22d887d0b66220a0d6c1ad06de48d40d68f3f031a06b40c884e1029219ec1b7932709c2148c2c885370c0204f43738ed71e7606ec747467b89c205242c8927b229e26444cf86e70a6e3b5c330c6c7273a441476a41ad8326063435c8be514b2198427085910a6e146c53086c7035a0b2c3a3909f072e5152330c37714be11ac530460194a2294c2358a4a893b1c942c7849c87571b9c77540b58c0202d41d586611e7e1c2c1b7819102a202f40c68a7f02f22a045268af90c7a4a0a330c36f246a3cfc077c18d01de285c53f8b9714990eae05a8601031a06440a8836f14fa4c9c538846b14fd03be0c68a80816b180405a9327004502d6011857d0c020dbc1bd844d0cc206340c890fb131615d405a81fd02fa15641d589a10b1611241f88df70db2198c077466f8892162c8908df707de199601492488cc31134011818d032226744c5899f21f6028c31843ab86de1c941c987530b1a1e544f683aa8c6307f413488c505a118060c986010b91185e363826328d1182e0c68a708c03179c011424783fa098c12342498aea250c05f9314833f09244a187270e66194c0cf45ef831a29f22f3cbe50d7109261bb82488b93063452d44ad8ad20b44256929e8b6f0e4c93845b3902202521bdc37b031a28821bdc5b30b6e06341bd8591264e514c79f8523004628cc5118a2b172214dc0a486fd027a3b5a2dbc5b306f60634517836f264e28c42358a288b67064c0c68a248b5f2a845959319167d0a76360829c89df09bca07413b82761b9c2774557863a5122293c99f0d8e039c18692708963157ca3144a9896212a453a42a38dd242ac81890da84db030432b892504d907761b4812b0546077228ac0bf021d1406364871b10ba217c40c886d24f9137655787cb29a112ae1b994fa85830b0478186151bd63a347b941b1a39a06c2242c759061d06f60de870088db0f0c88e42a98aea3daa124c575055108a69da81f78aea08a20dec1bd049217bc0fb4469a906086a20cc4191a3e3d740f08efc88cf160ca80445988221162232cd5302be391a20cc41903aa07b469944199f42074c6c64411883210444fd44198816105c20c8d6088b31dc46ba444f83fa22fa212c087010a006a210c5df16dd107ea799036817302e49c443bf877e0a041358b0a877f2bcc1378b8687771db446f43b18cf2009a1cdc25105e50df61be816b02aa34221becd5502a63ac21b2c3310522544c3118b750c061e72190c52b21e50c6e58781bb16c50c6630c8bd0862f147c07342c19f663cdc78142a984522552139c33f0edd06de28f88e2836306dc0d88484843b163c06c821c81070fd40414229817e11242a58922843b1a0c90d42038fce0c2a100cd19076221e2073c6e1225a3b6204fc0d7003501fe373831b027a346487e851480fb080c9f440678b8219ba009c20125d1001e0338013000e414c03e8573013e24841478573124229d44cb84af0c2e18a4048807f1aed01f60738573013e1384490828f043a0a3c8568f2f0082028c1b98573001201f409580a3045202cc2b783c50632149c363864309b6203c40990c110e24d9c96d87df0db62944520879d0b6601c42ac4229894a0f1418c89a90c86286a03ec4a502562a24470807d0c2e25c41148a31072236940ff8b4e8453199c1398660843b42b40958f2f014613844ce8887132a01f4321899e81cf2e744d08a8b1e5e028c2b9809f12420a3c54686430631027e829809f14ee026c07390ad025603a61c688b881cf027c5ce8a7881771b241b58b50813f15cc8e890ad02562e7404d821d05523cbc8568b9d058201041b980bb121e027c1c88da503fe222c4d1409f81362e74856812b043a039c370809f1e7e1bf40a4800b0c86294c518813d04e63a8a04fc573215a037c476809b173a04ac10e80e709560dcc3708dfd0b0e167c0748539107e027c216869081cf26344cf40bb9e5e42b45ce82c10452026c095821d00820dcc37080e70722369405d813311b217241df82c5289a345c5ef8c6f03ca223a05dc11f298a3fdc90880bb0cb216b437c8c6f198a1a6c65640e7973a42b42b98f2f058208bc11480b301ce0c5c2ac93530b0e15cc2cf8df70a72113c55f83e90cb2018c2eb843e862f2e7407385871e5e42b402083730ae623b409980df0242047c2ab856106be113c1c783a30cb216b42eb911903650b0604d812b043a010432e839f02660b044b882a985522a22160cf3f0dfa179a10eca8b151a15bc32186c71b32437210cc5850ae61682003c013000e414c03340078026019c10c8007043a4a6c54486c7071a))) (q (q (ReplayFast.packedGroup 6 0x1d7436486d5212506460c8838303ba06344cf439981b2484c36082fd249908ce06c8566838711248d641458cf20e62050c37921c5010e1bc80a10cf207fc1ca882121de070c021814504650e662c58de501ba44842ba84490e664ecc1f78561018a131433240e78892162c39994dd0cdd02a60c6802503222682012c7250152039c256837508d60e6401281ff089a1afa235c0b501cd0bae49c85088153039c0548be5012902a607380a9032612b485c837505d61b1423586ce81cf064c07380a9083b063451b43f983ee27821dec2bd14b50e0e0c68a6085d706444ed42d1824204ca0fcd11d10461272073c18d032602a407381f9012a1c944f082d103ee296a168c0950d4227820fcc0a90d71039e05480e682ef1d8428140a982ee02a410e8094815307e40bb844d06e21d9c34183bd0152245a0fcc1f9031a0ac625682a38322263a0fcc18d03f10a7601193fd053a12a4380809a83f305dca2981f904a64ff40c8920b131507e60ff83710e4a278c3b38683077a513c4444177831a07e40ee844d013602d4a2993fd217212a40c885690af205dc4c741f9a8a6077415881dd27fa15a42be819113162464168863110ea028c40b90fb07f10776993809482f7473479e817a81d719e41d880d901d504fe1e2828e80c702fc28a8063022503be28d86e109b9039e0c98a60812b008c0c6809514fe0e0c0738a7d027e07e204ac1f9031a07740738373012a03bc1518a3a81df063414e80ef03f10a8e521846b14810256073818d05d607740fc8353061a0254073818d053a15f401182a30e0e14c430f41dd83f2063405a80e703ba28ec521813f14810776073818d03ba0bae53a818d14ee146c36488fb17350776073818d053a15f4151870705d60a8c1b5872103f2063451789d714360e24364886b10e221cc0fe864b0f7a1eb43e681dd112d0bae15181f9017a1a8473342a3831a0a742be8a890a36129c2cb882f0ed21b3444c40e7812a514c0fc409583f2008c0c680e7012a0e0c53f813f14f9039e0c6829d03f2008c04a8a8101ce28f405a80ef8e7603ba073c1f90046063453f8383053a1f7c2fe836b0d9221c44398a4d0f7a1eb41c79271061a039c51587ef142e192c44b81a5083a0d1c0ee40e783f2008c0c68a7f0bfa29341c79271061a0a743ef886b218227a433188710ed21b2414f85910daa148c29b8fe30e3e098c30a81e7142e1abc7a9822715d902560fc818d012a1fbc25685c905d607e404a87ef095a12ac0c685c90afa008c2c8851b0daa14dc26086cd0b8a3d4c0d28a1c812b063405a85c901ce025451a813d054502560c680b50b92008c8cd86fd0b221b542918537012a1b2484e45c9853a28ec53c80bb14ed039e0fc838f24e20c3436980b5031a039c175ca4514860bac50640e783f20e3c938830d031a0a742be851b0b92130436685c501cd1b4e05a818d053a07e405e85231cce04ac3698a4501d2290a369c5c9057a1b34073c0e71519172651980bb1461159e12a921283f31db42c8856726ca06340c98a590ace297c2e4857d016a28dc3b78a1114c2146c0fc4567831a064c52c85670b921db42be877114c21d1c25686d3146e21c443a88130dbe05da3a3ca61004a1d1c51b4771832617240c6876d016a289451b83890ede28441b481fd14c21c84369886b0f9a0a2c52383970cfa1b6c28d84dc8edf1d1c530476d831a064c5318a61071a063452c85670b92083c05d8a11105a28da3a3c0bd06f205e4350c12b05790a8e011818d147a29141518a348c3f4f944bd42c780ca044203ec6750b1e066c350807d0d5e187c163473d8d8e2a6a38bc395154d027e009809e8c170d9c96c44df8ada137a165c6e90595082628b82088277147c09d45c980461722190c32706410d961b78364811315b404440a9a70a02a21a1c6c9068512a625480068707008c30542478706091a317c57f23e51046288841080cf16c403345258a46525a1bdc37f0a490d4e1b9918c85fb035c5a9429d8c5e001a093c37b15cd02d614f80b4815f049c14e4013815e004a055c58b06a502a61ac82fc800702ac00180a88e0f129c0bb47018af205da1a7cd7f15c10c4e8c6834f06251bee1dd8b928627036487b40958afa159c366831316d21c8c6bf887d1106204440b80950b2d1b7e39086c70129171636685670e422e6c2e28be08d9f06444ea44dd864a25ea1ddc6cd064a186c1dd889686271b3418984dc892f035c1f484968d8b06444ee46858c961a12351c645176117be0e0825c8bcf4ecc062456590e21b3c4ab44df8d9e4a4c8b484de8a4b0e341c48af68a270e5c18542bd8a260af2256c56501dd0b2e46690aa81df0a7c2be818d032603bc25680b5142229841cc85e70046296429281f90596297a286c8611ad512b6077818d0afa06442c8836f246a12b479f93270cba008c29185370292143435186c514a229d42f7864b027a3b4a362c64504f23f82351ca1508d6286a286ca89143a1a8c53b44ad86de48d44cf898b06da45cc43a88172656148c14f80b5123212a425681a10aea163c341828f01ba2afc93640ef81de179c0c9818d14222984531802306da17243638b5087f3008c25483f9013503be0c68191053e164405a850d0d8a1b7c99380230a4614dc07781490dfa466c76b813d14a6283c52a820f14951b7e4cf95111316) (ReplayFast.packedGroup 6 0x522a3ecc02317511f5601194a88fa7008ca1f47d18046512a3e5c02327c51f0e0118a908f73008c88347a9804628623cec02311411e6e01189ce8f2b008c4dd477180462a523b7c02314591db60118b0c896b008c25a476b804627fa3a7c023177d1d1e01189ee897b008c25e44bb804612ea3a2c02315d51ca60118b128e0f008c5aa470180462d1a376c02316c11b7e0118b628da7008c56846cf80462e8a365c02316fd1b160118bb28d83008c5da46bf80462eda35dc02314b91ae60118b788d43008c5c3466f80462452333c023153d19960118b288c63008c4e1461f804628fa2fec023166117260118b1a8b8b008c59e45af804629ea2cbc023149d16560118a868b23008c541457d80462a122bcc023135915a60118aac8acf008c56d456580462b2a298c023156d148e0118ad88973008c25c44b3804612ca28dc023133514560118b008a1b008c58244ef80462c2a26ec02315e5135e0118ba6898b008c5c544ad80462f02251c0231755125e0118bc288ab008c501434580462c3a127c02315b9083e52080231672062c58e8b9d16820e340c489c5264e2cac1a28aa1167e16bc435820f21822ccc1279366868b008c59c929b138a0624520424f80461b6c59c85851e5e42b41b980410dc62c541c783450a6a29044768133236200240c482971fee49044e2830b0222131c287824f00ad0d1601191d316710036006801915fd0bae78f879b1e3508b611681e703da2f2a116cbd703ca319a0fcc75b215a1d620e1c18b01d504c607581c313b903ae09880eb16e504ee37a82ea8263008c5c48131045a2482098c023026204ac5308b83095a2e240fc8b7d0ad604e42608511094603842b9929b02760d1432e83c319c6135c40a880308aa0ddc58b817f092e098222ac92b0dca3b82098c02314c22e240fc84a301c204c494d813b093a0d1432e9197163e24ac0968e6e83f327840118b8908aa15c405f8be503f112b60118b890ae61312116c0230a9e2e244b4822d0a6a14bc8ea80cb171e04d436d8b208947008c5c485730bf2248422acb8f08aa2e0a075c023171215cc1fa84ad16fa03ac57a929b157604c41e883c509462e348a29339247a14e40048511171e137458b83f101ae11ec30d82631f8513765308583071224ac36a8b1f1f8e0c9c276812d1646203c72986db218204cc8d889e9098e09040558e0e895b0fd4098824881d7008c1fa8b8925362aec0988b7d07a20f142518b8d11a203aa251c6870946191c32e904888ab0e342568883260504ee0118b8913ba15cc4908b8314c204e422a813b010a4dac58b832f12561b5426e4455804616045c4849d13c22c7c49586d516fa04b47308c1708aa394a09dc023171227742b9892114c213bc4768be50276008c5c4857312422e0c09c929b0e462e3c2fc83450a2a143209dc023171215cc5f28b7d092e15ac1bb81310032433c4908b830982298409c858125361ee440d813b0a2b01ac088449780462e242238587092d04ee01184c117124c34317813b0db62e3c5a585890d960e5c9438e790e9d14360118b8925361c8c6108b8f0bf21972277c0231706298409c8b8913ba15cc58b91bb09de2c7a22ac56b08a904c60118b890ae6003c00681311706156458f8a61119e04e4277c92b0daa0c9c26ec33b1d65070e0c48a608263008c5c485730b0a167c0118b89038604c424e41c380462e2429a8b7314c22c7c49586d5025a070c26e8023171215cc2778f4b016e06244ee44ef96e6012401d804102a635941e2911d16f913767148ecf009200ec760840f1a15070e0118b8914c22c7c09686d5125614d45b9857309fa13d400481c316fa22a41e28e532082412c01d84031ac913160119145171112b640f8a61027218ba254c7270e520082253c5dd0c45085603483f284272dac10982151b45127e24584f6893b15cc9b8445981824db2208c411051d106e0118a9f25262b6a083d01b020e3ee2208c4590822106c4fd840f209d106e20d849e883f008c36a841e890b008c3dd87ab13861d144d6446d80461212235c02313864a4c500444d80464f0220ec61913490a7614e8abc877b271c07489c88707010c33c80dd154d0d165c68abb0c8e2df2187d3e50a190af62c087210ada0d12158c6e1071a2c8a157c02314010a8e28b829da2d2022212cc023167508262bf820884a7008c5ad41dd8c8a190c55941c58256130428b82ae8327145c04441918d76132a0c6c9eb0cce2204147876b095e13ba077c023171102d6011830e812b008c5048b9d1401008e0c98191016a02540c68022815321c4012c7bd0941008e0ee8023217212b415180230aea49b409590b903ba07142b28b9a804703bc0ee8023013602a40ee80250b220a8c79f85370a46466c37e8cb9095a0dcc8c6839103fe50ac4779335273e222c059825901ba1f0a054c1dd015103be0c681dd04a60a7407790b921f621040e2429d804a1644a6082b081df077414e4095831a1ae404a8be5146e27840958df906a206440fb83bc816b0e0c0c8818d083a15d49368373104a077405a844901de113404d40ef883a15d40ee926d02560af4077444d8b1604cc06f86ed276510760ee80a901df02d415140a98152008c077809a870702d420e86b9012a27840958575017e0e0c2ca86b9012a064423684de870702d401281910b22)) (q (ReplayFast.packedGroup 6 0xf40894217875e085c34387670eb1085e79f8217041e1fbc99384ab0d921ff43ec865d0daa3d8a10bc617074a3cfc1a6813503061fbc99384ab000e1f9c36a841b042e04e446885fc842f001c0d28df102a6053468f84a101fa1ef410b94cc88371b543f3830d072a199c20d836b10e214aca61812d0f7a1da438f8289056e079c1858e0318da00721a6c6171e7e18bc0659327000e23441a687e70daa06dc29b8ed4869b4c9c00387ef1e7e12ac17b825d0d5206dc29b834c8c5f185c1d292351e7e18bc3f793270956194c3f38721115e1e4c43686fb0cce4a8c2b246fb8df6069433247218daa3a1237dd31b10d61e4445746538b8a093c25186c9034a192c74284211d0118be17b83b08c5718ac3ab8755178918ae24b87530e9d084e1098da88c37187c2be87a9121a164230bc39524e117362b884490b99078e30b81e31e1e07c47ac41e383d6078c7f346179f6a40ac0f38f228c1f1a9c32e4203872a080a304c18b01dd15ee42595168aa3467c8e843fda002402c1fe8d4c8a8b14f429290248a33194c4a280288a031c8c3908496846323cc7bd41a986ea08c411a40b986ea02e40d4823192ba08c218fc31f0c3d09a613486c91fe107860f08f8703a63ce20f0c1ed03c23bc2124c04f1c5a1402111c2230491140620184b489ff062c49544e3867622c447544ad924248c220ac4e320250fde2198628861f10fc18743e9919e23aa187c28f061e182420a860e878b0fc41f4853886f7401480c845f1b6d0d3e034842f239d033e0679096861f1824187840f07ee35b2187cd61080640f2163c37b030d08662a892748377154493041318ae2529497a40a5826202940dd93390d8906ee098818b014a08641d489a5026e0624128836f22120c3c2a685730e9e13bc0dd82c71cce024c166852b0d8e0d3c42e84ac869f0e4ca55874b1d2613fc7cc42c78ae61d3c2b180a3017a1f641638522861f135c87c8f6b01464c2c3a784ef0fb2148c2b782c783fa185a10cc6a104322e02098c0a50316135c16386a117021274095818b03120944350929b157215cc098931910e2204c35089210e7a2dc2163c0a5031209441878f3f058e05248ed8573215a3cbc49085c323ca0442163c2c703120944052830f0eaa3cfc4d28137215a0b341a788d317721bf43638ee8869f15cc26b8921051e504c31483c50c363af2163c18904a2029418787551e7e269409b82c7069e18aca3c84d7063a3aac94d946d0cba0f5c757845d1d4d1066295885c858f15cc8568f2f162e170c163434f863a3ad4371929b0cba1a8c757430f8d8a3cfc3ac832f0e9e1b1c29584d70ade269409b85b7069e1fbc1878522869f0dbc277854503760d3c05e8e67025e0b341648e9311ee508c20c434f8fb2148c32e857a814b0624128818b09ae1404052834f0a3204e427085370eb20e4c197862f0fb21974769902106620522317c73b24e213bc198807f13490d3e0528755027214641a7862f17890d3e856929b025602244078813218221c498c834e814b1a8424e929b02562ae428c80a501d514060c5850126721a82280c36f075244244d2933900fe13ba26bc76b175e0e342808ba50a062dec26b90ad025622e45d645018a02474c26b45018df6140c5bd85010ed62ebc0038bad0b064a745ab838f217d1bee28885010ed62ebc2818b7b000e0cc45ab8bad026e2172280c0070a02140c5bd84d702722e941078573215a04ac43386fb04a1140600387e90ed62ebc2818b7b041e135c5d68007064e14045d290ad025615cc37dd29b12421bec56647e9831209423b5c4d70a062e745bd45038316001a0e2c18b15120acc1078007038a2782159cbe5000d09464ce888f0ed609445ce8a0684a309440a8813911162814193850084a3222c3b5818b13b609444e88b9d0a3a281a128c76b0316276c4458a0506d60a7c19390ad1e5e010412888990ed616148d882b320bd0946445829f0316276c3b590ad1e5e010444c812b06e6281436483270a06281c1c68583071e161428885351646279c00491b102661b6c26f850f052e3fdc1e2830b0fd227c402b82511bc9226626381328a071d54281488f8316276a445c88b111e281c2c18a051132274494e899c9133083c79f89da912f2484004488f9116276c5ce876a9117062c4ce4887850209e42984271910e14c4138877091131d642d4488784d209ec26e42ff9fea0bfc7f64877a696250242ec31d10b914062bf86e10a3e140242ec6e3070e1b1c2ab8273a0be09cc42e4875827218be6bf90310c5d219e0c4800690c346d43ca485789ee132a42ad3a1117a01bc2e346898a3e1a22379c571262d1a8e379864790aa191c3514855969a2eba222c75722110b4e1ad802d05a510462228410909f0abc28d863111e21e6a424cff30e55211e71e815f1a8121063638566907f00ec01c8e66907b0b240bd446588ca05ac0b08cf0905f1dac15786430e8d209e1bb89549047176c2f086b4883f1d843ea841e903f4dfc8ef481b89ba06ec38042cf859e1a44349869b2141206627786430a29205e77b81d91a35205631191612871201600493b28817102c147447986ce4b5a1dfc40f08f1008e01183be8637008c18d40078046001a400c023109d06060118180819f008c06747fd80463e2a3fbc0231b291c6601187188fcf008ca7947db8046) (q (ReplayFast.packedGroup 6 0x11540ea81a3004a1e5443590c1227a1d1c4f4866326ce1b6c28d8631064e0abc36483170136160c438876910261ef43c8836b07121b5409683210a520adc0f3828f18da1e22012c1d50346213c01280430af1009631882af0d920dac28d83130ac61cbc438812d00490c4e31882af0d92146c936812b09421ef4438846a85170a2c0eac631055e075428d42b18b020ac2171c38705c50c4600491a30a7216141c78373104a42b42ba84490b9a4ecc31d8899117a0cc454742f79bf20d441fc42e7865e5232171c31d0dc6155c591885f0a7e514216ac32906461722139c31d0d8e09cc38d42ad8d36429a152c84323ee184c308860d0ec501c60388dd10f061d2499e424581760912126c56d106d02ee05d824d0517514c0d1424d8ede07561b58327291902ee4308345048a1dbc19383730d920dac14f93270a2a15bc3ef8df5017621c43a2850d0f7a204c3b4838f074e1b54096852b09b20c8415b84bf03aa079c4cc8f76848b13740c5876e846720643b6421b8d9a083a0c3c36706da14c203fc07f0af903de7af81f31a4101fe0d1821b0c1201fc0c482ae80ff1bb41c2813700fe09641458311075e442ca29876d06aa125c07b82e30f8a2994576856681ef160c3b686ed026e0e1437180f70f921f1c3cb887f030e091439f407f86de1bb409b8385246a442424b876d0b061b8c554807f0f921f1c360879710fe061c39f80cb0cc6261210dc21b13b2070c10dc1a30ea61f6c24b86ed0b0604dc18e86e303124d9c157887d10fe220c3d587c70ed21e5c17482e7030e14ac1a3833f01961c6c38e81db04361db43f7884103aa1a74087421b84761f2a0d1c74f0436068c4d988f10b21086e2c88233041e469412882a50b21069e1b681a70c92086a0d1c1a3049a0e3c938424d849a1a82152d3270149096e193820e834716440d1823383161a820d1c64d049a1a842c88331041e0e5c18691a504a2009c3a784ef06d61b241c4932722161ee42b782330fbe2bb405e8f6b10d621c40fd83591cce15343d787bd0ed204ac991894706420adc36d86c50346079c17b8830849b062c2c842338a461ff4131844e846338ec34a8e3c83af054c6784027804e1ffc0eb41f98b6225320ebc1d70722009c0fc86db0ff24c9c93887ef061a08c4119825b26ce1b24126887e84b71b24351914d10e209363b492a8846708c43f7802706e63cfca7d93270ff2075c12d82330cba2b8c323824c84b708c49938007004e15cc1c892711e7e24841cc423383f21b6c9b3887f0ed221f41c6872303f2009c1b98391221649c417c825b03f60c343f78f3f29f6075c36d919d04660a9428887b7055a1c6a152c39124e20c343f7802706e63cfca7d81d703f21b6c8ce82330a220a9438d425b8722096c4bc8f428463009c856812b072249c41869327000e1fbc88587f903ae07e436d84d7046218ac56f8369034a4d9c43e87bb0d9a0ada118c36b0d9215bc397886b10e243043b4871b0a22147c9b389a70b0a2eea0ebcf3f03ae083c1c8802704624c9c93887ef0ae62e7432e82a7000e0c34551861904f20c647f389210c5108c60138b9d1e7e075c1078391004e07e436d932724e21fbc32e82a7000e0c3417d861904620b54552834f04f221c474e876902ae1c7216ad3ef03f108c636d887f0ed21c74288919c840f12a41034027804e075e0fc839124e20be41d840938cce4c6433240278c9a009c04982d5004e07e495986f51e7e0be41188deb02ce18a491385d70872186c0db81d6804f07e43a0831305f2009a189c1f90e820c4a1ddc325065e187a101c8a7111a076445141f99e7e080c0fc825907761d3c99383730fde53ec32e87d9049a159a1ddc20303f20b5424b86170afa3cfc12c83730fde53ec2b381a50776234436042f786e60bdc0a081430b7a05e436a87e7236220fc49643bb871a0c3409c86e117a23c5474381db05ee3bfa101cf3f136e07e4101839b081e2f14107932706e61fbca7d90ad071a2eb456f812b0daa0eec0d2852b0d9a15ac5cf8f530b4e14d45dc440f87224ccc222420384060e6e9938006840726dc0fc861704063cfc3f781af061a1d941cd8319034a08ca18ccb4306322cd21cdcae306322b52101c61703f23cfc10183998c321a1c31486d507322c9404093270fde42b432e82a711da49046c44399851e186418688df025a1b3442f8e6b102223b492084ed210e103c6c6434d9fce1a2c7f442318b663cdc10bc231288a073c49e4203869a001a0fcc217075e1d5c30b89b7061a3cfc3f78f2f264e07e42b9865d016e001c0958203041e135c1b586c90ade1f7c43887bd10261da415b839b0d462d441cc439b8daa46c47f88ee102ae4a821ccc4d70c961be44908a9b1585080e30b9327000e0c34101836b2919080e10b9327075e1d5c30b87ef0cba26dc0fc8f3f054e002c101886b21820e64552861904f23f9c8ce845b24250e663709327000e15cc3f7830d1e7e27a433180d9022209742478921292a2a72101c0d91e7e085c1d786170fde4c9c3ab82a70cba002c4db834f0dc20e640fc812b000e15cc1d2811100f2080c12e848f12422af454e43998a221c144d3872d0b0a0db454e434f965e4c6455242038cc60c344f4887f0f1e05cc09a8183040630141cd434d81b20e648d1886f24260d3c4f24319871a0c620d7c1af239a) (ReplayFast.packedGroup 6 0xe941d9875c81e303e4782800504920f6418780f104aa11a4241c0fd1b4111a61248f0d08be11a4143846f87920002234c2491e1a3bcc3f091570be610541f0ceed00c20ed2078c0f904920f641878f0d1e0a00142348de101e203841f083c9030103c6078802487c303e412483d9061e138478280051e1a11a46f0805b23fa368446587ed10161054070818107c21a542298f171e1e02f43074469882a13841248f0d0be603f46d08ef30fc211568ab83ae81f3105421a84271e0e0924786853701f2115412482872599115668880051bc203b40128181021a1a549a98f0e81f3105421a8d11084e3c1c02a82491e1a17cc27083bf0fda202c00283c903461abc1ee935301f2368220ac2491e1a10546889155000910561248f0d000a4d5c4b18f051e0e47ac3d28f130e063c52124c2491a2210e420a8f07000a2bbc3278f04849300141248da101f21054783918908663c1422f845508d2188c2f692ef08d745d41f04469882a3c1c8c482491b4203e42198f0508be00c42e583db08af115c3f2445b901601ec1ee4249882a3c1c8c4845508663c14081845b02a605ac0af8e751e0638ac2a185c31dda37842ff824908ba3c3c2eb881488b700c48c480550106001c3ba845308af202c1f04455882a3c1c8c484331e0a040c34382d308aa3c3c2fb890888ab1a1c8c483dd22ea4bba20ac42d082a344422a8004882b10544468069085a115c198859b1e2d115e034842d24b9115625b87731e091056216853c86bb0d7420a900d09d2409a20ac4e50829112e22587fb0905113e3889279268e1f02222c1890b29066603484988237046c0cc4443831615f2151c2a322e5108e36593030989106e0d186450a62062c3d444178b0e0092209c6c7054d103640583a6880724ac0c791768803258c1b4904a87ff3f347c381cf1e710ff636a87e717ce0fee4818b6c87f33d4c7cc81cf1fc50fd67c28fc3039e3cc21f0c3f509690f7e1fa84bc87bb0fd425d43db87ea45621dfc3f507c10ed61fa83de875f0fd41ed43ab87ea0f721d3c3f509650a3e209828e8747129414743998a660a3a1c3c4af051d0dc61ff828e86d30fec147434f882e0a3a000c4010001092620182488277163409d400d86f20032102c1ff04090d362c58518867b10346ef43119ce221da178c37708ad0b4e01883be8597181c25340a1817a0282033c5bf00cd0a9e07589dc853b0d4416942898ade0bc213ec4a9113509ae2548442849705340b08eaa848b15cc7a5803b219d080685c8006837f091409341b984ea09ac3b8418d8c1215f209ecfaf1f6a1a547d940cb8e32009204cc1ff06e20e441af4077813201dc04d4099a6724c9c2b98f6b173a0b7c37e8149215a1d5c32e81370dc60c741da936700163ad443f82a70f8e0b2475182e9039e3a1a03bc089031204e437484e105be05245ce86fd184e0e14856812b0ae60dcc79790ab1dd621fc441878f0f8e20743b4879710f2032c28f831d0d4a13c43f1817305963ad414483d900f206e41d1835f00ee45dc04c8558811306fc3438089031a0b7c7978007017e15cc5ce91a30a220804490809b02921bf4855887f103a1ba42c1813d184e4ec42e642018892468c85c8f2f017e42b4020857306e62e7400485cd024214e445e863b10aa037487a91b9095a4c5a0dfc18d0112001c85c905314362bec544418d973a0d3c0c68b9d1e5e001c05f89a1011215cc257828f1242026c0788200831b2e74546856d173a3cbc00380bf134242e450f82770d8e0d3c32288c281130a741a680071e5e02fc85680410ae6468c224808900120c444c88539031a18ec2dd8a228113001c8d18511053a3cbc05f90ad025615cc490809b037e022452941bf871e3cbc00380bf0ae6248404d933b2346144414e834d217242b409583730dc215fc1fa8587000e1304044899f143a35fc13e887f110220743d984eb07b21b642e380cb19be092c4108a31037e3d0c12b8f78811322e404486c70ada0cf440992bc853b001c85c8f2f017e42b40958573173a295450f831123462484288809b053a2a321a6cf2f000e02fc5ce834d069f414c545434da0a6001c856812b14a2468c1c68a89062214d445c809a868f044401242cf859e1a441a3834c8693169425643478d221a3c34a8fee867f0c3c24886b286631814196c49f07e50ca6196854684e70a3c458833b012209ca192c0110032023a191c6130c0e0c3a190c273051d0646211849f03210c7e09c8b80862711849ec42d5908e0b543458d3b02be38e216acd4302be38fa15bc629061d027e498850f098e027a157c5e122cd00062598801101200042e740bb81761db2146ce4902be355a145c5870de109ce1fe846f1a92100c7ff408181020a3a0dec2d5063e1aea0d8c37b1b6611746da402593b206c479f8024836327640d882af0f3600940de87530346146c18e82730c3215b4363852b291a21241b6863d105e4e0c2bc42738b6e06c20dec51b037a1b6c3cd8385055e04dc0eac52b04e506f60d883930f361d2c2c681510fee05241d541b188aa0abc2c1879b253a146a012c9d9109e00943ca828b08aa0adc2bc8631055e1b240fe83690e460e240ea838f06e61e7419281a504c60d2445f846905120a343a3863d0c9219042588575249206c400280a30972121440487a30f6206f215bc46b0516))))) (q (q (q (ReplayFast.packedGroup 6 0x10ee5ce85731ed610ec21e8ab4887710ec2b98f6b0bf219742b98f6b10a61b1c36a82811fe110f690585731ed6214c5ce843b16322a74593827b0ade0dfc46e847888770dec2c489a7049b08fc29c40a58bf2093410782b317ca0292126cb9d0bf22e041bf8bb90ae63dac569827504990f861f08d59203a46248aa90150ee640ba214d1550791105683084612099103620a840d096e4d5c6a84415a00235349849016881b35248aa900287c3356480484b720390f2603c830f09fa054c1d8cecb096e3af21d5c1531db50e9e09f904686f715cc58b437186e22bbc8c48d6686e335cc25b9042817702ec8348d7d24a6412a1a3d357261235f213ece13030609f2189d083096e3622186d357261235e217ac6cd16310a4625b8a6720a102ee05d90412312359205dc4b70175014e02988d283630dec18981b083bb03ac0ee82911571075e0eb815f029a341a0ebc1d71c4d0a46322868509ad09f683e906700e63b32067ce711bde044a00bc5731e7e149429e86d10eba005c31480ce802f15d42b983471e7e0dc4292853d05220e9c36883ab00a21d747f2801705ea1bdc37782f904fa0ec40dc427d817a195413e401786e215d42b983471e7e14f418683770a9a153c2848143028216f4007801712710eae3ae9054874f0ddc3c28de720450dc62b98f3f0da215cc79f87d10a4a14f437543478aea15cc172c00703120092028c13f0d71005e368875d0522162c292853d2052005c8c98504802f42047f283ef002e37640288d870046124425b857b20a9005e01f867b20aa477c9ab9096801f162c0078017015a114406982e500a10cc60dc84dd04c614c20e0c39501b20ec433c88c903821efc2ac41bf837e1db2180c65d0fb23fd217dc39321d10b0680b900106d2402a15ac1a504c60b02156c1370dd90a967e48fd124a6351a150cd8124a641aa145c7530b5109de10080890b5e1ea41b980070aea15f41b692ad05450996037833080d715c4088811300d602c42c3844929ad080e10189330a75071600381a304ca063c34f8a5f04ca063c3928007237e09440e289e103ee29f2132c26504a246fc04481a284cb068c0448735000e068c52f85710eb607149858a7c84931a6415641f583fe0e5486b89a2831f063c1008a1e831f2a340dd8a6306fe07d4545818f13420acc3c08a4483eb06ec53182a1151a15b40dd8a6306fe07d45198265106e0acc52241f58b2a0a2c003410d84c604320efd11d238e459c08941bb811216520b1c2790219049e28186b8821b06940184103820a1a6416940f98bee1a4c02740f1824a508a076c2770312063c50840e3833a17342e384c903bd02ee6b88aef1af9020e05d812680a71b9c3708b6680a3038c08680248063007478580f91a22020c017c03101f2344400e8f0b02da00ba018c0f91a22007402880531cea3bb401882a51e0500c607c8d1100a63bb402a8f070c26014473a801d1e161c4c3868f1322663c52017c0f91a22007478580311e1a03b478a870d0e0a3c0c78980f102063c1421480051e0e0c043f98777005d040e00e8f0b01da3c543828f130e1a0d1c78140f181e23c1c00380311e1a10a43028571003a3c5c90e81bb08f903c600e8f0b01da3c543828f131e2e00c478683d9000e0ad42e340ed81da3c1c003845300623c3407881030bb6489c0028687075610343f6410381f2007421e40ed80623c3400e8f0b08523c1412480310f6a3c32018c0f9003a3c2c30a87150e123c0c78a80ed003a3c2c3848f150e1e3c4c30a80f900621102027c04f076903e607c801d1e16058c17d810303ea10dc786801d1e161c3c3848f130f4e3c5217dc0f9003a3c2c0b78f0281f3040c0fa84371e1a0074785886906e239d408181f508563c1c21b8f0d000a007478582a5000e3bb4229806101f21c3c78b8f130e123c5417d919886e3040c0fa842b1e0e10dc786803f000a0074785805f0e1e3c4c3848f15112a465c78784530d2a20020fac01d1e16040c0fa84311e1a1c3c78987151e063c141a3c4cf245e38aa0facf05003a3c2c0fa8249899a3c4a0facf07003a040c21d81f501e20ebc3f6880b1e0a17641248687269d09260028103074e0f7422f848310b507d600e8f0b0bf617dc2ff8f151e223bb47968f030e263c4c15a8f1682c7058c7154103803a3c2c0818f0706e20012081c005003a3c2c205834f1e0a3a0c78640f1803a145c78540ed90724b32041ca670009013e8ba83dc80631794882402f805e040c012402f81c2020c36a802f059a38aa00ec2491e1a186400e8d1103ea105400282491e1a03c46f080ed009e060478384271e0a00c41a383dd101a1ddc3f58e7502a6020a1a3c249259903c61a380f11e0d0d1e1248f0d003a4b3414381f5275217c46888415000a015407c8453076a001c22d87ec81e3007412492cd1a2207d420a80051e1a109c3f58f051cea00c40788453228e485c1d3401d84923c3420a842f1e0e17cc00e853504aa10d4782800501fa368422f8ef30fc2455c237828707c107d620a801d0a6a00141248f0d03ea10d421782551e0a3c1c0d980fd050e36841e4845f000107d678182491e1a07d468840f987922002078c153000d007620a80f11e0e10bc688800504923c3444692cd03ea3c0c00e8de101da0d1a00ed1fb05f2015c1ca8005050e00741e481a30d66) (ReplayFast.packedGroup 6 0x27600393370a6a063c13b809b040235fc43e886d013a090c0a5409d94c22af45084063a66e13845f29327017e27840318113025646ec19d8435239218f404e80e501d203ac1048a4281cb22c436a818b027224ac759409d831e039446b809c81cb01445f28497078e171204ec7c1088e08643ab82bd038501f6a2989d900a30144a29807d013a0ecc1cb80ef0b1e03940dc832b0a6e02dc19c8fb0813b19d40e686af0f6a066c2c7941b00fa05fca29805106ee1bfc1ac85270672027403e817f01de01440e08537016e06e43638fe2839b01f40bf86750b1e01441bb81cd250e070431a820b2716479a0e6c865273a197c22491210aea0c1a0cdc07d0b1e01441cb874310ca4e74a0292f70cbe180c224857504d503bea29807d013a061c35d87d101de1c041cb88930cf903be16f80ee82ff01f404e9453030e01443f386d50a6e02dc09d818b0d96172409c812d1daa1f3c732413b8b5e001c2a082a2825f23fc93340ef813a01443fb81490a6e02dc756833517ca001c0c587010d961984300407d8e16014405b853700fa05243fb87d106723ab205bc51711c502b609f946480fb014429b80ad072e1a1ca29807d227a066c3a688e5017a0c4446087b8815b0e7405e80510a6e01f489e819b062214944608126813b110ca2980ee80a31a1c028940100fd014616280cb105a0a2c16280cb059a1aec29586c706ee37e435c856f0b1a14c4325931b10e221cc409880304c20f0c04e805102fe02b405b812f26e2153c09d81cd05260b5c19c949885af0ce459641cd815a0fb42de412f825e0fb418a417f86ee37e435c817f13ee05e4460810f0a9e04bc8f8862112a607341fc409d858a0a2c06582cd06ee37e435c86c70a624c6c438878f0d7614ac3e8853d05ae05e4089810f025604bc03c842502e6027409b92870e010b5e162828b01960b3429e83771bf21ae436385310c964c6c43987ad030e028c05682d7259204bc18a84dd084a496a16bc2c50516032c16683771bf21ae43638531263621cc3d6864b030e163496484dd0cee03942d5948906720b5a130c4db09aa04ac2a4826102f10b3616283771bf2140a145c2c507260a2a162d45328020b143ea80070c3e165c2b692dd0a822762162c7e70daa06243e89401066a151480d84e10d0e19d41f283dd206a404440385f708a90ac61ef921707b5073602b81cc83270094003809520a60944856812f1e5e15cc1b7887502a22484a0994f71e7e064c46c83f10507024415b4193804a15cc49093a10cba526c2ae91150c522a6204ac025173a27d4003852b0ad600948298251215a04ac2b980950d8e190c39588711026064c26d8151124204fa0fdc00710ce062c15380cb000e14ac19789d5093a04ac3638283082e15cc2d0892103f6026a141c0cb093a001c0489413010204fc6a482cd1ac907ee363856b0562064c4ef88130ea221c4952825081970b941bb857502fe028c012919526e242e41ff81a301960a0c0c4857d0f5219141b6856d0e6221cc3d68835109a07ec8da89b507224f0c16243ffa32a3cfc1bb8687246a01fc22281890f522bec2cb43f58c3e06943d4426988ca354c2e181531d5d035606a826887c735240af8e4087470cec2064387870e05ac0b08ce8870f34dc0af8e3486a715c49274343a0ae229484142f58d5e0b3c0d142ef910e068a163c2c705de41bc577908285df4d5c1b49066858f415c81f896320910ad61c383a309ad092e755800702a6092c6a68e4300d20462150c2a12099018603083e284d309a482442ab891214e2134d06724a635e2126cecd02a635e2120c39904771b2415542218a062aca06ac0d515de46246b140d5a07e12dc6b740a987ea2bbc1ff40a58ae601dc054806d0d0e02947b5865d01aa08ec36a822116122b5c59b864704d22ef2110c0770476035403680a90ae63dac1108ac9153a2b54a818a9284774674126837a844301dc06a85731ed601b405482210956058a110cb35164e2b941b6846681ab46741a980270a7208fc1bd833681530d0c99380eb17ca01b42b98f6b087901de0368687014a0882036c34300ee0acc05285731ed6038403680a90dfa03543ab840f02923a94775889d04c6216206acb85168a106415340a980da02a41bb837b17ca0d0c05285731ed63cfc55a8b8516ee03ac2b686c706da192c12082ef15e2198c06a85ee80db15cc054937102563d34056812f06f62f941a1807705663dac0368f3f156a2ddc075852b0d8e2af4438881309b608fc09f406d847643643ab85a3059214e4212811100da085a11dc137168902a603b905306760d0c1598077015208ec8298b190ae63dac55a8327056909062b98f6b156a07f40528b85047637e467f8b77014615bc325931928d2160c177886b04821e4416342e38212382a054c077014a0d0c0548b85081e2c22054c2b300ee0d0c29580a915e22b943ab8373025a1b341d682e3071e2ba2054c2b3068601dc2b98f6b0ff22ad417a8b19025a03ac0548abc8687062c15940778ae63dac56980a517760acc0c58b81264e01dc26b89a51e7e009c1078b0708ea2ee2159c2b3014a15cc7b5818f0112296c50b8a7f070228f446e87f4814b02941a18b9d01d6062c53f4343973a15cc7b5843b13c22f94095843d0686062c50b43438c8a09ec0c58343147910f655a920b1631)) (q (ReplayFast.packedGroup 6 0x1f603e803101262d9203ec96703de2522015c00f0346032c012807f0056027c03e81130782030434c80d11a62073c028409f801e068c13780a3013e34c40e78d1d0bba45846c886931af1027e051800f019600943ec80a1001e08ca015c07f001e068c0f781e503b2027c015868d0d32001400785dd22c23e42015c0a31f023be40158e3302be001a04fc07f03b2079400781a30196009403e81130782030434c80d11df101fe00780cb004a01fc10b8761264e027a068c00f28f9027e05180cb004a01fc018811301a2074c04f8f7481a3028c04f8d408147003c4b09222813f003c0658025017a1f62049c1d103d2349203fc00f019600942ee807d22c2188c4b08113275601fc0e3875905f61d8203fc00f034600ac16a800680fb044c06093aa80bb06cca5c8f7280a334740ec8ef8801f032c01280510126003c343807f00c201f404f81cd019600949938707041615bc95180bd0e520174733409f812601f400780610d0e01fc435887110e6430440987691006027c4f493670d8e14ac331825301460bd430a87d30e3d028e86093670db627a4331868700fe032c01293270e0e15bc2c1838d0f220dcc31e82610a4204fa04fc86b21824b6c03e4093801e0184040c0cb0736009203ec18f001e01840658025264e1a1c03f8093010221cc03e409381960094993887100f902063d9800f0dbe04dc18e806101960094993868700fe1f1c03e8737010221ac1a2814904a61bf435f87911d460ba411e88788103003c06580250d0e01fc39b834500c2032c012932700fa21ac3c887690f8e1b7c09b87db06364fdc0688aa90b8a1b6c416824f0d8e091c1c58263027606143318c450f1101f6251856f019600943ef8241105a1712007c00f1e7e003c0658025264e027c03e800f01de02040658ab1004a009c0418389071e0dcc88594fb0d4e1aac049886b10e643043d680a3049e4c0c36984c303920ff2051c0cb004a0dcca7d863d01060db496480a302263d3c1fe408181960094013808306e653ec04040ef80fa032c0078025004e020c1c48501013e0b7c1b9932729f6001c040809310d621cc86087ad01de171433786670cca160c4f4936706da07f4131864b0bea19a436e87cd034e087c7eb834102360a22077c09310d643043c880810712043412785650b0627a498193670ade198c36986db05ea1ccc30a878901dd024e0408093254604342b2408184b204342b3400f813e020406582a7030e51c4065802500fa1d7404084c5218227a433186b10d66175c30a863d26ce1b6c1c684230f221aec3e88583054e027c26187330f120e640a285c9001e045a0a2c6c91fe6453208bc0cb004a0ddc5f282f1062a47c408b409f81960094028809e827706ec1cc832f0509027e04f80b9819620b4012409f8196009405c826d0776001c04f84970b8a0dac7b580bd0a9e15347338113001a00ec8d89241128e417c35f81278db625d204fc0cb004a02e401380830712049c065802504da1f9c1dd80830b063dac05e854f0a9a399c089800d025600ec8d8924101961b540038025062e027c0db85370bfa1b3c6e5907f08be137a04fc52f07ca144404f41278196009413680070fce0eec0418583062e1b047b580bd0a9a399c089800d007646c4920852b07ca027e59186db013d02e604087d10d761d7404080cb054e17241bc8025017a1b243438f6b02f21b542b1812b0a56137c6eb9093067a08ea040c0b900fa020205cc39d0e6a1d7405c86b30d6a198c31e812709a221aa05cc0b903160e740c68367019604ec0124127873a06341b390c281730e7439a818d06ce1d7403083810d0e02e46388fdd024e1f441d087d72182051400b817f1fa20fbc3b986270336175c7f284890d6105fe57791891f92193c6a3414589c2032c1f283dd1fa2201c8ab83af0bee17ec39c4127873a1d7422640b9873a1cd406580250eba18dc198913d0a0502060c5859480c31d74065802501021cdc9fb8061028a1f4c1338fbb1ef60ccc40d819f0a05020603087d3019600943af817f05de31c41338fbb0a96088c19940618196009409381a30ebe018435d8007050231c4114826680c3049c3af81a30fa61f6c0c680611f760a04104406181960094199806101b208dc050868106062a9a030c0cb004a02f4009820d0fa6008c1338db109c20f547bd881b0486000c3bc915700c23f441f283f10446020418a80b9011e351a093c0cb004a02f408980cb004a1d7405e913d0fa6049c19c89f910464612133c7f70531090e2b7860b0345090612793190945082e2b493190e0d08260c68701098a073609b8418828b032c01287370661039e9c686732815039601f80e4819b015c6af849881970624065807d0b2a465413b80070aea160c06580e1028a44f43b780e70f52099c06686630771032e0c480070892465413b858b0e324f0c065829f1c3643ec2ba88ed0bcd032e06581890c3d032e07080ca813b0274681416d82da26c20e1c46b076907062b884490b0e0bf44908805016106e648382b504a1066e7ee840b1f9105fe3af82ef0601052e1b882a081df0c9c12040e981d226fc281819313a903a6074850313a903a60128007173a27d4074851d139503a6012800706e60e3c4f9836b075a1d5c173825081cb0114089409d82aa353a036c535000e0274031868700d9) (q (ReplayFast.packedGroup 6 0x31c012800680270804009800f066a020c030801502ca254404940158026003c19a865b0106018404e8015165a004c1c19114813b0034009800f066a196c041806106f21d6c2c48917002a02bc0a4812326a2445a049c15902b605c40ae8d0c81134b3c0064083801a4a6c009800f066a196c03080830a6a026c36a808901ea031c00384ff020d022636a814922ee1ab47594083801a15cc03f800d2536004c00783350cb601841bc81ff0daa002485c8239081a3d2412e800d0ae614e4201849f017501fe8e8800c80cf4ce40064061801a4a6c1bc857311d205f2026cebb1d8a0da47654047a33a003201bc00d06f24b3a009c00d06f215cc009817c80570ad40dc80e8804b00940b6809c804b05bc00a4023a2260032009c00d0026030c8894013a362003c19d839506f2004a00ac16d1f19004e182835b03e9003e006837903fe42b47978391256602cc061801312f2008ca638405002a12340078f4306160a5c0ce4023801a1fe41bc90b903fe004c41d8f2f0186369494d8089215a376c17991f924de06248bb4013866e3692007c00d0ae6161448288970ac1003600680230026003c2364023809a062c0118037001e068c85c800d031a004c26285c90d72540c26e4023806e0de40658025017a05e47b58553001a01844dc804703e900360118397002600dc0658025017a00ac01392711cce020c576800d245e0d6403386f512da3c2428989272361019e00987e7009a003c0d18537036e09bc7f1402b8046004c026800f0ec205dc36a87e70a6e06dc84f40238026003c0118335083d008e01b839321d20cdc009c00f0126019c01180a30026019c049800f02ee027a009c0130196009401b80bd00ce003c04980230056068c3af8fed0b2653da009c0cb004a00dc05e801305e1019e03f80cb004a019c007888906aa00dc1ba80bd02f20b240e5407f80fe00da033c0370196009405e80b70196009479f91db016a004c01b800f00ce06a400a911500ca042a033c037001e0e4c05b8f3f00fe05242c691db0b520dd40d58ccb0572019c9eb80210b8219fc24340b78196009401b80bd019600941c9800f006e024c1ba804d1e7e01fc3e981791ed648bc57c82c90a9a158c31e94ab016e0ab40ab8137083a1b1c42440b7801e068c05b876d0f9609bc74540b78d8e00ac1fd8ea0816b00dc06580250182004c41382230b260c52009c0370196004c0124093806e032c01292f101260afc0304093806e032c01292f1012502860f38e9c8103053472f4037801e032c01280370c7a250c3ec40378056003c0d180810eb200dc32e8bda806f032c01b802501b2043c06580bf0049024e1c8800f1111020601b80cb004a00ac0078683043a197417a4037806e003c0658025264e1f64015865d0102024c7f386190345024e00782790345020604085670cce0dac026800f05ce068a040c0cb0ace02042988025264e15942b7800f0fb201340d18f3f0ad21b1c295831d251502060c5804d800e013406582a90049013600781a30afa1ea432280810d7609ec1bf87d10ada11e201bc00f0ec200ac0d182710c323fb2015c00f019600dc3ac80250056181c314804d20ee289c904404d8056181c02680cb004a009c0e4800f047e18a201bc02b0c0e003c91182cb009a0fac007802b0c0e188c2ed85cb244618a416580cb012600c47fa8fc90fb200dc22983db08ae3f72049c02b0c0e013400782cb225e488c04981a304de02841b2836f221241da050c0cb004a0cdc01381be8127003c0d185eb07763eec8198699203901360158607001e032c012804d012606f405086230ec23eec11b82ee8143024c0de804d001e008c3b08fba812701340158607001e1f4431187611f76124c177404d809a0cec007802b0d86024c0c686070596488c050937b05dd028600781a3019600947fd8ff513721914420404d8056181c421800f0d86024c0c681a31e9e072402b802323ba01340508fd11ff63a947fe82cb0c46488c2fd86b709d200c42e58ff5077e065431f87f0814300ac303800f004618942ed82a4805700ac05a88ab0172028205ac0a1001e032c0128379017a42e447b40a1814200ac793800f0196009431480d1086210dc04280b70292445c88a80d30062028c05a875907261634a0f85d911ea0dbc16d40d3814200ac05b814901e2003c3148135087210c40688f270346034c3ac858d0a0a1b6c13c85670f5215a41c281d481a7003c0d180d30d3206b2069c2251f4d02de015800f0c5210e40688f27016e034c00782ef01964c9c01240d3801e1f640698f97039e3d42069c007001e1f640ab8e91039e3a0205bc02b001e18a421c84370862034405080b70fb2001c7f081571d3902de051896f1296141c3fb8277036e3a6a05acfc91ef63fd47ee80f31fa1028e00787610fa20ce47dd40a180563c9c00780cb004a028431480d1086210dc21c80a30ec20bbc7fa90990fb1028e00781a30196009401387a1037e09bc01883f5016a028c28586f508d902d609c851f1d35028e00781a30da6058c2fe40a18196009400780a10ec21d640158f270c520d942188087087252bc05187e7016e0fe2051c0cb004a163437a89390a0a034c88640a18142003c1d480b48143003c3b0818d01a20bbc20d8ff4813f003c3b08023016e2352049c00f0ec101fe0078e1521d1) (ReplayFast.packedGroup 6 0x42401980e11f8a3f9c7eb8dad0c320cf2019c6d50142038406a908320ae0d0c6e680330ba60f6c3f2877d10160f7c13c800281ab07c40ed80d504360b3c34d82871f1d035635786b5050e02f419d8f80814303848468ff1214641746e7869b0679020604086d5010742347f8907521461f0c70f4081806e02049b580a5020e05ec12a8a9902720282040c03704360354041814915321a6c04040d59f8a3f5c26982308107086c1678281125602e40138e7b237206d412a81e7039e3e7a028c6d5006e031c0898111010606f410d81c108ca211c02881f301a9070608881130146032c02091b1014a093409c8c231d3a004c349848d1dbd06f60af81531cde3b840a7c04123610146028808281ab0eac2e1815f1cd101460888113296e0cdc0138d5f00a23dd40e9802e81071b546c9821b017204446a08d790d361a4c6c48d9101b246da039c08300e6072c06a408380e6020c6b78d7912c63622041c08322aa46248374083a10610248334073810601cc1868312810701cc0a78083037a35e42058d850146365a0dec073029e020c14784b720fa028c848414f97b212dc653408381e219ac13280831a0e060c672408381e2099403984b70a2218141ec827c80e707040e6814f00e64fec0cd8045037a495c04141bd8336112404e84f7038d053e65f8c890bb616d2039c073039a412414881c120ae19ac0de800680e719b40e681c107de07440398de7000e212c734814f1db5074642580838106420a0e6c1c11ac636240e5c5db079e176c91f93fa838307046b181cb1b0a0d3c6bc41cb839613f40e68de703ae001a0e6c1cb09e62f640bb41cb97b2071c33641c1a2aa07040e881cd039619b20e6c1cd22aa13f412641d1a2aa18b483e41cd8c5a073461981ed1ea107368aa8007194e07342798176839b001c0e5cca7038f4fec0bb8045246216c42d68363099507068aa9048837b3afc0a98d6281030204766403f807e38820d6c1ad12c64d5c72641ad9cb22bbc72841178c0a045c224921d0ee654520d5c1ad1fa9068e61985dd061d049627a812482673b0c5778ed081af24bc1d1408b80820e7c099403b8076022c0d181ab2262011c4b0807301ad0496092922a835702cc045803b008e06ac7aa8f47056d06ae0458047014624dc32e40b3807206aa045c03b0d561a9c059934b061e01940de808b282a03ca0ded34b061e126408481ab2696035e8f2830e8167011c7a3803b800e00ec05980bd008e028c35586a7269606e40c581bd020e47c406b892b0986063206bc0d703824d5c5779070838341044b19058837f3efc7e189631f7906f600481b3893e0fbc0d941a9835239720ddc9631d7906e629c80468077011c01d85388333340467e93571a0900ee05980bd0d564d2c023800901461a9c0dc803b061e13dc1f884510ab21b5420181190852054c76741199b1a0d1c6b2403b8076046480f81988373057407989370842536c20181b91cc2394c25b8cf28373057c0a68d0a81674d2c05981070cb906b67e583691f7d02ce059828281af421c20090688167258432e81070056035c31480470146002401180b3045e0aac3ad81ad10c626020d6c3f112da156419a865b049501be037832c81af011c0518009035a035c0d9c1b3022106de765814d1cb9035e06b832c836701a410a808f093e44e20d6c091005618a402381ad2696001c9a683c91aed06b601580b90c52011c065886307e601bc202847f093618cc32c85e3020106ae008817c8353395c1b48e4e834f4b3427388ff1a41068e3558628833f062c0ee40a787be485c053405180a207940e78d30801b0704006419d86a600320cdc6f300190656159800c80ef01dc00640a5814a00320c6c37b0019018e031800c80db01b40064187889e0032071c0e3001901ae035800c830b4364006417f881e00320bec245001905e68be800c82ef173400641718aa200320b7c9a7001904c6098800c82db0d240064165843200320b1c4590019057624e800c82b727f40064159915200320abcb9d001905162e3800c827f21bc006413ba5ea003209bc921001904d6829800c82474cec006411f92fe003208dd0ad0019045e2ce800c821b33fc006410ba5aa0032083d29b001903d679a800c81e73d2c00640f1a28a0032077d11f0019034e3e0800c81a3161400640cb8b320032063c535001903062c3800c817f1d4400640bd8eae003205cc755001902de2d1800c816b168400640af8b3e0032051c59b0019027e2b9800c813b15c4006409385fe09244c390888107299c84a4061801a02fc0898df906a227842b8911d234607dc0124037801a001c2b880bf022600dc88e8025234500de17b8006805b468c0064025801a15c449d886f0212077a00cc007001a15c40e0911c802b003408e87652455004e1688560801f00342b9837902fa0034007802506f207fc00983951fee23e2009c00d253600941bc8dfd002607fc90485ad06f242e4a208322801f003494d800f0676005401291bb06f237f4009835b06ae4e1400c8309018e482400386d7080649ba012c8ed006d005600683790ae605f4476800d002a23e200cc1ff06be00b48934015801a004c007929b06f2004400c94a7098e047c08e806124120e540fa802d12520be40128535002a449a030c00d0b0a1844309850e804b482400481f4802b)))) (q (q (ReplayFast.packedGroup 6 0x5da00ec22d106600740f9889080b3045c20380590bae066a06ac0cb01aa1dcc06a80cb0c26066c2eb822b005903560468031013a032c03a80c5223a00e46f1802c818b10ac3cc408d8196023405c4031818a335c01881e903d634fa062c0c51a2600c40f98f20819704fc1438144818b03146a881e71a6d03160f294b48027011c1078a430312271c99381070cba004a05fc16502f102e60cd934701dd021e431813f04ae0512007c559001d01de27a814680b708d4109805a80db23fc68d403381aa03640368077125e044c19d86870daa021c00582af085e13fc21c8032810f1b540c5851f12564092036c0d90226021c06a833b017e001c0c7806d019604c413695070aee10ac003826d013a24bc0ca8df923820d84175835d071a02e436d9301110a1f741d082750189036606c800700da00b206cc0d903120ca206cc0f301aa026c19d86d5080623b48dd81391d65035604f81368197001c036813a818b031450e40bf821602fc33a88bb02e103164158a10817328dc0d28a108153078405440b3817a1aca054c91b1a29029e8c481e0814b24dc06480f2814311240608bc70289020e0aa840c80cf3b449ab8edc809b013404180671d7100d60b28034810b04cc7644083a6ae2bbc763406783760132024c00909ed00f601e80670a7203440a181410092027c0048159010a03ca024cde70dca012418a80c5010502160228471246216c448f4083a5c60672040c0c1092901ce022804901e5019e033803d23b60f4497193fa80cf00f423b8e7108e2002427c8148807b00f4033404f809e260201ec08323ca00f4039803902d248dc27e84f500fe01440038c3502c2020402789990081020e8f2803901dd02064c08a13032d013e02780a926ae258c795407f835a06a2039ce1900cf3d1c187406583320ec498491551d75010602082c080a301440d540638222043c03482e080b706c41104051837e2bbc9ab8fcc809f079c054404180822bbc9ab900e8083400c4b18ffe806b04240bc4025813e02d2009c00b0d0e004c012862900e61a5434c82cf1a7e46249078fcc804b004c01a82cf02221244187800b186600d4167801302220a1c1e04013804a004c0058035058e0b3c03491cf0126028c0048488806b1a1c00586288027004c012c00b1bde0bdc012402785ee14e2009c00b1e820b3c00986990d2a319c7e1809315de028c0138fcc8027002c7a080090016004c34b8037006a019447681b6806b02cc005808e804f01a424491ce80270b3c0d58069239e024c05184888017031c00580130872009c36a803500821a5434b8fda80833fac34c9086806b1b3401b832f0082055c01a4041867624ac140813c806b0cbc3638318804f004c21a8439085e00dc01386b5017a1b5419d892f09fe00ce0708fb9200e406c8169011067a1f0c1718db8804f00dc10783270a22031c0098079006e00bc10d86d5086a02140058033066e009c083838f221602e435188750149009e013838f013a12044149515216a25bc058811f0896157c14b811480670384803901b009e117479284d7105206ba017c92f031600bc2b680ea805f083c096818b17020c7c0b9878d1731004e01980370016031c0888013006a0a5404f80a5020e05ec0208051005e074c09c8e8b1d320a1c3458e9e80a31a6429640418daa086c09c8ea103ca3a1201ac033006e00d40054013806600dc00580350222044c01980370016031c0208295013e029400986d5043604e4685401380a21a643458bcb1a8e004c6a140519a762f4c3468d811af6004e065848d002500d608d810713c2067a019c033006a044402884330d6a1abc05e8287067650ea028c037022200d401986870016031c070805105a6016c0c2892f02a60f8c14a8ea680b70444089833b066e02f41c786b1075a0a1c0ba815f03b238c2028c1110226014405e86b10d6a0a1ca5b83c080a30cec4978051052a054c755405182be05ac72140358226044401a817f017a1ad4a5b8d5f042d013e22e80a6806b00dc08880c7067600d414a80a5125e04e467d4035867600dc36a84ff051a05846794033818e00cc0528111006e0a5401a813919f100d603380bd0d0e002c070803508660cec4978fad05a6014201ac0330222044c03380cb0082031c0528063013e1abc248848d1f82004c01781ed18cd00ce343800b01c200cc6748e3905a638dc2198e3b03da012c01740338d0e002c06380e100661ad42198035009e0b4c028815f04ed014619d892f1f5d013e0af8277067624bc7d6403581c234ec69c845d0ba200d41584033817a00dc19d83868017002c019803700b6044a019c09f00fe020402788ed0016044c2de812102ea0444083809f019601443ad87250ac200cc19a83971fee18e406c87fa8067020400581130222032c47685bd0242027c02780510eb61c942b0848d006e031c14a824d00660df4349825a809f002c03380bd0676013a040c0370236002c19d846480b735040a98847029e3a72027c92f0067044c0888269006d002e21c84350066028421786d50106021404380c701aa420c8378e1d00b6002c34380810491002e84180e10436013c35a85ed0bf617fc05f80bd00163e7c19d81f917aa078a06ac1e704aa041c0d740a1886a10e42178087018e03847f38fd71f9e38040c086870126020605180808067) (ReplayFast.packedGroup 6 0x1433c8171085a0f82011c0c7119d007600082dc803302f400286790d62011c00e8018800b003409a8001000e00140fd809f004624dc19d86d51162100c06180df23624be2010c00103f5007633885b9017a02cc358861d15620d340504005826a0004002827f001a001c0fd833b001500660608a390bae008411591fe8017000436a88b11f7234dc03d9176800b00045fd8091000a011c217817908a2030436c91ef0016000401c81fb11d20292005c001294e05f2002c00117f60244023842f018247bc05e80b4800700042af855b226e0e7c02283b68003027c00080c1003208fc05a80af00061aac00540038032030405a80af000208fc001802f0009000e00e80270212006406080af000202d405e8687001a08fc0c68002804f009c0008111091610fa00ec001047e006406080b5017a4c4401980810d5e0f9c58b81c9003900ce0608019000208fc05a80af005f1a9c0054027801a0004060823f01ca0f5c2f0809f015e002e0c6800a80330034000823f0182027c083816f162e197400540158e4e13240bb40058222000442280f4800300543148019000a0004013810908f5009e002832502f9001600c80150c52001401386a90295009e0888113012e011c00a8629103e001400c80bb0a7205140b8919f0986001c05e855909fd00660048047002a18a43028063045612442eb86b10146099200ac0470a72001400c8047002a00040518009007a14e4002802703660132013c0470002028c0048539036605340aa80470002028c002805100fe01042478107107a013a00ac047007a00140328111061e124400a803702a6020c0a68027269a35dc6778d3f1b1648bc349811904363cfc16491fb00d9009e0028047007a019401b80830a720c3c27d84f30222002406b8339002e02aa00ac005061e04442488113008e14e419f86af014600ec2398048800b033c01380468007001c063851100f200cc0174001816e00942178035004a0004063810f052a03ca000c015004a10d421c80e10002017c025810902ca00dc0698005007e014c6d880f9029a05546ea8003008636ea029c05502ca034c01f80571f9205340aa80032012014c0f38f3280af17cc02f80e108be070a02ac16501a600fc02f80e11fda03e40a68155215239b48178043850e014c0b3403f81c21ad404984d70086117c01f905a808736fc22e8dd28007395473680031b39001601b8fdd2112010c0a68e6303ce0014164800b00a7178c2ea404b804a10bc05f404382aa407200ac025085e10d421c906b1fa2410c83980031b82042470880150306000200ac025085e10e48398fd120d6076c7c480370d36031c00a812524561e0c72d907902c24054094807101ce014a01fc48109ae105419e8463212100960dc80d1004900b6006800680033b44091800080071a6c07f833c800302dc00080031a1a455425b8edd10963b0a001c001005a01a401f8ec300ce012c43d8ea51d120244070800305c2367a001c45f042212e4404877b000500b6764808512c60f4c76e400180863b0c0168439085e3b7476480570002117c6cf8ea50f8603f46ee402d80aa10b40168edc80af1a6c752405580863a941878d0d1d9201547618103020a03e477292991dcd012e75286870d321a4c77292951dcd010e21a84331dba34340918ded03da3a22016cd0d03e63a9200fc12b02b90046018807d0c0e00b4066801f002201d48fd8395008e028c21688510cd60024184806f28f5004601680c1233e02bc018807d005a1264a5680cd233e007c05e86ab0022037406d8965000e010c2ac892f009601cc139805b02b6022c1f4404ba3560294902805a805b01f401886a9050e19e402b80be803f01f401886070d62175c0b8822b016d007619d805c801b0304006801d013a007c21380ae803f002400684490182027405784f70a71007600680c1013a447400e80690072023c21780ae803b00b40068449013a104400e80490a71007600683e700c200340168411078a004405c94250336027409184490182080c966801f02ee007405e865700520ce419d827f22861af414d839500ee2472016c09d0336003406086050bae08ac057400d828a00340cd929900b1003609f802d010e048c006935302260514353808d002211247b980fb04a2007c0258187044e4604161401f82024b3447f869b102d00360918145005a023409f80870022112404e84532492007c070800d02c6080c0dc806b030e05dc67b810101524b3493f81c311fe17ec07b408d8d520fda00fc13f005a021c0088203013a4924022813f005a0234918801f028a048c0bb802d013a4924022808d02da49fc04d813f01c6025c04380110132012c2f4815c813302a496681a709d24d6c097408d827e00b404380110796068c08080a9014e258c03692cc810f027407e82af2491016609f809d223a03f4187401f80220274924819b01fa10cc7b9401d84a2256c0e24011813a030405780cb00ea0044062861300b2023402b8449013a109c00e84f7010d0046065861301aa47ec1768057072a030404e819b015e004415d80b5003e02f404c83a50f0e081a00fc0cb00ea03540d0833a8023066c2ef85b10196184c06a805900ea0234058801f00221dfc00e81770242046c2aa833a8163027488e80cb0c2601640468075089202c473b801d10ae)) (q (ReplayFast.packedGroup 4 0x252004c003000200340748009054e15bc1288643013e001c00584130e5621c443988131006003c09b815129b2437400f89bc801f000c000800d01d215bc1288643005602b2005c51101e100260068502800b022477d810c8007000c00280c1291e037406d84490cf2448404e8047001214e41e6842d07ce006c3c5801500510026399849e8007001433c800300121c5c8884009800a000c06d80dd000a027c00740038002001400180dd01b60024005801105e203cc3cf8f3d00610046000800b013e001400180db0cf200240598007008e03f48d594df274a0c3c0088001073e0a740c882d88017027c002800301ba036c33c80090166156419d4003800a19e402384990006000421780908007000400280470cf212641e280c10936114400480b3000e002c9d280c900060574008c0d70046138a005c001000a19e43df810d040a0d2c12f40098002001433c80090f7e2a9c1ca820504bd002602380050cf2036c06e8019001200440058171085a0092005c0ed003a001c05185590015004600c800501ba036c023867906720cec00880a30ab1004606080b502e210b400b8650801300640048021067500260008007008e0cbc074801d004e028c00486ab00210026004884b04ca0c82008c047065e007421981b127560042013c047003a) (q (ReplayFast.packedGroup 2 0x9440028643001215ac0088007001e1cd404f811b032604ac8bb872b10e21da407880c702a21a241de400580060004060800900220034003800f02360dcc0c98005002645dc08e8121064e0e342c188751646049c0a840118006000412894f70c52000c000800d005603a41d3800d02b1003e0008009001a) (ReplayFast.packedGroup 0 0x2d0312000404f800a8003000c000800d01d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32514 : (runProg 6 (evenMask 217) (s32514,get4 s32514 0) p32514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6275 := (m.poolC false [10, 53] [60] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h42 h60 h64 h76 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R Z7689 u104 104),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R Z4896 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z6144,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R Z7113 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3884,(R (R Z7802 u64 64) u104 104),(R u20 Z161 20)⟩,⟨(R u20 Z1219 20),(R Z5046 u76 76),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z1973 u104 104),Z6536,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2832 103),Z7315,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z370 16),Z4355,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1404,Z5554,Z1404,Z1404⟩,⟨Z2229,(R Z6771 u104 104),Z2229,Z2229⟩,⟨(R Z3050 u124 124),(R Z7500 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4707,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1557 29),Z5739,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6862 u64 64) u104 104),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3384,Z7583,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7713,(R u65 Z29 65)⟩,⟨Z1120,(R Z4966 u76 76),Z1120,Z1120⟩,⟨Z1840,Z6275,Z1840,Z1840⟩,⟨(R Z2675 u124 124),Z7165,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),Z4029,Z7833,(R Z244 u77 77)⟩,⟨Z1309,Z5439,Z1309,Z1309⟩,⟨Z2041,(R Z6600 u64 64),Z2041,Z2041⟩,⟨(R Z2865 u64 64),(R Z7340 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4494,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1426 60),Z5612,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u42 Z2253 42),Z6804,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7516,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4750 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1628 u64 64),Z5785,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6947 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3506,Z7620,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,Z7738,(R u65 Z66 65)⟩,⟨Z1158,(R Z4987 u76 76),Z1158,Z1158⟩,⟨Z1868,Z6396,Z1868,Z1868⟩,⟨Z2743,Z7238,Z2743,Z2743⟩⟩,⟨⟨Z289,(R Z4076 u76 76),Z289,Z289⟩,⟨Z1343,Z5468,Z1343,Z1343⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6660,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2939 113),Z7359,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,Z4539,Z554,Z554⟩,⟨(R u29 Z1470 29),Z5649,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R Z6824 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3242,(R Z7539 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z979,Z4832,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5865,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7008 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3570,(R Z7645 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7762 u64 64),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R (R Z5010 u76 76) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1940,(R Z6460 u88 88),Z1940,Z1940⟩,⟨(R Z2786 u126 126),(R Z7269 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z353,(R (R Z4113 u76 76) u126 126),Z353,Z353⟩,⟨Z1380,Z5505,Z1380,Z1380⟩,⟨Z2189,(R Z6740 u104 104),Z2189,Z2189⟩,⟨(R u60 Z3005 60),Z7389,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4599,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1500,(R Z5700 u126 126),Z1500,Z1500⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6842,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7556 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u20 Z999 20),Z4859,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1789,(R Z6028 u64 64),Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R Z7083 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R Z7668 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7696 u64 64),(R u1 Z15 1)⟩,⟨(R u93 Z1088 93),(R Z4903 u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,(R Z6168 u64 64),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z7122,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3974 u76 76),(R (R Z7807 u64 64) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1254,(R (R Z5052 u76 76) u126 126),Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z6552,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,(R Z7319 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z380,Z4370,Z380,Z380⟩,⟨Z1409,Z5576,Z1409,Z1409⟩,⟨Z2238,Z6775,Z2238,Z2238⟩,⟨(R u60 Z3060 60),(R (R Z7504 u88 88) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z4731 u126 126),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5745 u126 126),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2411 109),Z6869,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3425,(R Z7604 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7717 u64 64),(R u65 Z34 65)⟩,⟨Z1131,(R Z4970 u76 76),Z1131,Z1131⟩,⟨Z1847,(R Z6292 u64 64),Z1847,Z1847⟩,⟨(R (R Z2679 u84 84) u124 124),Z7185,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z271 u14 14),Z4035,(R Z7839 u64 64),(R Z271 u14 14)⟩,⟨Z1322,Z5445,Z1322,Z1322⟩,⟨Z2045,(R Z6616 u104 104),Z2045,Z2045⟩,⟨Z2871,Z7344,Z2871,Z2871⟩⟩,⟨⟨(R Z455 u77 77),Z4514,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u20 Z1430 20),Z5620,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u42 Z2257 42),Z6809,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7521 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,Z4804,Z926,Z926⟩,⟨(R Z1654 u88 88),(R Z5809 u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2495 49),(R Z6971 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3527,(R Z7629 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R Z7743 u104 104),(R u65 Z70 65)⟩,⟨Z1170,(R Z4992 u76 76),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6412,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2752,Z7245,Z2752,Z2752⟩⟩,⟨⟨Z296,(R Z4082 u76 76),Z296,Z296⟩,⟨Z1347,Z5475,Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z6680,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2959 60),(R Z7369 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4550,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5659,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2306 45),Z6829,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3259,(R Z7543 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z985 u84 84),Z4837,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1735,Z5980,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z7017,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,(R (R Z7651 u64 64) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7773 u104 104),(R u65 Z118 65)⟩,⟨Z1205,(R Z5016 u76 76),Z1205,Z1205⟩,⟨Z1947,(R Z6476 u88 88),Z1947,Z1947⟩,⟨Z2802,Z7278,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z358 16),(R Z4119 u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1384,Z5526,Z1384,Z1384⟩,⟨Z2209,(R Z6752 u88 88),Z2209,Z2209⟩,⟨Z3018,Z7395,Z3018,Z3018⟩⟩,⟨⟨Z581,Z4607,Z581,Z581⟩,⟨(R u29 Z1505 29),(R Z5707 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R Z6848 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3333,Z7564,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4866 u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1798 103),Z6052,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),Z7088,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3642,(R Z7674 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7702,(R u65 Z21 65)⟩,⟨Z1107,(R Z4955 u76 76),Z1107,Z1107⟩,⟨Z1832,Z6192,Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R Z7144 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4006,(R (R Z7811 u64 64) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),Z5421,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),(R Z6568 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2847,Z7327,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4418,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1416,Z5587,Z1416,Z1416⟩,⟨Z2242,(R Z6794 u88 88),Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R Z7508 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z4739 u76 76),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u93 Z1581 93),Z5756,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6874,Z2435,Z2435⟩,⟨Z3460,(R Z7608 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,Z7725,(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R (R Z4977 u76 76) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,Z6364,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z7217,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z4047,(R Z7848 u64 64),Z277⟩,⟨Z1329,Z5454,Z1329,Z1329⟩,⟨Z2050,Z6632,Z2050,Z2050⟩,⟨(R (R Z2890 u88 88) u104 104),Z7349,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z502 78),Z4519,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1440,Z5638,Z1440,Z1440⟩,⟨(R u60 Z2261 60),Z6813,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3182 u64 64),Z7525,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4811 u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5816 u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3538,(R Z7636 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,Z7749,(R u1 Z90 1)⟩,⟨Z1187,(R Z4998 u76 76),Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6428,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,Z7251,Z2764,Z2764⟩⟩,⟨⟨Z329,(R Z4098 u76 76),Z329,Z329⟩,⟨Z1353,Z5494,Z1353,Z1353⟩,⟨(R u42 Z2152 42),(R Z6708 u64 64),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7376 u64 64) u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z569,Z4566,Z569,Z569⟩,⟨(R u93 Z1488 93),Z5668,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3298,Z7547,Z3298,Z3298⟩⟩,⟨⟨(R u20 Z991 20),Z4845,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1760 u106 106),Z5996,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2528 49),Z7029,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3593,(R (R Z7659 u64 64) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,Z7784,(R u65 Z128 65)⟩,⟨Z1210,(R Z5023 u76 76),Z1210,Z1210⟩,⟨Z1957,(R (R Z6492 u64 64) u88 88),Z1957,Z1957⟩,⟨(R u103 Z2819 103),Z7285,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z362 16),Z4322,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1390,Z5536,Z1390,Z1390⟩,⟨Z2214,Z6759,Z2214,Z2214⟩,⟨Z3042,Z7492,Z3042,Z3042⟩⟩,⟨⟨Z585,(R Z4686 u126 126),Z585,Z585⟩,⟨(R u93 Z1528 93),Z5713,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6853,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R Z7571 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u20 Z1007 20),Z4872,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1809 103),Z6076,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),Z7092,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3649,(R Z7679 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R Z7707 u104 104),(R u65 Z25 65)⟩,⟨Z1116,(R Z4961 u76 76),Z1116,Z1116⟩,⟨Z1836,Z6224,Z1836,Z1836⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7155,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4011,Z7824,(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5433,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6584,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2856,(R (R Z7335 u88 88) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u1 Z420 1),(R Z4462 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u20 Z1421 20),Z5602,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u42 Z2246 42),Z6799,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7512,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z5779,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2467,(R Z6889 u88 88),Z2467,Z2467⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R Z7733 u104 104),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),(R Z4981 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,Z6380,Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z285,(R Z4068 u76 76),Z285,Z285⟩,⟨Z1335,Z5460,Z1335,Z1335⟩,⟨(R Z2054 u39 39),Z6648,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u113 Z2921 113),Z7353,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4534,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5643,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6819 u88 88),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z3233 u64 64),Z7533,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z936,Z4820,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5858 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6989,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3559,(R Z7640 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7756,(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R Z5003 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1928,Z6444,Z1928,Z1928⟩,⟨(R Z2781 u126 126),Z7259,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4103 u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1357,Z5499,Z1357,Z1357⟩,⟨(R u42 Z2159 42),Z6720,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7382 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z573,Z4575,Z573,Z573⟩,⟨(R u93 Z1493 93),(R Z5678 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z6838 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7552,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u20 Z995 20),Z4854,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z7039,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R (R Z7663 u88 88) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z7796 u64 64),Z141⟩,⟨(R u20 Z1214 20),(R Z5028 u76 76),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1969,Z6508,Z1969,Z1969⟩,⟨(R u103 Z2823 103),Z7311,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z366,Z4331,Z366,Z366⟩,⟨Z1395,Z5542,Z1395,Z1395⟩,⟨Z2222,(R Z6767 u88 88),Z2222,Z2222⟩,⟨(R Z3046 u124 124),Z7496,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4695,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5720,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2383 45),(R Z6858 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3372,(R Z7576 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z1013 20),Z4890,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1820,Z6096,Z1820,Z1820⟩,⟨(R u49 Z2588 49),Z7101,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3656,(R (R Z7684 u64 64) u88 88),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7691,(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),Z4897,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z6148,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R Z7115 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z163,Z3885,(R Z7803 u104 104),Z163⟩,⟨(R u20 Z1220 20),(R Z5047 u76 76),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z1974 u104 104),(R Z6540 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2833 103),Z7316,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4362 u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1406,Z5555,Z1406,Z1406⟩,⟨Z2235,Z6772,Z2235,Z2235⟩,⟨(R u60 Z3054 60),(R Z7501 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4708,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1564 29),(R Z5741 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6863,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3386,(R Z7587 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z7714,(R u65 Z30 65)⟩,⟨Z1121,(R Z4967 u76 76),Z1121,Z1121⟩,⟨Z1843,Z6276,Z1843,Z1843⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7169 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z4030,Z7834,Z247⟩,⟨Z1315,(R Z5441 u126 126),Z1315,Z1315⟩,⟨Z2042,(R Z6604 u104 104),Z2042,Z2042⟩,⟨(R Z2866 u64 64),(R Z7341 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1427 20),Z5613,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z6805 u64 64),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7517,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z4799,Z883,Z883⟩,⟨Z1639,Z5802,Z1639,Z1639⟩,⟨(R (R Z2486 u80 80) u104 104),Z6948,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3509,(R Z7622 u64 64),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R Z7740 u64 64),(R u65 Z67 65)⟩,⟨Z1161,(R (R Z4989 u76 76) u126 126),Z1161,Z1161⟩,⟨(R Z1869 u104 104),(R Z6400 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2748,(R Z7240 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z290 78),(R Z4078 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1344,Z5469,Z1344,Z1344⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6664,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2942,(R Z7361 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z558,(R Z4546 u126 126),Z558,Z558⟩,⟨(R u29 Z1473 29),(R Z5652 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z6825 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3244,(R Z7540 u104 104),Z3244,Z3244⟩⟩,⟨⟨Z980,Z4833,Z980,Z980⟩,⟨Z1712,(R Z5868 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R Z7009 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R Z7646 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7769 u104 104),(R u65 Z115 65)⟩,⟨(R u20 Z1202 20),(R Z5011 u76 76),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1943,(R (R Z6464 u88 88) u104 104),Z1943,Z1943⟩,⟨Z2787,(R (R Z7271 u64 64) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z354,(R (R Z4115 u76 76) u126 126),Z354,Z354⟩,⟨Z1381,(R Z5508 u126 126),Z1381,Z1381⟩,⟨Z2197,Z6742,Z2197,Z2197⟩,⟨(R u60 Z3006 60),Z7390,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4602,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1501 29),Z5701,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6843,Z2329,Z2329⟩,⟨Z3317,Z7558,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z1000 20),Z4862,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1791 u39 39),Z6032,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),Z7084,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,(R Z7670 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7697 u104 104),(R u1 Z18 1)⟩,⟨Z1091,(R Z4952 u76 76),Z1091,Z1091⟩,⟨Z1829,Z6180,Z1829,Z1829⟩,⟨(R u113 Z2613 113),Z7125,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3976 u76 76),(R Z7808 u104 104),(R Z189 u76 76)⟩,⟨(R u29 Z1255 29),(R Z5053 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z6556,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2843,(R Z7320 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4374,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1412,Z5577,Z1412,Z1412⟩,⟨Z2239,Z6776,Z2239,Z2239⟩,⟨(R u60 Z3061 60),(R Z7505 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4736 u76 76),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1568 29),Z5746,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6870,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3427,(R Z7605 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7718,Z35⟩,⟨Z1138,(R Z4973 u76 76),Z1138,Z1138⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7203 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4042 u126 126),Z7844,(R Z273 u14 14)⟩,⟨Z1323,Z5448,Z1323,Z1323⟩,⟨Z2046,(R Z6620 u104 104),Z2046,Z2046⟩,⟨Z2877,(R Z7345 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z459,Z4515,Z459,Z459⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5621,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z6810 u104 104),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R Z3179 u64 64),Z7522,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z927,Z4807,Z927,Z927⟩,⟨(R Z1655 u80 80),Z5810,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),(R (R Z6974 u88 88) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,Z7630,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R Z7745 u104 104),(R u65 Z71 65)⟩,⟨Z1172,(R Z4993 u76 76),Z1172,Z1172⟩,⟨(R u109 Z1905 109),Z6416,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z7247 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z300,(R Z4084 u76 76),Z300,Z300⟩,⟨Z1348,Z5476,Z1348,Z1348⟩,⟨(R Z2133 u106 106),Z6684,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 (R u42 Z2960 42) 60),(R Z7371 u104 104),(R u60 (R u42 Z2960 42) 60),(R u60 (R u42 Z2960 42) 60)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4551,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1484 93),(R Z5661 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6830,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3260,(R Z7544 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z986 u84 84),Z4840,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,(R Z5984 u88 88),Z1750,Z1750⟩,⟨Z2522,Z7019,Z2522,Z2522⟩,⟨Z3579,(R (R Z7652 u88 88) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R (R Z7775 u64 64) u104 104),(R u65 Z125 65)⟩,⟨(R u20 Z1206 20),(R Z5017 u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1948,(R Z6480 u88 88),Z1948,Z1948⟩,⟨(R Z2810 u39 39),Z7280,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z359,(R Z4120 u76 76),Z359,Z359⟩,⟨Z1385,Z5527,Z1385,Z1385⟩,⟨Z2210,Z6753,Z2210,Z2210⟩,⟨Z3037,(R Z7397 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z582 16),Z4608,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1507 29),Z5708,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6849,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3335,(R Z7566 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1004 20),Z4867,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1799,(R Z6056 u88 88),Z1799,Z1799⟩,⟨Z2574,Z7089,Z2574,Z2574⟩,⟨Z3644,(R Z7675 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7703,(R u65 Z22 65)⟩,⟨Z1108,(R Z4956 u76 76),Z1108,Z1108⟩,⟨Z1833,Z6208,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z7147 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4007,(R (R Z7816 u64 64) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z5425,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2023 103),(R Z6572 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2850,Z7329,Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4422,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z5593,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u42 Z2243 42),Z6795,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u60 Z3068 60),(R Z7509 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4740 u76 76),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1583 93),Z5757,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2444 16),Z6875,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3462,(R (R Z7611 u64 64) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7726 u64 64),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),(R Z4978 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1858,Z6368,Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z7222,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4062 u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1330,Z5455,Z1330,Z1330⟩,⟨(R Z2051 u39 39),Z6636,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7350,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4520,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5639,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u60 Z2262 60),Z6815,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3183,(R Z7530 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z932 u84 84),Z4815,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6982,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,(R Z7637 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,Z7751,(R u1 Z91 1)⟩,⟨Z1190,(R (R Z5000 u76 76) u126 126),Z1190,Z1190⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,⟨Z2772,Z7254,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z330 103),(R Z4099 u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1354,Z5495,Z1354,Z1354⟩,⟨(R u42 Z2156 42),(R Z6712 u64 64),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7378,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z570 16),Z4567,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1489 93),(R Z5670 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6834,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3299,Z7549,Z3299,Z3299⟩⟩,⟨⟨(R u20 Z992 20),Z4849,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1761,(R Z6000 u104 104),Z1761,Z1761⟩,⟨(R u49 Z2530 49),(R Z7030 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R (R Z7660 u88 88) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R Z7786 u64 64),(R u65 Z129 65)⟩,⟨Z1211,(R Z5024 u76 76),Z1211,Z1211⟩,⟨Z1960,Z6496,Z1960,Z1960⟩,⟨Z2820,Z7307,Z2820,Z2820⟩⟩,⟨⟨Z363,Z4326,Z363,Z363⟩,⟨Z1391,Z5537,Z1391,Z1391⟩,⟨Z2217,Z6761,Z2217,Z2217⟩,⟨Z3043,(R Z7493 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z589,(R Z4687 u126 126),Z589,Z589⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5715 u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6855 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3352,(R Z7572 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4874 u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1815,Z6080,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z7093,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,(R Z7680 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7709 u104 104),(R u65 Z26 65)⟩,⟨Z1117,(R Z4962 u76 76),Z1117,Z1117⟩,⟨Z1837,(R Z6232 u64 64),Z1837,Z1837⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7156,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4012,Z7825,(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5434,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6588,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2859,(R Z7336 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5603,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2248 60),Z6800,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7513,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u79 79),(R Z5781 u126 126),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2473,(R Z6893 u104 104),Z2473,Z2473⟩,⟨Z3501,Z7616,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,Z7734,(R u65 Z63 65)⟩,⟨Z1148,(R Z4982 u76 76),Z1148,Z1148⟩,⟨(R Z1865 u104 104),Z6384,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,(R Z7232 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z286,(R Z4070 u76 76),Z286,Z286⟩,⟨Z1336,(R Z5462 u126 126),Z1336,Z1336⟩,⟨(R Z2055 u39 39),(R Z6651 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2927 113),(R Z7354 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,Z4535,Z522,Z522⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5645 u126 126),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6821 u88 88) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3234 u64 64),Z7536,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4821,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5859,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6991 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R (R Z7642 u64 64) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7758 u64 64),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R Z5006 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1930,(R Z6448 u64 64),Z1930,Z1930⟩,⟨(R Z2782 u126 126),(R Z7264 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4104 u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,(R Z5501 u126 126),Z1358,Z1358⟩,⟨(R u42 Z2160 42),(R Z6723 u104 104),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2999,Z7383,Z2999,Z2999⟩⟩,⟨⟨Z574,Z4576,Z574,Z574⟩,⟨(R u93 Z1495 93),Z5693,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6839,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7553,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u20 Z996 20),Z4855,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1786 u39 39),Z6016,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),Z7054,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,(R (R Z7664 u88 88) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3881,(R Z7797 u104 104),(R u20 Z158 20)⟩,⟨Z1216,(R Z5042 u76 76),Z1216,Z1216⟩,⟨Z1970,Z6512,Z1970,Z1970⟩,⟨(R u103 Z2827 103),(R Z7312 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z367 16),Z4346,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1396,Z5546,Z1396,Z1396⟩,⟨Z2223,Z6768,Z2223,Z2223⟩,⟨(R Z3047 u124 124),Z7497,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4696,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1553,Z5721,Z1553,Z1553⟩,⟨(R u45 Z2385 45),(R Z6859 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,(R (R Z7577 u64 64) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z1042,(R Z4892 u126 126),Z1042,Z1042⟩,⟨Z1821,Z6116,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R Z7106 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3660,(R (R Z7686 u64 64) u88 88),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7692,(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),(R Z4899 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z6152,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z174,Z3886,(R Z7804 u104 104),Z174⟩,⟨Z1221,(R (R Z5049 u76 76) u126 126),Z1221,Z1221⟩,⟨Z1975,Z6544,Z1975,Z1975⟩,⟨Z2835,Z7317,Z2835,Z2835⟩⟩,⟨⟨Z372,(R Z4363 u126 126),Z372,Z372⟩,⟨Z1407,Z5572,Z1407,Z1407⟩,⟨Z2236,Z6773,Z2236,Z2236⟩,⟨(R u60 Z3055 60),(R Z7502 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),(R Z4715 u126 126),(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5742,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2409 109),Z6864,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3390,Z7591,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,Z7715,(R u65 Z31 65)⟩,⟨Z1127,(R Z4968 u76 76),Z1127,Z1127⟩,⟨Z1844,Z6284,Z1844,Z1844⟩,⟨(R Z2677 u84 84),Z7177,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z263,Z4032,Z7835,Z263⟩,⟨Z1316,Z5442,Z1316,Z1316⟩,⟨Z2043,(R Z6608 u104 104),Z2043,Z2043⟩,⟨Z2867,(R (R Z7342 u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5615 u126 126),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u42 Z2255 42),(R Z6806 u88 88),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7519,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z894 20),Z4802,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1645,Z5803,Z1645,Z1645⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6951 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3512,Z7625,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R Z7741 u104 104),(R u65 Z68 65)⟩,⟨Z1167,(R Z4990 u76 76),Z1167,Z1167⟩,⟨(R Z1870 u104 104),(R Z6404 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2749,Z7241,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z291 78),(R Z4079 u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1345,(R Z5471 u126 126),Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z6668,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z7362 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4547 u126 126),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1474 29),Z5657,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R Z6826 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3246,(R Z7541 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z983 u84 84),Z4834,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u42 Z1723 42),(R Z5871 u126 126),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2518 113),(R Z7011 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3574,(R Z7647 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7770 u104 104),(R u65 Z116 65)⟩,⟨Z1203,(R Z5012 u76 76),Z1203,Z1203⟩,⟨Z1945,(R Z6468 u88 88),Z1945,Z1945⟩,⟨Z2789,Z7275,Z2789,Z2789⟩⟩,⟨⟨Z356,(R (R Z4116 u76 76) u126 126),Z356,Z356⟩,⟨Z1382,Z5515,Z1382,Z1382⟩,⟨Z2198,Z6743,Z2198,Z2198⟩,⟨(R u60 Z3007 60),(R Z7391 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z579,Z4603,Z579,Z579⟩,⟨(R u29 Z1502 29),(R Z5703 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6845,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3318,Z7559,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z1001 20),Z4863,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1796 103),Z6036,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,(R (R Z7672 u64 64) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,Z7698,(R u65 Z19 65)⟩,⟨Z1095,(R Z4953 u76 76),Z1095,Z1095⟩,⟨Z1830,Z6184,Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z7126,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3994,(R Z7809 u104 104),(R Z190 u84 84)⟩,⟨(R u29 Z1261 29),(R (R Z5056 u76 76) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2019 103),Z6560,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2844,Z7323,Z2844,Z2844⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4378,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1413,(R Z5579 u126 126),Z1413,Z1413⟩,⟨Z2240,(R Z6778 u64 64),Z2240,Z2240⟩,⟨(R u60 Z3062 60),(R Z7506 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4737 u76 76),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5748 u126 126),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2420 109),Z6871,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3433,(R Z7606 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,Z7720,(R u1 Z36 1)⟩,⟨Z1139,(R Z4974 u76 76),Z1139,Z1139⟩,⟨Z1852,(R Z6356 u88 88),Z1852,Z1852⟩,⟨(R u49 Z2682 49),Z7206,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4043 u126 126),Z7846,(R u78 Z275 78)⟩,⟨Z1325,Z5449,Z1325,Z1325⟩,⟨Z2047,(R Z6624 u104 104),Z2047,Z2047⟩,⟨(R Z2887 u104 104),Z7346,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u42 Z475 42),Z4516,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u60 Z1432 60),(R Z5623 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2259 60),Z6811,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3180 u64 64),(R Z7523 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z929,Z4808,Z929,Z929⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5812 u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R Z6977 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,(R Z7633 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7747 u64 64) u104 104),Z88⟩,⟨Z1174,(R Z4996 u76 76),Z1174,Z1174⟩,⟨(R u109 Z1906 109),(R Z6420 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z7248,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z308 15),(R Z4087 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1349,Z5477,Z1349,Z1349⟩,⟨(R u42 Z2150 42),Z6692,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7372 u104 104),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4552,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1485 93),Z5663,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z6831 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3261,(R (R Z7545 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z988,Z4843,Z988,Z988⟩,⟨Z1751,Z5988,Z1751,Z1751⟩,⟨(R u49 Z2523 49),Z7022,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,(R Z7654 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,Z7776,(R u65 Z126 65)⟩,⟨(R u20 Z1207 20),(R (R Z5019 u76 76) u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1949,(R Z6484 u88 88),Z1949,Z1949⟩,⟨(R u103 Z2816 103),(R Z7282 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z360,Z4314,Z360,Z360⟩,⟨Z1388,Z5531,Z1388,Z1388⟩,⟨Z2211,Z6757,Z2211,Z2211⟩,⟨Z3038,(R Z7489 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z583 16),(R Z4615 u126 126),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1509 29),Z5711,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6850,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3339,(R Z7567 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z1005 20),Z4870,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1800,Z6064,Z1800,Z1800⟩,⟨Z2575,Z7090,Z2575,Z2575⟩,⟨Z3645,(R (R Z7677 u64 64) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R Z7704 u64 64),(R u65 Z23 65)⟩,⟨Z1111,(R Z4957 u76 76),Z1111,Z1111⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨Z2628,(R Z7150 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4009,Z7818,(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z5426,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6576,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2852,Z7330,Z2852,Z2852⟩⟩,⟨⟨Z406,Z4449,Z406,Z406⟩,⟨(R u20 Z1418 20),Z5594,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u42 Z2244 42),Z6797,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u60 Z3072 60),(R Z7510 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4741 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5759 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2453 16),Z6876,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3463,Z7612,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7727,(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),(R Z4979 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,(R Z6372 u104 104),Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z7227 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4064 u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1331,Z5458,Z1331,Z1331⟩,⟨(R Z2052 u39 39),Z6640,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7351,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5641 u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2273,(R Z6817 u64 64),Z2273,Z2273⟩,⟨Z3211,(R Z7531 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z933 u84 84),Z4816,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5855 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6984 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3550,(R Z7638 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R Z7753 u64 64),(R u1 Z92 1)⟩,⟨Z1192,(R Z5001 u76 76),Z1192,Z1192⟩,⟨Z1925,Z6436,Z1925,Z1925⟩,⟨Z2773,(R Z7256 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z332,(R Z4100 u76 76),Z332,Z332⟩,⟨Z1355,(R Z5497 u126 126),Z1355,Z1355⟩,⟨(R u42 Z2157 42),Z6713,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7380,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z571 16),Z4572,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1490 93),Z5675,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6835,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3300,Z7550,Z3300,Z3300⟩⟩,⟨⟨(R u20 Z993 20),Z4850,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1762 u106 106),Z6004,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2532 49),(R Z7033 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R Z7661 u88 88) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,Z7788,(R u65 Z130 65)⟩,⟨(R u20 Z1212 20),(R Z5025 u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1967,Z6500,Z1967,Z1967⟩,⟨(R u103 Z2821 103),(R Z7308 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z364 16),Z4327,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1393,(R Z5540 u126 126),Z1393,Z1393⟩,⟨Z2219,(R Z6763 u64 64),Z2219,Z2219⟩,⟨Z3044,Z7494,Z3044,Z3044⟩⟩,⟨⟨(R u78 Z714 78),Z4691,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1531 93),Z5716,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6856 u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3353,(R Z7573 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u20 Z1009 20),Z4875,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1818,Z6084,Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R Z7094 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3653,(R (R Z7681 u64 64) u88 88),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R (R Z7711 u64 64) u104 104),(R u65 Z27 65)⟩,⟨Z1118,(R (R Z4964 u76 76) u126 126),Z1118,Z1118⟩,⟨Z1838,Z6240,Z1838,Z1838⟩,⟨Z2660,Z7158,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),Z4015,Z7830,(R u65 Z232 65)⟩,⟨Z1304,Z5437,Z1304,Z1304⟩,⟨(R (R u103 Z2028 103) u104 104),Z6592,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2862 u64 64),(R Z7338 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1423 60),Z5604,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2250 60),Z6801,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7514 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5782,Z1606,Z1606⟩,⟨(R Z2482 u104 104),(R Z6916 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3503,(R Z7617 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,Z7735,(R u65 Z64 65)⟩,⟨Z1154,(R Z4985 u76 76),Z1154,Z1154⟩,⟨(R Z1866 u104 104),Z6388,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,(R Z7233 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z287 78),(R Z4072 u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1337,Z5464,Z1337,Z1337⟩,⟨Z2056,(R Z6652 u64 64),Z2056,Z2056⟩,⟨(R u113 Z2933 113),Z7356,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4536,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1468 29),Z5646,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6822 u88 88),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3235 u64 64),Z7537,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u20 Z943 20),Z4827,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5862 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6994,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,(R Z7643 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,Z7760,(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),(R Z5007 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1936,(R Z6452 u88 88),Z1936,Z1936⟩,⟨(R Z2784 u126 126),(R Z7266 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4107 u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,Z5502,Z1359,Z1359⟩,⟨(R u42 Z2161 42),Z6735,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u60 Z3000 60),(R Z7387 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z575,(R Z4583 u126 126),Z575,Z575⟩,⟨(R u93 Z1497 93),Z5694,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z6840 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7554,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u20 Z997 20),(R Z4857 u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1787 u39 39),Z6020,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),(R Z7067 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,Z3882,(R Z7798 u104 104),Z159⟩,⟨Z1217,(R Z5043 u76 76),Z1217,Z1217⟩,⟨(R Z1971 u104 104),Z6524,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2829 103),Z7313,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z368 16),Z4351,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1401,(R Z5549 u126 126),Z1401,Z1401⟩,⟨Z2224,Z6769,Z2224,Z2224⟩,⟨(R Z3048 u124 124),Z7498,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4703 u126 126),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5723 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6860 u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3375,Z7581,Z3375,Z3375⟩⟩,⟨⟨(R u29 Z1044 29),Z4893,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R (R Z7110 u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3671,(R (R Z7687 u64 64) u88 88),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z7694,(R u1 Z13 1)⟩,⟨(R u93 Z1083 93),Z4900,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z6160,Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z7121,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z180,(R Z3973 u76 76),(R Z7805 u104 104),Z180⟩,⟨Z1225,(R Z5050 u76 76),Z1225,Z1225⟩,⟨(R Z1976 u104 104),Z6548,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2840,Z7318,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z373 16),Z4366,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1408,Z5573,Z1408,Z1408⟩,⟨Z2237,Z6774,Z2237,Z2237⟩,⟨(R u60 Z3056 60),(R Z7503 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4719,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1566 29),Z5743,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6868 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3422,Z7599,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7716,(R u65 Z32 65)⟩,⟨Z1128,(R Z4969 u76 76),Z1128,Z1128⟩,⟨Z1846,Z6288,Z1846,Z1846⟩,⟨(R (R Z2678 u84 84) u124 124),Z7183,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z270,Z4034,(R Z7836 u64 64),Z270⟩,⟨Z1321,Z5444,Z1321,Z1321⟩,⟨Z2044,(R Z6612 u104 104),Z2044,Z2044⟩,⟨Z2868,Z7343,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z452 65),Z4513,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1429 60),Z5619,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6807,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7520,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z896 20),Z4803,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5807,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6956,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3515,(R Z7626 u64 64),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R Z7742 u104 104),(R u65 Z69 65)⟩,⟨Z1169,(R Z4991 u76 76),Z1169,Z1169⟩,⟨Z1871,Z6408,Z1871,Z1871⟩,⟨Z2750,Z7243,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z293 78),(R Z4080 u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1346,Z5472,Z1346,Z1346⟩,⟨(R u109 Z2122 109),(R Z6672 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u42 Z2958 42) 60),Z7364,(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4548 u126 126),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1477 29),Z5658,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3258,(R Z7542 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z984 u84 84),(R Z4836 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u42 Z1729 42),Z5976,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2519 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R Z7649 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R Z7771 u104 104),(R u65 Z117 65)⟩,⟨Z1204,(R Z5015 u76 76),Z1204,Z1204⟩,⟨Z1946,(R Z6472 u88 88),Z1946,Z1946⟩,⟨Z2796,(R Z7277 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z357,(R Z4118 u76 76),Z357,Z357⟩,⟨Z1383,Z5516,Z1383,Z1383⟩,⟨Z2199,Z6746,Z2199,Z2199⟩,⟨(R u60 Z3009 60),(R Z7394 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z580,Z4604,Z580,Z580⟩,⟨(R u29 Z1504 29),Z5704,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R Z6847 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,(R Z7560 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z1002 20),Z4864,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z1797 103),Z6048,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),(R Z7087 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,(R Z7673 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z7699,(R u65 Z20 65)⟩,⟨Z1096,(R Z4954 u76 76),Z1096,Z1096⟩,⟨Z1831,(R Z6188 u88 88),Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z7134,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4002,(R Z7810 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1278,Z5420,Z1278,Z1278⟩,⟨(R u103 Z2021 103),Z6564,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,Z7325,Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4404,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1415 20),Z5580,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2241,Z6793,Z2241,Z2241⟩,⟨(R u60 Z3066 60),(R Z7507 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4738 u76 76),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1580 93),(R Z5752 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6873 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3434,(R Z7607 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R Z7722 u64 64),(R u1 Z37 1)⟩,⟨Z1140,(R Z4975 u76 76),Z1140,Z1140⟩,⟨Z1853,Z6360,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z7207 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z276,Z4046,(R Z7847 u64 64),Z276⟩,⟨Z1327,Z5450,Z1327,Z1327⟩,⟨Z2049,(R (R Z6628 u64 64) u104 104),Z2049,Z2049⟩,⟨(R (R Z2889 u88 88) u104 104),Z7348,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z491 78),Z4518,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5624,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2260,Z6812,Z2260,Z2260⟩,⟨(R Z3181 u64 64),Z7524,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4809,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5813,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z6979 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,(R (R Z7635 u88 88) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,Z7748,(R u1 Z89 1)⟩,⟨Z1186,(R Z4997 u76 76),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6424,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2763,(R Z7249 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R Z323 u39 39),(R Z4088 u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1350,Z5480,Z1350,Z1350⟩,⟨(R u42 Z2151 42),Z6704,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u42 Z2965 42),(R Z7374 u104 104),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z567,Z4555,Z567,Z567⟩,⟨(R u93 Z1486 93),Z5667,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6832,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7546,Z3263,Z3263⟩⟩,⟨⟨(R u20 Z990 20),Z4844,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1759 u106 106),Z5992,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2525 49),Z7028,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,(R Z7655 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,Z7782,(R u65 Z127 65)⟩,⟨(R u20 Z1208 20),(R Z5020 u76 76),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1950,(R Z6488 u88 88),Z1950,Z1950⟩,⟨Z2817,Z7284,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z361 16),Z4318,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1389,Z5532,Z1389,Z1389⟩,⟨Z2212,Z6758,Z2212,Z2212⟩,⟨Z3041,Z7490,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z584 16),Z4619,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1527 93),Z5712,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6851,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3341,(R (R Z7570 u88 88) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z1006 20),Z4871,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z1808 103),(R Z6072 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),Z7091,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3647,(R Z7678 u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R Z7706 u104 104),(R u65 Z24 65)⟩,⟨Z1114,(R Z4960 u76 76),Z1114,Z1114⟩,⟨Z1835,Z6223,Z1835,Z1835⟩,⟨(R u60 Z2645 60),Z7152,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4010,(R Z7822 u64 64),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5432,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6580,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2853,(R Z7333 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1420 60),Z5598,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6798 u104 104),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7511 u64 64) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4742 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5760,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2456 u64 64),(R Z6877 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3465,Z7613,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7731 u64 64),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),(R Z4980 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,Z6376,Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R Z7228 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4066 u76 76),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1333,Z5459,Z1333,Z1333⟩,⟨(R Z2053 u39 39),Z6644,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u49 Z2895 49),(R Z7352 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4531,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5642,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6818 u88 88),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3232 u64 64),Z7532,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z934,Z4817,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5856,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6987,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3555,(R Z7639 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,Z7754,(R u1 Z99 1)⟩,⟨Z1193,(R Z5002 u76 76),Z1193,Z1193⟩,⟨Z1927,Z6440,Z1927,Z1927⟩,⟨Z2776,(R Z7257 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z333 103),(R Z4102 u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1356,Z5498,Z1356,Z1356⟩,⟨(R u42 Z2158 42),(R Z6719 u88 88),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7381,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4574,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1492 93),Z5676,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6836,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3310,(R Z7551 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u20 Z994 20),Z4853,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1763 u106 106),Z6008,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2549 113),(R Z7035 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R (R Z7662 u88 88) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z7789,Z139⟩,⟨(R u20 Z1213 20),(R (R Z5027 u76 76) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1968,(R Z6504 u104 104),Z1968,Z1968⟩,⟨Z2822,Z7309,Z2822,Z2822⟩⟩,⟨⟨Z365,Z4328,Z365,Z365⟩,⟨Z1394,Z5541,Z1394,Z1394⟩,⟨Z2220,Z6766,Z2220,Z2220⟩,⟨Z3045,Z7495,Z3045,Z3045⟩⟩,⟨⟨(R u78 Z715 78),Z4694,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5719,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2382,(R Z6857 u104 104),Z2382,Z2382⟩,⟨Z3359,(R Z7575 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z1011 20),Z4889,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1819,Z6092,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R Z7095 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3654,(R Z7683 u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,Z7712,(R u65 Z28 65)⟩,⟨Z1119,(R Z4965 u76 76),Z1119,Z1119⟩,⟨Z1839,(R Z6248 u88 88),Z1839,Z1839⟩,⟨Z2666,Z7164,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z4027,(R Z7831 u64 64),(R u65 Z233 65)⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R u103 Z2029 103),Z6596,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2864 u64 64),(R Z7339 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4490,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1424 20),(R Z5606 u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 Z2252 60),Z6803,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7515,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4749 u76 76) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1623 16),(R Z5784 u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6931 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3505,Z7618,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,Z7736,(R u65 Z65 65)⟩,⟨Z1155,(R Z4986 u76 76),Z1155,Z1155⟩,⟨(R Z1867 u104 104),Z6392,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2736,(R Z7234 u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u78 Z288 78),(R Z4074 u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1341,Z5467,Z1341,Z1341⟩,⟨Z2083,Z6656,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z7357,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,Z4538,Z536,Z536⟩,⟨(R u29 Z1469 29),(R Z5648 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R Z6823 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3237,(R Z7538 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z962,Z4829,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5864 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7000 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3568,(R (R Z7644 u88 88) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,Z7761,(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R Z5008 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1937,(R Z6456 u88 88),Z1937,Z1937⟩,⟨(R Z2785 u126 126),(R Z7267 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4108 u76 76),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1360,(R Z5504 u126 126),Z1360,Z1360⟩,⟨(R u42 Z2162 42),(R Z6736 u88 88),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u60 Z3004 60),Z7388,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4598,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5698,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2325 109),Z6841,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3314 u126 126),Z7555,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u20 Z998 20),Z4858,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1788 u39 39),Z6024,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),Z7082,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,(R Z7667 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3883,(R Z7800 u104 104),(R u20 Z160 20)⟩,⟨(R u20 Z1218 20),(R (R Z5045 u76 76) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z1972 u104 104),(R Z6532 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2830 103),Z7314,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z369,Z4352,Z369,Z369⟩,⟨Z1402,Z5553,Z1402,Z1402⟩,⟨Z2225,Z6770,Z2225,Z2225⟩,⟨(R Z3049 u124 124),Z7499,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4704 u126 126),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5738,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2394 45),(R Z6861 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3382,Z7582,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1070 93),Z4894,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,(R Z6124 u88 88),Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R Z7112 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,Z7688,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32514 ok32514)
