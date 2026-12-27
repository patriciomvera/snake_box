import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s19226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954849988864278558) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 129752774836272) (lf 1417261) (lf 1417261)) (node (lf 1827019) (lf 1153055658313941062) (lf 1827019) (lf 1827019)) (lf 3227975)) (node (node (lf 9740205152083657170948) (lf 954868679756595264) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16577257623) (lf 140754334679156) (lf 16577257623) (lf 16577257623)) (lf 7986864231) (lf 3383707)) (node (node (lf 10256777031044749778962) (lf 16845471756) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 141300197728441) (lf 129752305074196) (lf 141300197728441) (lf 141300197728441)) (lf 8389566549) (lf 963864889196724268)) (node (node (lf 95119098552453) (lf 891797948437413910) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430150867) (lf 747687701318516772) (lf 14430150867) (lf 14430150867)) (lf 3293449) (lf 7084324427007554584600))) (node (node (node (lf 7158066364012550996100) (lf 92365419823144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 140754334187576) (lf 1433647) (lf 1433647)) (lf 6376054815) (lf 3539285)) (node (node (lf 5167489029) (lf 138546787385416) (lf 5167489029) (lf 5167489029)) (node (lf 4362543129) (lf 891787497708060680) (lf 4362543129) (lf 4362543129)) (lf 7047028777) (lf 878307490654584856)) (node (node (lf 1253401) (lf 1071941932861472780) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 101166076067876) (lf 1613893) (lf 1613893)) (lf 7986913369) (lf 107215269199936)) (node (node (lf 15503532199) (lf 16846094424) (lf 15503532199) (lf 15503532199)) (node (lf 134704738771141) (lf 1153049058962374692) (lf 134704738771141) (lf 134704738771141)) (lf 3359007) (lf 954846689523990552))) (node (node (node (lf 11074117765) (lf 94564443062316) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 1130522267014070342) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990887) (lf 3342691)) (node (node (lf 11745222791) (lf 1130484879457419272) (lf 11745222791) (lf 11745222791)) (node (lf 1564843) (lf 9076842994153359736840) (lf 1564843) (lf 1564843)) (lf 15906726061) (lf 107212987547678)) (node (node (lf 119309428007049) (lf 1130522263255973902) (lf 119309428007049) (lf 119309428007049)) (node (lf 98531217821732469624815622) (lf 13288128560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2072701) (lf 13087014984)) (node (node (lf 26940786647049) (lf 1130512369127571492) (lf 26940786647049) (lf 26940786647049)) (node (lf 135804250415303) (lf 891820483057057840) (lf 135804250415303) (lf 135804250415303)) (lf 3457321) (lf 756691605259616286))) (node (node (node (lf 4765048839) (lf 963865983540854830) (lf 4765048839) (lf 4765048839)) (node (lf 7852154917) (lf 140754334449752) (lf 7852154917) (lf 7852154917)) (lf 6778560549) (lf 3252619)) (node (node (lf 172051) (lf 1130522262853320712) (lf 172051) (lf 172051)) (node (lf 532543) (lf 1098955282677366796) (lf 532543) (lf 532543)) (lf 17248919785) (lf 107213658783784)) (node (node (lf 10551960982613777367054) (lf 1130511268542185492) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302231115) (lf 17181474884) (lf 5302231115) (lf 5302231115)) (lf 3162371) (lf 138546787385411)) (node (node (lf 101716168319113) (lf 1062940781927301158) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973385241) (lf 7969885260326791331908) (lf 5973385241) (lf 5973385241)) (lf 3522869) (lf 7822284265248361283614)))) (node (node (node (node (lf 1106053) (lf 6420241649148895789096) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 138005084799024) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728667) (lf 1153049062452035672) (lf 1728667) (lf 1728667)) (lf 3457357)) (node (node (lf 11342520453) (lf 7896161332227578953792) (lf 11342520453) (lf 11342520453)) (node (lf 1107986675349635222) (lf 101164197019656) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 6912794663) (lf 3506559)) (node (node (lf 10268893331) (lf 1130494775330652172) (lf 10268893331) (lf 10268893331)) (node (lf 140750441922748) (lf 9002749779680795328532) (lf 140750441922748) (lf 140750441922748)) (lf 138554908754148) (lf 1135001675037114412)) (node (node (lf 8412490009117514285188) (lf 1130537656955863062) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1744981) (lf 9002758795676143108132) (lf 1744981) (lf 1744981)) (lf 3244303) (lf 9297933715856727310360))) (node (node (node (lf 2483101701) (lf 783720898263105580) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 1130522266879852612) (lf 61026184060967) (lf 61026184060967)) (lf 14967038111) (lf 3473755)) (node (node (lf 11610988677) (lf 138546787385420) (lf 11610988677) (lf 11610988677)) (node (lf 12416524441) (lf 8560117987306438590472) (lf 12416524441) (lf 12416524441)) (lf 128108541542568) (lf 89620398997528)) (node (node (lf 31337759301641) (lf 1107970729880502284) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115941660810297348) (lf 129753378816036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986683961) (lf 954870336271843392)) (node (node (lf 1384489) (lf 16846258284) (lf 1384489) (lf 1384489)) (node (lf 9003002018649834406084) (lf 1098969576328527910) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490079) (lf 963853888912982040))) (node (node (node (lf 13221798021) (lf 9298113870836938735660) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622121) (lf 1130533262130511942) (lf 35737416622121) (lf 35737416622121)) (lf 1925315) (lf 3342697)) (node (node (lf 1171597) (lf 738675560167014408) (lf 1171597) (lf 1171597)) (node (lf 1466523) (lf 81373255860236) (lf 1466523) (lf 1466523)) (lf 1957999) (lf 1134996726899245086)) (node (node (lf 972878684850667656) (lf 1071941932995690510) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1035945575395639430) (lf 16375513136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 208915598835820) (lf 138549404860492)) (node (node (lf 57727112224777) (lf 1071946881670430756) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191327264458147414166) (lf 140750776483888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3359023) (lf 774706002561171486))) (node (node (node (lf 13355786375) (lf 7896161322331974303790) (lf 13355786375) (lf 13355786375)) (node (lf 7852204053) (lf 1130534363923857512) (lf 7852204053) (lf 7852204053)) (lf 15638241445) (lf 3449251)) (node (node (lf 172037) (lf 1130533257969762312) (lf 172037) (lf 172037)) (node (lf 1581247) (lf 108861181181966) (lf 1581247) (lf 1581247)) (lf 140753462198504) (lf 878297596391964716)) (node (node (lf 999903581552459918) (lf 1044920335634071572) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1495254455082893324) (lf 135253218738246) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 3227907) (lf 7084261376612771282968)) (node (node (lf 828755251310133384) (lf 1098969578946330662) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311441764505) (lf 8560262135479863541828) (lf 119311441764505) (lf 119311441764505)) (lf 3375425) (lf 86866653675550)))) (node (node (node (node (lf 1138823) (lf 774711501327269928) (lf 1138823) (lf 1138823)) (node (lf 11068532859376786243596) (lf 1130511270958104632) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16980353237) (lf 1153052362060709992) (lf 16980353237) (lf 16980353237)) (lf 3162451)) (node (node (lf 1006739467) (lf 5235114056) (lf 1006739467) (lf 1006739467)) (node (lf 4362543145) (lf 17180983304) (lf 4362543145) (lf 4362543145)) (lf 15638257831) (lf 774702701744513048)) (node (node (lf 10268893319) (lf 882790748511567884) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 9002839851673342902292) (lf 565315) (lf 565315)) (lf 138554908639444) (lf 107214061273134)) (node (node (lf 10846892702916925472774) (lf 16845684774) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 64327403610181) (lf 1044925280483147812) (lf 64327403610181) (lf 64327403610181)) (lf 3424537) (lf 7895990173451506008088))) (node (node (node (lf 4630618117) (lf 7822284272944942678060) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 1130533261996294212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 23623114846) (lf 3375457)) (node (node (lf 43432789794827) (lf 963886874932985940) (lf 43432789794827) (lf 43432789794827)) (node (lf 417835) (lf 1153029265873731592) (lf 417835) (lf 417835)) (lf 9224444023324234301610) (lf 756694358199435294)) (node (node (lf 10330573028832560988180) (lf 10403037198) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 116561454579844) (lf 101166210285606) (lf 116561454579844) (lf 116561454579844)) (lf 7047159865) (lf 105559559266368)) (node (node (lf 57727112241189) (lf 16846340214) (lf 57727112241189) (lf 57727112241189)) (node (lf 9003002017000365523092) (lf 8560262118987189125158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227941) (lf 83569326800920))) (node (node (node (lf 1543577607) (lf 864786790799114286) (lf 1543577607) (lf 1543577607)) (node (lf 1369129474381430828) (lf 1130537660177088582) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1876069) (lf 3309933)) (node (node (lf 1543675923) (lf 85221278351368) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 127552744914956) (lf 2056347) (lf 2056347)) (lf 16040911023) (lf 783718705078321192)) (node (node (lf 19059081228) (lf 698140415546802196) (lf 19059081228) (lf 19059081228)) (node (lf 40136939708425) (lf 127555697705016) (lf 40136939708425) (lf 40136939708425)) (lf 9445872513899808129212) (lf 13087014990)) (node (node (lf 57728185999369) (lf 1130504672680280102) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076798001593970114710) (lf 140753461166128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211569) (lf 7084333437505344225310))) (node (node (node (lf 13355901063) (lf 105558351347776) (lf 13355901063) (lf 13355901063)) (node (lf 1387172460662915092) (lf 1071986464089030764) (lf 1387172460662915092) (lf 1387172460662915092)) (lf 16443547813) (lf 3375485)) (node (node (lf 83572884127876) (lf 1130538755527983112) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564831) (lf 140747018207246) (lf 1564831) (lf 1564831)) (lf 7986896979) (lf 94562832187427)) (node (node (lf 417827) (lf 1130534358286712852) (lf 417827) (lf 417827)) (node (lf 12322920488879339946054) (lf 129757942218856) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3416479) (lf 7895918115857467949080)) (node (node (lf 1044936279962452104) (lf 138001057775664) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564376728) (lf 1153051260133146692) (lf 14564376728) (lf 14564376728)) (lf 3522881) (lf 1134993975838048286)))) (node (node (node (node (lf 1335435) (lf 864783493874843688) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674276) (lf 1130531062167699512) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 794719) (lf 3375445)) (node (node (lf 7453250302387237781643) (lf 117653516173384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 466985) (lf 747672308155727880) (lf 466985) (lf 466985)) (lf 16577781959) (lf 783715955561054232)) (node (node (lf 10671546503) (lf 1044920335097200652) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 738672805482364950) (lf 1614019) (lf 1614019)) (lf 974935) (lf 95663954616366)) (node (node (lf 10847144907794593103878) (lf 13154607172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12544308436063486623764) (lf 140748494602276) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3440925) (lf 864774696573861912))) (node (node (node (lf 10000343173) (lf 1135001672419442732) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 1130538759554515012) (lf 855780147877691534) (lf 855780147877691534)) (lf 1925349) (lf 3514795)) (node (node (lf 9961593105863866925062) (lf 698134917183275016) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548459) (lf 1153030365385375752) (lf 1548459) (lf 1548459)) (lf 68726792429645) (lf 864780749256523806)) (node (node (lf 119309428007063) (lf 85221681004558) (lf 119309428007063) (lf 119309428007063)) (node (lf 47834058006599) (lf 130853024677926) (lf 47834058006599) (lf 47834058006599)) (lf 1693417238545760312) (lf 13086867528)) (node (node (lf 31338833174537) (lf 90170355744804) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426781003799) (lf 1153055656166457382) (lf 65426781003799) (lf 65426781003799)) (lf 3227943) (lf 963853889584152600))) (node (node (node (lf 2617368583) (lf 7896071250339426730030) (lf 2617368583) (lf 2617368583)) (node (lf 1990835) (lf 1130531064315183192) (lf 1990835) (lf 1990835)) (lf 7047258149) (lf 3244399)) (node (node (lf 12013707411) (lf 882790748243132424) (lf 12013707411) (lf 12013707411)) (node (lf 16980091053) (lf 8707601870102859120652) (lf 16980091053) (lf 16980091053)) (lf 1958125) (lf 92369916100648)) (node (node (lf 1302559) (lf 137998641790996) (lf 1302559) (lf 1302559)) (node (lf 57730333745221) (lf 118760409858116) (lf 57730333745221) (lf 57730333745221)) (lf 210014103650366) (lf 116561319559252)) (node (node (lf 128104447402149) (lf 1130512369261789222) (lf 128104447402149) (lf 128104447402149)) (node (lf 5973401673) (lf 8560181064089500958776) (lf 5973401673) (lf 5973401673)) (lf 3375413) (lf 9297942726354516951070))) (node (node (node (lf 9740061028098481635332) (lf 105558351380544) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819308711) (lf 1130537662861443182) (lf 12819308711) (lf 12819308711)) (lf 7449944167) (lf 3473789)) (node (node (lf 116558232961156) (lf 1130484879725854732) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441187619047669808) (lf 90169885884436) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 2007157) (lf 107213927055404)) (node (node (lf 1466531) (lf 738675561106538518) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 135255768875116) (lf 5839167571) (lf 5839167571)) (lf 3547567) (lf 7084306412609045069848)) (node (node (lf 11611234443) (lf 138001997414448) (lf 11611234443) (lf 11611234443)) (node (lf 1810643) (lf 1153040265150922822) (lf 1810643) (lf 1810643)) (lf 3227973) (lf 1134993975838081054))))) (node (node (node (node (node (lf 90117) (lf 9298113863140357341214) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 138004547862576) (lf 59926672416811) (lf 59926672416811)) (node (lf 2056415) (lf 1153056757825585222) (lf 2056415) (lf 2056415)) (lf 3293511)) (node (node (lf 10268778631) (lf 963875879145553984) (lf 10268778631) (lf 10268778631)) (node (lf 855785096216887446) (lf 90169080578056) (lf 855785096216887446) (lf 855785096216887446)) (lf 7449927751) (lf 3408255)) (node (node (lf 10256777027746147745798) (lf 738675560435449868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115624304824) (lf 134150351650836) (lf 106115624304824) (lf 106115624304824)) (lf 139104664576213) (lf 94564442800163)) (node (node (lf 125905692598437) (lf 1130531059885998102) (lf 125905692598437) (lf 125905692598437)) (node (lf 16309199059) (lf 6789149506826970382372) (lf 16309199059) (lf 16309199059)) (lf 3326217) (lf 774702703892070424))) (node (node (node (lf 1089541) (lf 954855486422417448) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 891820488761327684) (lf 26941189349415) (lf 26941189349415)) (lf 778319) (lf 3490135)) (node (node (lf 5167751181) (lf 6443089996) (lf 5167751181) (lf 5167751181)) (node (lf 3825541145) (lf 1044909887320358920) (lf 3825541145) (lf 3825541145)) (lf 13282128667113555558440) (lf 107212584845336)) (node (node (lf 13745439023113) (lf 1130534357749841932) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 107763145932836) (lf 46734412161093) (lf 46734412161093)) (lf 7986913337) (lf 107215269232704)) (node (node (lf 11745419399) (lf 15570526312) (lf 11745419399) (lf 11745419399)) (node (lf 119311307415701) (lf 1153055656032239652) (lf 119311307415701) (lf 119311307415701)) (lf 3408159) (lf 83569326751768))) (node (node (node (lf 13221601413) (lf 94564443078700) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 1044943975603830854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1892547) (lf 3178857)) (node (node (lf 11745353871) (lf 1130485978969063432) (lf 11745353871) (lf 11745353871)) (node (lf 1564827) (lf 1153049057083326472) (lf 1564827) (lf 1564827)) (lf 15906676909) (lf 963877533244899358)) (node (node (lf 828746454143238280) (lf 1044920335231418382) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 126458200121538) (lf 15570108464) (lf 126458200121538) (lf 126458200121538)) (lf 208915598835820) (lf 138551552344136)) (node (node (lf 57727649128485) (lf 1044925283906158628) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311441649815) (lf 1044942872669356080) (lf 119311441649815) (lf 119311441649815)) (lf 3375405) (lf 9297915704756752678942))) (node (node (node (lf 9597689991) (lf 95662746730542) (lf 9597689991) (lf 9597689991)) (node (lf 7852154901) (lf 1062977065811017832) (lf 7852154901) (lf 7852154901)) (lf 15906709733) (lf 3375481)) (node (node (lf 204821) (lf 1044920334828765192) (lf 204821) (lf 204821)) (node (lf 4228243487) (lf 91268994875406) (lf 4228243487) (lf 4228243487)) (lf 1941737) (lf 1134999476013858856)) (node (node (lf 855771350710796430) (lf 891797948303196180) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 59928551710733) (lf 118760544075846) (lf 59928551710733) (lf 59928551710733)) (lf 3187075) (lf 138551552344160)) (node (node (lf 128105521160357) (lf 1130533259983028262) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510288969) (lf 8560181070686570725444) (lf 6510288969) (lf 6510288969)) (lf 3359035) (lf 864777996316704798)))) (node (node (node (node (lf 1204357) (lf 774711499716657192) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 138005219033136) (lf 59926403915789) (lf 59926403915789)) (node (lf 2056395) (lf 1153051261475323992) (lf 2056395) (lf 2056395)) (lf 3490125)) (node (node (lf 92919001325701) (lf 954868680561950784) (lf 92919001325701) (lf 92919001325701)) (node (lf 1107989974287171734) (lf 107761266884616) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 16040927463) (lf 3539327)) (node (node (lf 87421443301511) (lf 85221546786828) (lf 87421443301511) (lf 87421443301511)) (node (lf 140750441922744) (lf 9002758786880050085908) (lf 140750441922744) (lf 140750441922744)) (lf 138554908754132) (lf 1135014320024813612)) (node (node (lf 1026913085091496068) (lf 11007123492) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 64327135158341) (lf 1153012775078117412) (lf 64327135158341) (lf 64327135158341)) (lf 3162391) (lf 7084333434206809341976))) (node (node (node (lf 4630585349) (lf 783720899605282860) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 1044942876092203076) (lf 61026184060943) (lf 61026184060943)) (lf 193520556818520) (lf 3490139)) (node (node (lf 94567463469188) (lf 963886874261880910) (lf 94567463469188) (lf 94567463469188)) (node (lf 106115288604825) (lf 7305793433487435923464) (lf 106115288604825) (lf 106115288604825)) (lf 7449976939) (lf 83569326710808)) (node (node (lf 31337759285257) (lf 1130538755796418572) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115943859833552900) (lf 134151425392676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852597337) (lf 963877535526600768)) (node (node (lf 26940786663461) (lf 15973179502) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117540287063797563540) (lf 140748628820006) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522847) (lf 83569326784536))) (node (node (node (lf 7231862348606289805445) (lf 963864884700430380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416605737) (lf 1071965573368102982) (lf 35737416605737) (lf 35737416605737)) (lf 1990851) (lf 3178861)) (node (node (lf 1171593) (lf 1130493675550572552) (lf 1171593) (lf 1171593)) (node (lf 2056371) (lf 9395634188) (lf 2056371) (lf 2056371)) (lf 7449731119) (lf 1135014319085289502)) (node (node (lf 1302683) (lf 1130534357884059662) (lf 1302683) (lf 1302683)) (node (lf 1035945575395639430) (lf 2097200) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 141304224719085) (lf 138551552344140)) (node (node (lf 31339370061833) (lf 1107975678689460260) (lf 31339370061833) (lf 31339370061833)) (node (lf 9076798002144061571222) (lf 1044953867785797680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408175) (lf 7822194193255813709854))) (node (node (node (lf 10134610055) (lf 954858784957300782) (lf 10134610055) (lf 10134610055)) (node (lf 7852040213) (lf 1130537662458789992) (lf 7852040213) (lf 7852040213)) (lf 15906676933) (lf 3539321)) (node (node (lf 696341) (lf 1071941932593037320) (lf 696341) (lf 696341)) (node (lf 12953575599) (lf 127552879132686) (lf 12953575599) (lf 12953575599)) (lf 1990771) (lf 864785690750451747)) (node (node (lf 303139) (lf 1130531059751780372) (lf 303139) (lf 303139)) (node (lf 12249124496039062568972) (lf 17181491270) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3260675) (lf 711652308840333336)) (node (node (lf 1044936279962468516) (lf 1130537658029604902) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14564376788) (lf 1153040265016705092) (lf 14564376788) (lf 14564376788)) (lf 3408193) (lf 954849988058873886)))) (node (node (node (node (lf 1204359) (lf 7084333443002902364200) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 891813891691561016) (lf 103915460010125) (lf 103915460010125)) (lf 1826911) (lf 3277139)) (node (node (lf 5033271307) (lf 117653516157000) (lf 5033271307) (lf 5033271307)) (node (lf 4362543129) (lf 738665108900970504) (lf 4362543129) (lf 4362543129)) (lf 16577847527) (lf 774708756306296856)) (node (node (lf 14429659287) (lf 891797947766325260) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 9002983966861419020308) (lf 581699) (lf 581699)) (lf 2023543) (lf 963865988708352046)) (node (node (lf 10847144907794660253730) (lf 1269808) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48933972254741) (lf 1062939679261065252) (lf 48933972254741) (lf 48933972254741)) (lf 3522841) (lf 783709904489005080))) (node (node (node (lf 4630683653) (lf 864785692898099244) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 1071964473856475204) (lf 96218744414351) (lf 96218744414351)) (lf 23623114840) (lf 3408225)) (node (node (lf 25840603750407) (lf 9298122900026426048596) (lf 25840603750407) (lf 25840603750407)) (node (lf 172627486720042) (lf 7969885227341442498568) (lf 172627486720042) (lf 172627486720042)) (lf 1941613) (lf 774708756708950046)) (node (node (lf 10330573028832560971784) (lf 738675560569667598) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 125357547602052) (lf 107763280150566) (lf 125357547602052) (lf 125357547602052)) (lf 1693418338862825528) (lf 107215269396544)) (node (node (lf 31339370061863) (lf 2097307) (lf 31339370061863) (lf 31339370061863)) (node (lf 9003002018649834291348) (lf 1153040263003439142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309861) (lf 1134990677303214104))) (node (node (node (lf 2617319431) (lf 864786791067549742) (lf 2617319431) (lf 2617319431)) (node (lf 417811) (lf 1107994370387132486) (lf 417811) (lf 417811)) (lf 7315726437) (lf 3342701)) (node (node (lf 5570207763) (lf 137997836484616) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150015983770) (lf 17181016076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 131407344877742) (lf 864783498371137576)) (node (node (lf 2326548) (lf 738675560972320788) (lf 2326548) (lf 2326548)) (node (lf 57730333745223) (lf 129754720993336) (lf 57730333745223) (lf 57730333745223)) (lf 9335178535360133824700) (lf 138549404860494)) (node (node (lf 89464347826477860678582308) (lf 882796796832153638) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1777753) (lf 140753863868464) (lf 1777753) (lf 1777753)) (lf 3244337) (lf 783713201413275678))) (node (node (node (lf 13356032135) (lf 954868679756546112) (lf 13356032135) (lf 13356032135)) (node (lf 12416606375) (lf 1130534364192292972) (lf 12416606375) (lf 12416606375)) (lf 15369543845) (lf 3391869)) (node (node (lf 954846693886673028) (lf 140754333794312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819226783) (lf 1153022669206519822) (lf 12819226783) (lf 12819226783)) (lf 16577896691) (lf 107213927022636)) (node (node (lf 1351843) (lf 1130537656821645332) (lf 1351843) (lf 1351843)) (node (lf 12322848423038629232654) (lf 130857453863016) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3449251) (lf 711652310450946072)) (node (node (lf 1400875) (lf 107762541953072) (lf 1400875) (lf 1400875)) (node (lf 14564360344) (lf 1153052359644790852) (lf 14564360344) (lf 14564360344)) (lf 3547567) (lf 86866653708318)))) (node (node (node (node (lf 1597579) (lf 954855485617012776) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 1130534360702631992) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510338079) (lf 3391829)) (node (node (lf 1155085) (lf 116554675683400) (lf 1155085) (lf 1155085)) (node (lf 466969) (lf 9002758780282980319240) (lf 466969) (lf 466969)) (lf 16577781927) (lf 878297595049787416)) (node (node (lf 14429708439) (lf 1130531059214909452) (lf 14429708439) (lf 14429708439)) (node (lf 1630403) (lf 7231952421693516349462) (lf 1630403) (lf 1630403)) (lf 16577781975) (lf 107214061436974)) (node (node (lf 11745435815) (lf 16845930564) (lf 11745435815) (lf 11745435815)) (node (lf 12544308436063486509076) (lf 8560118002699601379364) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3473693) (lf 7896071238244798824472))) (node (node (node (lf 11074084997) (lf 94563235102764) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 140750642962500) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990885) (lf 3539297)) (node (node (lf 10671480971) (lf 1130480481410842632) (lf 10671480971) (lf 10671480971)) (node (lf 1548443) (lf 8560262102494514708488) (lf 1548443) (lf 1548443)) (lf 59930162339885) (lf 878307491057238046)) (node (node (lf 101715094446217) (lf 882790748645785614) (lf 101715094446217) (lf 101715094446217)) (node (lf 56630687948871) (lf 134151559610406) (lf 56630687948871) (lf 56630687948871)) (lf 2072827) (lf 116553870278691)) (node (node (lf 57728185999399) (lf 828752501791981604) (lf 57728185999399) (lf 57728185999399)) (node (lf 65426780905495) (lf 882806686598234160) (lf 65426780905495) (lf 65426780905495)) (lf 3309863) (lf 9298122867041077215256))) (node (node (node (lf 4764852231) (lf 864786792409727022) (lf 4764852231) (lf 4764852231)) (node (lf 16308920467) (lf 1130534362850115672) (lf 16308920467) (lf 16308920467)) (lf 7315693637) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 1130511267736879112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 9002749775282748817420) (lf 1564735) (lf 1564735)) (lf 17248936169) (lf 107213658619944)) (node (node (lf 1288081172555022350) (lf 828747553519894548) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 48933166948361) (lf 127556503011396) (lf 48933166948361) (lf 48933166948361)) (lf 1720439936224313406) (lf 1135023665269669972)) (node (node (lf 101716168335497) (lf 1130522264866586662) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973401625) (lf 1153030368606601272) (lf 5973401625) (lf 5973401625)) (lf 3391797) (lf 864777994706092062))) (node (node (node (lf 9740205152082650513412) (lf 954868679756578880) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416508055) (lf 1130538762373087342) (lf 12416508055) (lf 12416508055)) (lf 7986815079) (lf 3506557)) (node (node (lf 116558434312324) (lf 698140415009931276) (lf 116558434312324) (lf 116558434312324)) (node (lf 175926223028280) (lf 9932505108) (lf 175926223028280) (lf 175926223028280)) (lf 8389566549) (lf 94568939372588)) (node (node (lf 1351717) (lf 1130504671606538262) (lf 1351717) (lf 1351717)) (node (lf 7718232147) (lf 17181802604) (lf 7718232147) (lf 7718232147)) (lf 3178761) (lf 756688305382555672)) (node (node (lf 11745452171) (lf 138003205521456) (lf 11745452171) (lf 11745452171)) (node (lf 2056413) (lf 9076843028238220197958) (lf 2056413) (lf 2056413)) (lf 3293509) (lf 86867861684254))))) (node (node (node (node (node (lf 155655) (lf 963857188119035934) (lf 155655) (lf 155655)) (node (lf 26941055082509) (lf 130852286480432) (lf 26941055082509) (lf 26941055082509)) (node (lf 1826971) (lf 8707908156658962727000) (lf 1826971) (lf 1826971)) (lf 3342663)) (node (node (lf 11342520455) (lf 105559559356480) (lf 11342520455) (lf 11342520455)) (node (lf 1107989974287270054) (lf 91268592222216) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 7449927719) (lf 3441023)) (node (node (lf 10256777031044749778950) (lf 1130493675819008012) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1153027620231151800) (lf 17181081620) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104664461525) (lf 94568939520044)) (node (node (lf 774711505958748292) (lf 1071941933532561430) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14295916691) (lf 8560036937906308562980) (lf 14295916691) (lf 14295916691)) (lf 3244301) (lf 7895981166252251250712))) (node (node (node (lf 872488965) (lf 963862685677174824) (lf 872488965) (lf 872488965)) (node (lf 61026184060971) (lf 1130512371275055172) (lf 61026184060971) (lf 61026184060971)) (lf 6375989279) (lf 3359067)) (node (node (lf 9887797121270128132100) (lf 116554675683404) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953526441) (lf 1098953083654111240) (lf 12953526441) (lf 12953526441)) (lf 15638257833) (lf 89620398833688)) (node (node (lf 31337759301653) (lf 1098963530625744908) (lf 31337759301653) (lf 31337759301653)) (node (lf 42336097181701) (lf 108862657576996) (lf 42336097181701) (lf 42336097181701)) (lf 7986815065) (lf 105558351282211)) (node (node (lf 15503581351) (lf 16846225512) (lf 15503581351) (lf 15503581351)) (node (lf 134704738771093) (lf 828753594659766310) (lf 134704738771093) (lf 134704738771093)) (lf 3440927) (lf 83568118824984))) (node (node (node (lf 11074183301) (lf 7896161321232462676012) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365801) (lf 1130531063107223622) (lf 26941189365801) (lf 26941189365801)) (lf 1892515) (lf 3211625)) (node (node (lf 783713206178758790) (lf 10402988040) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 1153052355618258952) (lf 2056383) (lf 2056383)) (lf 16980484269) (lf 89620801650718)) (node (node (lf 972861642219094152) (lf 1130531059349127182) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117661100425350) (lf 15838576688) (lf 117661100425350) (lf 117661100425350)) (lf 25502392436) (lf 10939531340)) (node (node (lf 31338833158153) (lf 1062939682415673380) (lf 31338833158153) (lf 31338833158153)) (node (lf 135804250415255) (lf 140750642249776) (lf 135804250415255) (lf 135804250415255)) (lf 3391789) (lf 7084324430306089467934))) (node (node (node (lf 10134560903) (lf 95663954690094) (lf 10134560903) (lf 10134560903)) (node (lf 3825508373) (lf 1130533264412213352) (lf 3825508373) (lf 3825508373)) (lf 16443580645) (lf 3408249)) (node (node (lf 5704458261) (lf 1130531058946473992) (lf 5704458261) (lf 5704458261)) (node (lf 516143) (lf 9529851918) (lf 516143) (lf 516143)) (lf 2105581) (lf 1135014319756378152)) (node (node (lf 999886538786652302) (lf 972862741596012564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 59928551661581) (lf 127556637229126) (lf 59928551661581) (lf 59928551661581)) (lf 3195139) (lf 6346391613663047041048)) (node (node (lf 128104447385737) (lf 1071947981182058534) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510288921) (lf 9076689904751377694788) (lf 6510288921) (lf 6510288921)) (lf 3391803) (lf 9298023791147809767454)))) (node (node (node (node (lf 1335429) (lf 774711499985092648) (lf 1335429) (lf 1335429)) (node (lf 11068262641749675245580) (lf 17181925424) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1663131) (lf 1153052360986968152) (lf 1663131) (lf 1663131)) (lf 3359055)) (node (node (lf 11342651529) (lf 963875879816708160) (lf 11342651529) (lf 11342651529)) (node (lf 1107989973884518550) (lf 108860778528776) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 16577798375) (lf 734173610880778264)) (node (node (lf 10671562903) (lf 828747552983023628) (lf 10671562903) (lf 10671562903)) (node (lf 140750441906360) (lf 828743699055116308) (lf 140750441906360) (lf 140750441906360)) (lf 134706416615636) (lf 864786796906020910)) (node (node (lf 1026915284114751620) (lf 16845668388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734814781461) (lf 828752495148138532) (lf 46734814781461) (lf 46734814781461)) (lf 3211543) (lf 783709902878392344))) (node (node (node (lf 1409392645) (lf 864785691555921964) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810447) (lf 1130531062973005892) (lf 61026049810447) (lf 61026049810447)) (lf 193520556818520) (lf 3539291)) (node (node (lf 1171471) (lf 117654187327566) (lf 1171471) (lf 1171471)) (node (lf 105565532782744) (lf 7969876220142187741192) (lf 105565532782744) (lf 105565532782744)) (lf 16040960235) (lf 107212585041944)) (node (node (lf 48929945329673) (lf 140747891376140) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182341) (lf 17181212708) (lf 125908377182341) (lf 125908377182341)) (lf 7852597305) (lf 105559559241763)) (node (node (lf 31338833174565) (lf 16846274670) (lf 31338833174565) (lf 31338833174565)) (node (lf 9003002018649834406036) (lf 8560118003799113007142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178789) (lf 1134990677303197720))) (node (node (node (lf 1105927) (lf 9298122878036193493036) (lf 1105927) (lf 1105927)) (node (lf 11215908654132681343016) (lf 1130534361642156102) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1990819) (lf 3195245)) (node (node (lf 1155209) (lf 747682759421771784) (lf 1155209) (lf 1155209)) (node (lf 1400987) (lf 107761535320076) (lf 1400987) (lf 1400987)) (lf 13503516619794991923246) (lf 774711505823563816)) (node (node (lf 1269907) (lf 1098963530759962638) (lf 1269907) (lf 1269907)) (node (lf 48933166964805) (lf 107764488110136) (lf 48933166964805) (lf 48933166964805)) (lf 9445872513900345131196) (lf 117660831105102)) (node (node (lf 57728186064937) (lf 91269867372582) (lf 57728186064937) (lf 57728186064937)) (node (lf 9076770979996205891734) (lf 140751984590896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457327) (lf 774706003769131038))) (node (node (node (lf 11208351879) (lf 963865984212058158) (lf 11208351879) (lf 11208351879)) (node (lf 1387172460663029796) (lf 1130538761970434152) (lf 1387172460663029796) (lf 1387172460663029796)) (lf 15906676901) (lf 3187075)) (node (node (lf 117108257235091) (lf 1130534357481406472) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575583) (lf 130851414065166) (lf 12953575583) (lf 12953575583)) (lf 7986913395) (lf 864785697394393132)) (node (node (lf 319523) (lf 1130533258775068692) (lf 319523) (lf 319523)) (node (lf 61028197556239) (lf 127557845188696) (lf 61028197556239) (lf 61028197556239)) (lf 3293443) (lf 711652309108768792)) (node (node (lf 1044928033423917192) (lf 1130538757541249062) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311374647448) (lf 9076843027138708570180) (lf 119311374647448) (lf 119311374647448)) (lf 3473729) (lf 963857187447832606)))) (node (node (node (node (lf 1335431) (lf 783718698971414568) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1130512370469748792) (lf 130303739076749) (lf 130303739076749)) (lf 6510338135) (lf 3293523)) (node (node (lf 9597722763) (lf 6443073608) (lf 9597722763) (lf 9597722763)) (node (lf 532537) (lf 9002749773083725561864) (lf 532537) (lf 532537)) (lf 16040911047) (lf 878296495538143256)) (node (node (lf 10671546515) (lf 972862741059141644) (lf 10671546515) (lf 10671546515)) (node (lf 614467) (lf 1153055654958497812) (lf 614467) (lf 614467)) (lf 974963) (lf 963877534318641198)) (node (node (lf 88859811084653856798556166) (lf 2056240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327403610133) (lf 1098968476816900132) (lf 64327403610133) (lf 64327403610133)) (lf 3375389) (lf 9297942723055982067736))) (node (node (node (lf 4630814725) (lf 94563100852268) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 1130534361507938372) (lf 131403384971407) (lf 131403384971407)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 43432789794823) (lf 1135023662652194900) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564861) (lf 8560181037701221892104) (lf 1564861) (lf 1564861)) (lf 68726792478797) (lf 878296495940796446)) (node (node (lf 101715094462601) (lf 747682759824424974) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026937276495052932) (lf 108862791794726) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1693418338862694456) (lf 1135012670153392192)) (node (node (lf 26940786663433) (lf 2097403) (lf 26940786663433) (lf 26940786663433)) (node (lf 1761367) (lf 1153049059096592422) (lf 1761367) (lf 1761367)) (lf 3162407) (lf 7896161310237346398232))) (node (node (node (lf 4764803079) (lf 864786791201767470) (lf 4764803079) (lf 4764803079)) (node (lf 942131) (lf 1130538759688732742) (lf 942131) (lf 942131)) (lf 7852597349) (lf 3162479)) (node (node (lf 5570224147) (lf 828747552714588168) (lf 5570224147) (lf 5570224147)) (node (lf 12953559213) (lf 738667307924226060) (lf 12953559213) (lf 12953559213)) (lf 16040960233) (lf 878307491728326696)) (node (node (lf 2326540) (lf 747682760227078164) (lf 2326540) (lf 2326540)) (node (lf 48933166964745) (lf 17181376568) (lf 48933166964745) (lf 48933166964745)) (lf 210014640652382) (lf 138551552344142)) (node (node (lf 101716168335525) (lf 1130511269750145062) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973401685) (lf 8560172056890246201400) (lf 5973401685) (lf 5973401685)) (lf 3309873) (lf 7822203200455068467230))) (node (node (node (lf 1122313) (lf 963875879145504832) (lf 1122313) (lf 1122313)) (node (lf 12416606359) (lf 1130537662727225452) (lf 12416606359) (lf 12416606359)) (lf 9003074085041038983332) (lf 3416479)) (node (node (lf 116558434312338) (lf 698136016963354636) (lf 116558434312338) (lf 116558434312338)) (node (lf 1581121) (lf 8560262105793049591822) (lf 1581121) (lf 1581121)) (lf 16577880275) (lf 94563100622883)) (node (node (lf 1368227) (lf 140754333892628) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 17181769832) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3482023) (lf 9297870665461944008728)) (node (node (lf 3154485291) (lf 138001863180336) (lf 3154485291) (lf 3154485291)) (node (lf 190221820510282) (lf 1153055658179723332) (lf 190221820510282) (lf 190221820510282)) (lf 3178821) (lf 954849988058906654)))) (node (node (node (node (lf 1335443) (lf 1134999473396187176) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674252) (lf 1130537659237564472) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 6376054863) (lf 3424597)) (node (node (lf 5167489035) (lf 1135023662652096584) (lf 5167489035) (lf 5167489035)) (node (lf 35737953443865) (lf 1153012773199069192) (lf 35737953443865) (lf 35737953443865)) (lf 15503777959) (lf 864774695634100248)) (node (node (lf 14429642887) (lf 1062934733606715404) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 91270471270436) (lf 1663171) (lf 1663171)) (lf 135805928259798) (lf 1135002774548742190)) (node (node (lf 127005338443943) (lf 13288824902) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704738771155) (lf 8560262117887677497380) (lf 134704738771155) (lf 134704738771155)) (lf 3490077) (lf 864774697781821464))) (node (node (node (lf 13221568645) (lf 954857684640301100) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 140754334285892) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1876163) (lf 3162467)) (node (node (lf 11745222795) (lf 1130481580922486792) (lf 11745222795) (lf 11745222795)) (node (lf 2056381) (lf 1153040260990173192) (lf 2056381) (lf 2056381)) (lf 68726792233005) (lf 107212987498526)) (node (node (lf 119307280490633) (lf 891797947900542990) (lf 119307280490633) (lf 119307280490633)) (node (lf 47834057990151) (lf 17181229094) (lf 47834057990151) (lf 47834057990151)) (lf 2056435) (lf 116561319460936)) (node (node (lf 57727112241161) (lf 882795697320525860) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151174) (lf 1044936275599491120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326247) (lf 1134990677303361560))) (node (node (node (lf 2617434119) (lf 9298023799943902789678) (lf 2617434119) (lf 2617434119)) (node (lf 3825623061) (lf 1130537661385048152) (lf 3825623061) (lf 3825623061)) (lf 7315693605) (lf 3342703)) (node (node (lf 1220629) (lf 891797947497889800) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 1153011673955860492) (lf 4362592303) (lf 4362592303)) (lf 1958121) (lf 92369916117032)) (node (node (lf 1288081174635470870) (lf 1130504671472320532) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259970569) (lf 130855037943876) (lf 57729259970569) (lf 57729259970569)) (lf 17249050817) (lf 117654187327555)) (node (node (lf 128105521160359) (lf 1044926383417786406) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510288981) (lf 8560262128882793775160) (lf 6510288981) (lf 6510288981)) (lf 3424565) (lf 864777994974527518))) (node (node (node (lf 79791760605869319544422404) (lf 963875879145537600) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16577405095) (lf 140754334629998) (lf 16577405095) (lf 16577405095)) (lf 7047274567) (lf 3539325)) (node (node (lf 1237015) (lf 1130485979237498892) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 101165002326036) (lf 175926223028272) (lf 175926223028272)) (lf 1024117) (lf 107213927071788)) (node (node (lf 3020234789) (lf 882790749182656534) (lf 3020234789) (lf 3020234789)) (node (lf 5839151123) (lf 17181818990) (lf 5839151123) (lf 5839151123)) (lf 3211529) (lf 756688306724732952)) (node (node (lf 15772016811) (lf 127553751547952) (lf 15772016811) (lf 15772016811)) (node (lf 1810587) (lf 1153049061244076102) (lf 1810587) (lf 1810587)) (lf 3162439) (lf 1134993975838097438))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134993975838244894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 134150821412912) (lf 59926672416805) (lf 59926672416805)) (node (lf 2056403) (lf 8781695132953935151192) (lf 2056403) (lf 2056403)) (lf 3375437)) (node (node (lf 10268778629) (lf 1135012667535769664) (lf 10268778629) (lf 10268778629)) (node (lf 1107989974287270038) (lf 9127198728) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 7986798663) (lf 3473791)) (node (node (lf 87421443301523) (lf 747682759690207244) (lf 87421443301523) (lf 87421443301523)) (node (lf 1153027620231151800) (lf 738671705970737172) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1135041812513980628) (lf 107213927219244)) (node (node (lf 1026915284316102818) (lf 1130534358420930582) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14430134419) (lf 8781397866791225835556) (lf 14430134419) (lf 14430134419)) (lf 3293453) (lf 774702705234247704))) (node (node (node (lf 1409359877) (lf 1134999473396383784) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 972885282054144068) (lf 26941189316623) (lf 26941189316623)) (lf 778271) (lf 3391835)) (node (node (lf 11610988683) (lf 117654187327564) (lf 11610988683) (lf 11610988683)) (node (lf 12953526425) (lf 140746615554056) (lf 12953526425) (lf 12953526425)) (lf 15638241449) (lf 107212584878104)) (node (node (lf 48929945346069) (lf 1130537656284774412) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 127554355527716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986815033) (lf 107215269249088)) (node (node (lf 8486285992611741450374) (lf 15838961772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704470204565) (lf 1044926379994775590) (lf 134704470204565) (lf 134704470204565)) (lf 3473695) (lf 954846689524023320))) (node (node (node (lf 13221666949) (lf 954857685445673004) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 1062958374113345606) (lf 35737416622125) (lf 35737416622125)) (lf 1990891) (lf 3309929)) (node (node (lf 9597722761) (lf 16845438984) (lf 9597722761) (lf 9597722761)) (node (lf 1466539) (lf 1153055654153191432) (lf 1466539) (lf 1466539)) (lf 1135037413930598572) (lf 86867861594142)) (node (node (lf 972878684850667668) (lf 1062934733740933134) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 126457193447558) (lf 15972810800) (lf 126457193447558) (lf 126457193447558)) (lf 25502392428) (lf 13087014988)) (node (node (lf 57728185999397) (lf 1130533259848810532) (lf 57728185999397) (lf 57728185999397)) (node (lf 135804116066455) (lf 1044943972181000240) (lf 135804116066455) (lf 135804116066455)) (lf 3457325) (lf 774706002426953758))) (node (node (node (lf 11208302727) (lf 95663954706478) (lf 11208302727) (lf 11208302727)) (node (lf 7852204069) (lf 1071984265065775208) (lf 7852204069) (lf 7852204069)) (lf 15638241477) (lf 3424633)) (node (node (lf 5704458261) (lf 1062934733338279944) (lf 5704458261) (lf 5704458261)) (node (lf 516127) (lf 107761669537806) (lf 516127) (lf 516127)) (lf 2105577) (lf 783720904101576748)) (node (node (lf 999903581552459926) (lf 1130522263658627092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1495254455082893380) (lf 134153707094086) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 3219847) (lf 6420178589958019465240)) (node (node (lf 128105521160329) (lf 1130534359494672422) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973286937) (lf 1153030369411907652) (lf 5973286937) (lf 5973286937)) (lf 3350935) (lf 86866519457822)))) (node (node (node (node (lf 1597573) (lf 774711500119310376) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 882806692436803640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9224371956932425629850) (lf 1153055659521900632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457359)) (node (node (lf 756688309476966532) (lf 1135012667535917120) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515577) (lf 127552476479496) (lf 1515577) (lf 1515577)) (lf 15638257863) (lf 756694357796782104)) (node (node (lf 118208171548823) (lf 1130504670935449612) (lf 118208171548823) (lf 118208171548823)) (node (lf 1597507) (lf 1098959680723877908) (lf 1597507) (lf 1597507)) (lf 1135041812513980628) (lf 107214061240366)) (node (node (lf 1368103) (lf 11141341222) (lf 1368103) (lf 1368103)) (node (lf 64327135158293) (lf 972867685371478052) (lf 64327135158293) (lf 64327135158293)) (lf 3277079) (lf 783709903146827800))) (node (node (node (lf 2483134469) (lf 864785691690139692) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 1062957274601717828) (lf 61026049777679) (lf 61026049777679)) (lf 193520556818520) (lf 3318163)) (node (node (lf 25840603750411) (lf 138546787385422) (lf 25840603750411) (lf 25840603750411)) (node (lf 516147) (lf 8560172030501967134728) (lf 516147) (lf 516147)) (lf 16040943787) (lf 1134996726496591896)) (node (node (lf 48932092846089) (lf 698140415144149006) (lf 48932092846089) (lf 48932092846089)) (node (lf 125358554259650) (lf 11140464678) (lf 125358554259650) (lf 125358554259650)) (lf 7852466233) (lf 105564055797824)) (node (node (lf 22542605918217) (lf 16846323828) (lf 22542605918217) (lf 22542605918217)) (node (lf 9002984002601856041108) (lf 1153022670817132582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195173) (lf 963853888912998424))) (node (node (node (lf 1006706695) (lf 1135001672419639340) (lf 1006706695) (lf 1006706695)) (node (lf 1369121227842879528) (lf 1098987171132375110) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 8929278100447367282850) (lf 3244397)) (node (node (lf 9530605704) (lf 1130494775062216712) (lf 9530605704) (lf 9530605704)) (node (lf 2056363) (lf 108861046964236) (lf 2056363) (lf 2056363)) (lf 16040943791) (lf 878296496611885096)) (node (node (lf 1269899) (lf 140747891392526) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 108863999754296) (lf 57729259987013) (lf 57729259987013)) (lf 9445872513900345000124) (lf 6443089987)) (node (node (lf 57727649128457) (lf 137999849750566) (lf 57727649128457) (lf 57727649128457)) (node (lf 9076798002144061472918) (lf 140753058463792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178801) (lf 9297933719155262193694))) (node (node (node (lf 13355835527) (lf 1135002771931267118) (lf 13355835527) (lf 13355835527)) (node (lf 1387172460663029780) (lf 140754334580840) (lf 1387172460663029780) (lf 1387172460663029780)) (lf 16443547845) (lf 3219847)) (node (node (lf 117108257235077) (lf 1130537656016338952) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564847) (lf 1153012773601722382) (lf 1564847) (lf 1564847)) (lf 7852679251) (lf 878307491996762156)) (node (node (lf 352291) (lf 1071941933398343700) (lf 352291) (lf 352291)) (node (lf 61028197523471) (lf 17181638744) (lf 61028197523471) (lf 61028197523471)) (lf 3326211) (lf 711652309242986520)) (node (node (lf 1044936279962468488) (lf 140754334040102) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311374647448) (lf 1153049061109858372) (lf 119311374647448) (lf 119311374647448)) (lf 3506497) (lf 86867861635102)))) (node (node (node (node (lf 1597575) (lf 783718700582027304) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 1130522266074546232) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510338127) (lf 3342675)) (node (node (lf 11476787339) (lf 138546787221576) (lf 11476787339) (lf 11476787339)) (node (lf 3825541145) (lf 1153011673687425032) (lf 3825541145) (lf 3825541145)) (lf 16040911015) (lf 783709901133471768)) (node (node (lf 14429642899) (lf 1130522263121756172) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 101165136543766) (lf 680003) (lf 680003)) (lf 974951) (lf 95668451147822)) (node (node (lf 10847144904496058220550) (lf 16845832248) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 64327135043605) (lf 1107975676205858852) (lf 64327135043605) (lf 64327135043605)) (lf 3391773) (lf 864774696439644184))) (node (node (node (lf 9463472261) (lf 94564443029548) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 1130537660042870852) (lf 131403384938639) (lf 131403384938639)) (lf 1892581) (lf 3490145)) (node (node (lf 43433863667727) (lf 1135024762163822678) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548467) (lf 9076689871766028861448) (lf 1548467) (lf 1548467)) (lf 59930564993069) (lf 783715955963707422)) (node (node (lf 119307280507017) (lf 1130494775464869902) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630279) (lf 127554489745446) (lf 1630279) (lf 1630279)) (lf 1693418338057388088) (lf 13086851144)) (node (node (lf 57727649128487) (lf 747687708499165220) (lf 57727649128487) (lf 57727649128487)) (node (lf 48934106488855) (lf 1153052357631524902) (lf 48934106488855) (lf 48934106488855)) (lf 3211559) (lf 954846690329395224))) (node (node (node (lf 1543626759) (lf 7822284274044454305838) (lf 1543626759) (lf 1543626759)) (node (lf 1466515) (lf 140754334302278) (lf 1466515) (lf 1466515)) (lf 7047258181) (lf 3211631)) (node (node (lf 10134659219) (lf 1130504670667014152) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 8560027917512914272268) (lf 16980123837) (lf 16980123837)) (lf 17248936173) (lf 107213658587176)) (node (node (lf 19059081228) (lf 1130494775867523092) (lf 19059081228) (lf 19059081228)) (node (lf 57729259986953) (lf 108864805060676) (lf 57729259986953) (lf 57729259986953)) (lf 210014640521278) (lf 963886881576763476)) (node (node (lf 92919941079177) (lf 891803996086911014) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510288983) (lf 1153029269094957112) (lf 6510288983) (lf 6510288983)) (lf 3326257) (lf 783713203023888414))) (node (node (node (lf 40134926082057) (lf 105559559307328) (lf 40134926082057) (lf 40134926082057)) (node (lf 16577405107) (lf 140754334613612) (lf 16577405107) (lf 16577405107)) (lf 1892455) (lf 3441021)) (node (node (lf 954846693886673028) (lf 698139315498287116) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1441187619047669808) (lf 1153052356020912142) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 9224480056519836713138) (lf 94568939356204)) (node (node (lf 1400995) (lf 16845553686) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 134156257230956) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 6346436649659320827928)) (node (node (lf 11745468587) (lf 108862053597232) (lf 11745468587) (lf 11745468587)) (node (lf 1827037) (lf 8560262136579375169606) (lf 1827037) (lf 1827037)) (lf 3195205) (lf 86867861667870)))) (node (node (node (node (lf 1597587) (lf 92365419806760) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 1130538758749208632) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 778327) (lf 3490133)) (node (node (lf 3020005381) (lf 117654187327560) (lf 3020005381) (lf 3020005381)) (node (lf 4362543145) (lf 882780298319101960) (lf 4362543145) (lf 4362543145)) (lf 1908841) (lf 864780748853870616)) (node (node (lf 7895918115861830975622) (lf 1130533258238197772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1728707) (lf 11006246948) (lf 1728707) (lf 1728707)) (lf 7986913385) (lf 1135014320159031342)) (node (node (lf 11342766215) (lf 16845946950) (lf 11342766215) (lf 11342766215)) (node (lf 134705007239381) (lf 1153040262869221412) (lf 134705007239381) (lf 134705007239381)) (lf 3522845) (lf 9298023787849274884120))) (node (node (node (lf 10000375941) (lf 963864884029259820) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 972886381565771846) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1876131) (lf 3309923)) (node (node (lf 10671480967) (lf 698139315229851656) (lf 10671480967) (lf 10671480967)) (node (lf 1564851) (lf 9003056017858387312648) (lf 1564851) (lf 1564851)) (lf 13429720636300764741676) (lf 107212987531294)) (node (node (lf 119309428007061) (lf 972862741193359374) (lf 119309428007061) (lf 119309428007061)) (node (lf 98531217785703672605851654) (lf 13153894448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056427) (lf 117660831105096)) (node (node (lf 31339370061861) (lf 891802896575283236) (lf 31339370061861) (lf 31339370061861)) (node (lf 135804653084887) (lf 140749836845104) (lf 135804653084887) (lf 135804653084887)) (lf 3375401) (lf 7822176178857304195102))) (node (node (node (lf 4764917767) (lf 95662612480046) (lf 4764917767) (lf 4764917767)) (node (lf 3422855189) (lf 1130538760896692312) (lf 3422855189) (lf 3422855189)) (lf 7852564549) (lf 3482023)) (node (node (lf 1677893651) (lf 1130512367248523272) (lf 1677893651) (lf 1677893651)) (node (lf 4362592287) (lf 1044912086343614476) (lf 4362592287) (lf 4362592287)) (lf 2105583) (lf 92365419733032)) (node (node (lf 1288081174635470862) (lf 882790749048438804) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57730333745161) (lf 134153572876356) (lf 57730333745161) (lf 57730333745161)) (lf 17249042624) (lf 138549404860512)) (node (node (lf 128104447402121) (lf 1130531060959739942) (lf 128104447402121) (lf 128104447402121)) (node (lf 5973385289) (lf 1153049060304551992) (lf 5973385289) (lf 5973385289)) (lf 3506485) (lf 864777995108745246))) (node (node (node (lf 9740205152083657170950) (lf 105559559340096) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16577405079) (lf 1130538762775740532) (lf 16577405079) (lf 16577405079)) (lf 7047274535) (lf 3359103)) (node (node (lf 47830836387863) (lf 10403020812) (lf 47830836387863) (lf 47830836387863)) (node (lf 141300197744825) (lf 107762072190996) (lf 141300197744825) (lf 141300197744825)) (lf 958549) (lf 954857684640038947)) (node (node (lf 88255274378863047984037892) (lf 1130511268676403222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102158438002440724053245970) (lf 17181868148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3227913) (lf 6420241640352802766872)) (node (node (lf 8633859947400709554314) (lf 138004279394352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1827027) (lf 1153052359779008582) (lf 1827027) (lf 1827027)) (lf 3211591) (lf 7896161313535881281566))))))
set_option maxRecDepth 524288 in
private def p19226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15a400345618ac2001a2b6c56d000d15be2b780069a0b12541a143b380b60eca66ec06119b9332618d8cc8998705cc6614ca982ea32a21c1c53d070505fe22e817e996301846584505884a14122b3c3190acd340e1758c48868b01c41a24c878632321a63cc07118f1036e0a680da89ef14f427b41ff82ee07fa0d3c175034d06360b9818c831705cc0c5418782e6061a0c4c17303110cc618c83308a9f14ec2a7454d8a7615320c2c173030905960a5816482c7052c0b145538a76154a199c31906650cbe18c832e98fb0c6463e4d01858e0b04142421f820e008210dc21b0572087a666c033199932960db8ca499ff01a467ec49518e10a2e18d83c1051533ee2358ce68b7b179c2de4cf9839a128a67bc27305a532960b682291949328e65184a299171064645461b8cea186a666c31108ae333217bcc3705ed0ede18983b699eb01cc633432986220ca20cbc16d032d335e0b683b3045e335a1dbc3b70681333e0b68cce89e7115c23c84a2810313cc237808099e7126c28e46498b0619242514cf18c92160a093c0d1024e040a653c13b194d19be6558078868f0c6c03483468cc312ac266464d8cde193232cc6610cb133be104845b06ca12fa676c5b5049d33ae09e8ca78072023a32ec4cd0b7a179c32e43a388ce0e8c65345e38d02178c1594cdb82da06d466d43b389060dbc19f43af875e0fe41d9433586320cd2300c0b90b121802650c2c7047116d665085b4887710ec28e4ce985d20a0c15b83028b1719b42c54ce78632010c19944bf895612fa672c0d10205334e2218445004109d613a82d299070c4c2438cdd0c07334c301448d8636123464143a788ce12a2040c3a70a1901fe03f80010101337e188802b0651329e18c8cde8bef329c2fb4ce380560f3a670c4f30a39337e023833499bb05b4244819699b7089c0ca4cd98442031266bc60319a60652648c03f192117f62fe81290cda15ec03e4cd598c217fa669c62f0b75111e22384d299a332643214ccf845206521e7c31108be0e4419443cd879a0ffc1e745ab80e616aa666c393065119ce23783a10ce5121e24383bb06811606323807d069318bc2c04065826e0194047428b893201a41a4428985120afc1454ccb88ca12a202ec16d00b91626330858880bb11fc02e819686870c6c1a1458f8cb6163a664c06f068d331e087842907952c165bf8b2d04d62c12288c1730082061206bc0d701e1142e288843b0a15331633c85c78cbe171a661c473031933062798508997f0bbc14146498bce19220bfc16b005e082c0bf4cbd8a76157a65dc2eb18d532e615c82c1061132de28e828107910e0e1c184f68cff015433f4cb5855603c2659c2eb060532c6244833f86260cfa657c31300c20d02656c175092e113a655cc2b0af532a60ed849700ce069a2d7c07b0b5e329e337857c8ba719842e94ca589460654651cc2b0c85328633685ce8cff0c4c19f807b0bfa19b42bd46198cfe1a0430c4c9f8a3e26ba64ec1f70471326e16a894a8c3b19a430e4673863200f419a44f5889e14f427a840e85f30b7417c45718ce615c4319842e8ccf19dc29a85738ae6199a193c311064d326633685fc992f325c64c8b3703562c9a64cc1c3036e2c7264bcb1f168606c45974c9582d605fa649c1f705a5324606b80f2985f0bc4617450585c602dc0af45038a0a140c2274c8f8a321552646c4bd0a8d059e21882fd01f718dc31c85ee81eb052c0b3400b81ea002c07d430d82e600ec23881e103150c2e18682b50615159e02383308acb001c2b38564869701c41a54c8b886232262ac8591983618c21e3c6690b210d2e18d83c709320d2a643c467065d321622c817e98f30c6c63c4c8387820d22640c25905a50d1618d834498ff0c640b980490041252e0fb82168cab19b432a4949929625242074c7d88e6012419945fb8c5e17ea63dc66f0b5d0d161e1834498f30f0c1a44c7781b20b4a63ac0d7008a03da04cc14f013131ce18d834498e30c6c1a34c6f892a31b624e823a8b570c6c63745798b5610c42bc863a8b4331b42d04687899208fa2d3c5750b4d183e343860e98df12741a34c6d8d0218c2077c0ed01de0082635c1f7047d31a618d834a98cf0c6c24e834a8bf30e041d845858bf219842c24c6585ae0c22306c6810c19193e330864e98c713cc28345e18af217822a8c53b0aa1318633785f698bf165c31945758aea183a2e2c6750b89317661386328c4718e43114c5b8bee19bc3224c5985c20b944284c578bba19a433b4c5583ee08ea629c5770cf531460aa8547013612cc6214c4f983619c2626c6831897309c61d4c4985aa0c0a623c2ab0605090e14682c7048531160bb817905a530fe61f82fa988707dc10e4c418226051261fcc170ab130f615c823a987713f42a24c3998660bea61bc5eb0b2f19d42cb45db8cea176a61ac3d506f20e621d6c1530a8a037427c83ac9867309c2f54c3185520522617c14b021a059a616c5ad185719b42da463d8d160be42f8c5790be1158e2b1863d08691a1e32f86868b9b08c4343865f0b9930a621385588b931a042e44169829605a2613c6750ce530960af8c238bd2308634085a0983f057c60ec6890b5318e42d44c1b8d0219fa60cc2fd182f19fc34085e88b3b17bc0aa85778aee167260ac4170861304e20d82df02b912c625882cd081d) (ReplayFast.packedGroup 6 0x7644738a6306ba015423e8ded88ae34ba6f5c2051a1e377e26e8a629a9b0c645178461040a00c418d8a470d9e077c47383511a99343e18d8a470632377c5174a3b86320c6c079820708ba1be451d8911122600d426e891908fa0d3c0e18d0f0c5528ee1b28a3a9a9b01546a64a3b8632137c51d40f3887a0c6c18c80f304121be41b289bd144606240eb81d911b228ac1ab86f281e7053448889131206116c0c481a903aa075c0ec890d11722464015835d00aa11f425186450c8e31841a4832900fa0e24090812b01e623da6f0c2bb059a087448e890b124237846f4c921123a114c15d82cd043a242c0a682c3029e241c11d82290dd2081c481817318fe0084488831b122601841a7863e8dd305340a786e90dce00826f0c453029a053c0ba8021063224446f28de11bcf081c4814de582ea05340a78de50352073c45c803b004210f40c44de5829e053463f891108f205d46f18021063610f44898189069e075c25188b90c8e00ac02a834900f5378e0a7814d18fe244401d8045117223dc1ae868109460e5c3238925069211c403f812b121a07540c34de18636244c6efc34f0de5377605181549bb7066c6ecc2a903dd30e661c85469baf05dc0ba82389bab10643094dd3834207b26e8c1fb047d046e2c8842e81eb0bc4214811b01e9373e22084370a193736178810d02c50596214810f02c9372e214810f01e90466178811902c5372662f84309b8f057c6e2c5a1085d370e0cd823c9b67066c15646798cf2369a120c2e71b6508f612082c1047937062b88c8c9b3b10846ce4dbf8a260a12680c19b1a0208ea6c2c5571ae60a546c24231816e132c1184dbd89fa13fc44e45cd899617342ad4387870e036a623c2eb188d36ee16b855098530b9c6144db982fa0a641384db789fa36d628c86678cce15126d9cc1d02c11a1e05686869b6311b40c34c5798ae09b26d7cda718a6055a6d6c2b104d936ae0cd823a9b5315741854da7897a1522137c2af04dd36961b083688cd717843354c0f8a16303a260c4c30982113a6c7c41f1b1d368e17085568c030ba43004da1854a0c0a30cc37907aa14641cc86190aad367e2108c1b1b3b0b9c6c74d9b8152029c0104d999866151a1b3c5e706cd0e161c280da9b2f06bc5d34d958346030411c4d93819a08726c8c59f0c41363e28c85569b1b19c461d4d8b88da062a6c4c2d51add361e1c083c89b0b13fc29a437586c20dd26c1c4c50aa1169e2d383749b030b5c6b74d7f87ae10ca6bec42306c235da6bdc4cb0ab135e607181529aef1564307c60f06e935d629a8d738ae61a126b8c3790ab618543444d6f85d60c22207c2eb047d0e761ce840e84c309841074d6d814635ae07581569ad30aac1854d67818608fa311c6230d11179e2f3867a9acb11c40c34d638cee15cc29c4d619876357e071867b0aee054a33cc6790c120da26aec0450309356e07e8d598a260a1a6abc19b047135562348186860f0ba415383069aa711a401d81889aa3013c03c4d4f891206526a6c5af005d352e22c84a28c4b01bc67e445f872e117a2bac3750aea18926a4c47319cd351e2bd8c2b032d3516013835b1a190cd623983349a8710a40b44d4188e601240c54d3f808a345a69ec043066134ee22c802e9a7311f41ab8029095f116469741ff895e07fa69bc02b00f934d622c84791a1e00ba699c025009e01ea698c3c318cd0cd602483349a5f192403d4d2d88ce339a695c329064e0de41b486090c49333e2428cce9a5311841934d27891e3322692c07b1a4732ac0ca4d2188d212a268fc48f0951347624884a89a3712740d34d1980ce023a62dcc5b094500be01782051929320e1e18c829a2f11c40c543cb87ee0f2a68ac43718e1344e0db8227102934460f2803b1a15343e63d8645094534361c983289a1711a40c54d0985820872683c473031133e601d818499b711fc0de8194876f017c1db4601854e0c0a1d9c05b076608ac3004cd78936069a1c1c259070533560fe844e999b036c0104cb78a321eba652c2ed0611161622d8091006208240528585064d2e6e175830688bf117c1944569844e065205cc56901712e0e01e8467066516261768162837706ec5cd8b83036e2e322b4c5890ad1323e66a8340990b02442b24c8380d231ca4e0c9bf1382103a121c2ef04852e16163828c8d0319b422b80330c8a3184194467580b2089c23f81948cdb115c25146038c063372334c46b0665197e1778284837706ec5c881b3170906ee0dd81cd1701196e24b81a68c83126c65b463f88fe329231cc45319f118de2418cd6896314fc258462f80a6336a316c0611905121e189848681b30364078462b82d63212314c41f191d0cae188832a833305b40cc419182da06421a0c313068106560b68194832705b40c945f386b233322cfc5f30b3d164e2f985928c2b18e430a461f8c7218da305c6390c3d179e31c860a8adf179c2b745d78bce175a2c1c5e70b05179631785e48adb18bc2b645878c5e161a304c65f0c11170632f85c08bbb19a42ee46138cea184a159c6750565185e34086168ad7196c2b546118cda18422b0c66d0ac110d632084348c4f18fc21a43f58c5a0fd2312c62907e9185e31283f48c2b18ac1fa46138c4e0fd21bfc61706fd1846308837e8bcb18541bf456b8c260dfa159c5e50565001e2b580068ad3)) (q (ReplayFast.packedGroup 6 0x87422e8023091a193c45c803d007624446f3890308b61752327c209049e17443268c7b19de05fc2bfc57f009200f4464457f91b200ec4de448d924223ac104803d0e2228ca22ec2cd0586120411d823f044203cc011857f1bce123422e85d5992a16e62d885d3049d15fe16682c3090208ec11f80f305760874022814f029a31fc11080230b72193c2bf880b0412093c2e885d50c9a0d24677807912be048c095880d92fa09ec507480b92220d44405457f829e053463f807b0afa15fc63085d3049e082448888f708b6117c4928de5123207642488cca8c9f2484519820906ca066c40645b9829e053463f80551016193c2dc8a4a901716e4489464f8412093c2e8864d19de288c2dcc49d19911236011840d080a0ff42048de712062724246824f0ba21754326834919de26f402389530b7201e402a864e8b7304ac09189bb04f625e2240c5b90902262a37bc41b1b8d193e66489c0891b11dc24e8491137e270c02a845306ae34ba240c64f0b7212040d488cd0382070c0d3849111c5120624085b91356379c0bf85b10ba6202c0a7814b018a24c2240c64f01e616e44d58de707fa101420684090962008c48188b908ba070464a85ad18561bdc240890700a6333a240c4ab1206117401181c1192a31ec32285b3069216b42c5816b001a003c41489190922077448688bf12220c44240856309d6129c22744818902120c4948913091a349c48a88f5025e354245fc90d1206011c13288f6905311e4251835d06ae0d7c4888913122a011c6988c6711ee23ec1da80510e3f048c67246f785760b3410e814f029637ac404464f91fe03cc01e82bb059a08742dc89ab1bce1bdc38f817f0b62193c2e98cef1016032c49d480b8456093a38fc03d137a1c461b2808910191bde01e86f70e3e26f237bc1a9007a070c0d5871106ca28ac32c89d28b7316e44d546598922069a2dcc14f029a31fc07980450076008c15d82cd043a12ac32c86f7122222e447b845b0b72241c0d38477092224640e78de28b7306d42dc46f784121bdc38fc3650e2320a4265883a8def082446c86f713a6069c24e8491144628ac1ab81cf10151bde11481b510111966022803b029e053463f80230352196410486f711b2257c38889d3090b08a42428053049e16d40ca47118352053c0a68c7f03aa07645078a2b025611e4388863919e201fa388c2c305920d5c1af8a23144e319c24e8c790dfb0f0414346f784120d9422d8cef1052194411485fb064e0cac0758955117e07641ae89688cb306a425580450076053c0a68c7f0046244445c88f708b616e448381d9123211e46f145b9829e052c114848500a606542db85b90b76318432c83491a8a133448a80c511ea0dbc6a8891302460d1447d40f385760b3410e814d0586053c38f86f702e605ec63f8947129e008418d86fd0e22082407989211222244c4838de9047608a448c81e511720d44387471186360b34161891d14e228bc52388e70476278411480a30e21239e24180310352075c0ec88e714c60d4402a8dec8dfb269c15d82cd043a053c0a686f702e600844a7817b0e3e0b0c079823b0df91bde38f82bb059a08740a682c3029e28046f386f71bde08fc11d8175004227146878de11232139c4964d0f86320d944cc49c59bce24744e28d0f14c6032c6a681c111cd37be6f3814d029e1ba46f786fd14e2271411489e102ea00842218d0f034e298c0d48d4c8dfb1ba40a7814b018a05340a78ddf02ea008418c86fc9bdf1ba40a7814b124237ae11580c511e9379e6f58de7123937ae10282091389377e6ef822b044e27926efc40d080a0ff420489351a4b08a44a44a3b829e052c0624a0185760b3410e8a011476242a38fc2bb059a087438f8a011216253c51dc9b9041605340a786f706ca27cc18c8021087e0cca4a7c90b14020aec166821d029a053c0b98c7f128e00844f9831b06ca27dc39b834f06a227f40f288d0928f05340a78dea8e3f251c15d82cd043a28ec0a6814f129e081c104890302e6008421e81890352082418d8913029e0534103890318fe244448382cd0586349411c88f50e3e089c25e87109a4b018424480cb117200ac1a88cd88e3f241c16682bb05860ff411c88f5044e137c2a8871e99b3053c0a580c5044234924a7c94705760b3410e8a3b029a053c4a78cd91bbe032c0d488cd1bd706240b9843d0041377e15d82cd043a28ec4a3894f19b205340a780cb1bbe05cc6f580209bbf05340a78ddf0042375c3674ddf8d9a375e26e81ec8df30b7c17d46f7829a053c37b86f900413366166814d0586053c0a582390dd21bf401086fb0d66336437b46fd82961bf437c86b519b302dc49d836511e9233666c81ab0382233266cc9b7036a23224a7c2bb059a087451d8cd9129e070c0d584dd13b933660a7814d18fe262a4a7c14f029a0c6401086cd02961acc37d8c7f058613740f680cb1bae1ba426f80b7129d251e15d82cd043a28ec0a6814f123a278466c802102e611144e281ab18e2291c4a385b718f634ec6ef4947829e052c2448061128d336615d82cd043a28ec4f0891d029e052c18c831b145e291c018848900c237ac4e2820508c206ac64a8cd90b5937ae21e818c99b330ac4a3c569032a33644a34a3b829a053c0ba802106320c6c21e8a3b123a28bc52380311bd627140c481a903ae) (ReplayFast.packedGroup 6 0x4b618d8829007e115c073849d00e601ec03f804f025a158c19583b389e605fe206840507fa1024064894881cf0024322864718c20d24194807b00fe014409080e712a209ec0bf85d4812726f44af8459146611e4251864706920994049880c8103115c23f84a2808f26f423682150319000e328802701e6011c0ba808100060ecc5258479095a13cc22b86450c8e31841a4832900f601fc1c480510242260413d8a13025632444b144ad81e6269c0a6814f14460c6402180210c6e013425743b381e6269c0a7805508fa19fc03d857d0af60d246308c7b1932191c1a083b3095a18b43158201015512b620e809b0086010451989c908ae34a41b08d2a876703cc4d3836f09e612b41d98043008212c21d9c0c90ba5000e0ba80f3134e05340a78023000600ac014862d0c6e0ecc2e9806d00420c642d884b08c6f103420283fd0812053c2d889c08c5b053c2d889c88ba7053c2d889328103009c07989a7029e032446c80230ba5011e01380f3008e014c04089f7140a18dc06489388ba700a44dc85b1842a02aa040c047004e26ac02980f3029e333c32785bb04020d2403d80230155011e01380f3134e053c4eb84ad136e085402080aa804f03cc4d3803900120134464883b00da19440238027120e009403d83490c8e19a4466402781e600e441d806d0ca2269c46480470ba601ac46e85b1004a009c48589130c5a248447b848d08aa020449248dd80720134079847f1a8e01ea2e9c039009a27f448c89dd14ce00942e940478072002402388e311ba290a471c35711c518b648c88fb120e24a41ab862c91c70d7463e8a228e23115c19340478072002438888dd1486244c1ae835f09b2011a46ec35706a219a451548d98e2227dc49c89fd140a11e41b7867e91ab27f41ae89f291a308bc49c48cd93ba279427989d2919300e4037883b80ea033a328c651134d03ce4d380f310762312079c4e3035203cc0e781c1138611b441f80390012062a079c4e3035227f40e489b908da20fc01c800901e520fe020883e917f23344e689b9035e234245cc113028d20fe2368215031120f60048037007120ee066803900ce138c3294835815a033a414c14d029e05d403980208b5f118401a85af192902960528c709017109c0af47c788a606f4251478380da031238fcc2305f51c464fe835713ed1bd61ae835f144d19be0398d1a8ca7264c4d181b7131d194626b89b28b7316e4245464f845233b466740398072192e27289b28c9311ac01e833285930b244cc45fb88fa19b22ebc9b7044e24ca2eac965025e256a2e9c07b1956333a2e8c0530cde333a2d8c025005624422b0cc2d199d093e67e824f06ba0d5c2b0424f91ba0d3c46c4047804a073c206840507fa10244e08a23149628fc1028d3b08d619a4023832f0b6216cc4b183a10ba60d24527824f0126147c114898114a60a044eb4587859a0b0c0a7814b018a31b46644585818a033a2bfc96f0e3e26122b1c04f00a224fc63c892e8ac333f451144f787d231a2275c17f12f912c651189bd095b015469c448d80c218fa1d9c36f0765122e0e18d3a890301541a0445d895a32b20bfc14d02960f0c08f40f3835207240c589b881bf06e4097807c814b05340a78cd28073264c01c89a681270144091807880730aec166821d01e6024c05288c501be00f44cc803904120d940bf836519fa20d44b1834f09ba25a20bfccfd106a05fc164c99d069e268a0bfc03d00720b24245817f19950b261fe8409076203ac41e417f8116038c3c140df804622e401e803b1222379c48180df09ba246206fc45b038618ac63d864519fa244c1a7847d0945029647f809301e6008c15d82cd043a0b2422e8055014a037c4a18a3b044208dc4ee81b50912065466c85b706a231ec515817f0092270a06fc05508a6073c1ab847d1a5d029602a83130046024424080a51456012402389c312d205ac0e0817f0b5a16cc2b0834901be01e2052c3510149120622981cf06ae11f43248d3288bb008c67e82091486073c22e857d0b6e174412782210902011c4b18a3b127a19d46a889d7024604ac4c0827b14251206511836506ba20d222ec453081a053420283fd0812053c6308c7b02fe270463f8a2306ca0d74193432b829e052c11b80c48593137404940a586ca1612049c2bb059a087422e81a9014a07040e782c9012627246aa8a668593240c6aa891881270ff420680f3080a102425882cd0586120411d845d035202940e081cf03960b2411f8023001a003c15d821d0656268c04983651a4e288a049c093137a288c233c4691a3d024e104814b0f8e116c67786510126194a195c32b1456116c677836506a20e3632885fb064d0cae2418313041212ac248832b1376283c234845b19de0d94227864b0dea13ac2b1432b84f609f46aa8405066e10241e889bd12f2272c1b283bb107d0b26006800f0592102402489c3065626ea052c45d03520b34161848104760ff4202840d081212c4079800d001e0b2424680a5064215fc0e181bf11c62354195c49108ce09f42278ccb09ed029624688b904120aec166821d01e60b0c240823f1356008c0a588d908b633bc1b286510ca61f1c049c5870bf6175c19580ad04420294128883b01260b7c212815f0b46165c309838d02a5123616682c30902032c11f445d859a120411080f30576))) (q (q (ReplayFast.packedGroup 6 0x16840af49cd8e3e057a439c3e307ba21ca4e5c41b05be371a33cc4bd0cf1184660d8c2103ee0bbc30849c98ba2377231ec2e10c7a363a4c0c44b087a14322a7c4110a06153a0cac597184e05542a3809b130103fe1ed80ff0b4a06524e2c50b130a2f4a4e1c4710a11261627e8984938310442a849bf983618a211ac109046926f66b9853693770a9c185490d85aa0bac48649b9837a2eaa4dbc2ef0c5526ce0be8b2c93572cb407bcd651b621532009c01301ed269e1178baa89eb126427a49a383ea0aca223c441088d267616c82d2818b066c15480c49333060c10d498f81d62c0a4c2c4ff11692606259821a92fb30dc4a9497985de19fa4b7c4d9043525a60cd82ef18a925961708c3e84b714f412d82d292c7308460d8610820b107c21188ac82030ba46d04005820a0014080495f81ea2232464c67d11fd1a2e14988c91af11646341868b120616424adc17302ea07aa4aac2d50611254e170892e92a317a44a7cc1b1b1d252614a829b0f39251e27c8270860b0ba415283049287123c227493f856e0a1a49ec2f11a8524ee176817e9273097c106493584760aa416382c292670b84498cc4b0bd624be14a82fa846b095c1614097846a025a496c2a5061524a615c8302924b0434674456f81c203a42b741c59b9a04340e280c49243085c2368910923b095c169491983ee310c48ac2190082342a489c1090709244601d818a8c57308460d862b058e1842486c1f711f61a0c2d18610921730ec6278d8e920f11a410d467d8b3e19f461d49038b2e309c0a982690a8923fe075815291f7165c6138c508c230b9c30848f7886e142247ac59702a5119623285088a9315240aa48eb843a0864473c0411a2d237646e85e891630bac0bf489b884e0b9c0ae480b85ce202a1f0c8b107ce0f8444d48b18f6e0f7c3d14747899202b411e420f98520b9c2138c1e83ff3314107419d833a08f204bc09703fd188e1f088b0877b188c1de45a58b4a0f1c09847458e8a1d1c010462b884e0b9c6108c1b0c55173621185cc91c71a242ad48dd98360caa46cc2fd11ab30cc2a248d18aee1a222eac5d50419071e0e38ba68a93167c2a441c5838a0a1a466c40707f60eaa2cec59d05f5232661b82fa918b014c0cb486190c22e446cb8aa290c321840de81c9170116c62118d76854716c440c82a30f3922665538bab035e2e62430ca9303622a6241ec55d098a13a241dcac303862a5a33fc2e70cfd20a654e8aa7036e2b0a2a4c67d0a9120365978ae5045e2d1a3e3c6f511ae073447246f591a627c40e889fe838b126c03681a683731bd40e281b916391bd654281ad15051a1e1728d8e8cff07dc11c8c55015a13244058c1d185119d607a87b88cc3157c5aa46518a260caa324c59702a918de28984c90ab518be2118d7a8c5b010c1d5406380c601ac0a2462b8656356c0ae461198521a1c40545e58a8e087e62981548217042c10f4107820e0e122ebc15318a615122eac5c70b35174e163823a8ba330dc17e45b1853e0a843be45af988a335416945918be20bea2c5c1f70431161e26784d1089d024e1a780928aff11fc3e340df80a6037a2bec1c31a6915ee0198d0c8ad301642b4456b862e17922b1c3170c2113ae18b856a86ff0c5c1bf432b884e0caa258c0611a9d12be1ad8ce288bf00cc22f44ad836e19d2243c05f090d11861b784830456198222cc0491a0d10860f28d52881b0124661440985da372a202cdad04190ff617d8c371bb90fd61f283b3885e317c6bc432b85ce155a161c19b197d093e20c842e842b10542174195884203fc0ae417f8aba31920a7c42f025b16442ab40f385de355a073c36107e9031608682f10505029643084cb1131024e015845708fa024c03e857d0af6318464c832907aa1202049c47d0056115c1f083db191e0ca2042c05319b501e601e808e808f05340a78046807f328c0ca402980d60312011c2ab03d1000e014800300d220f405240038006231401f8023134e0b341618649019a00e403380630472021403c8992810b018c498407980ce0b244c780851a2500fe01189a28053000c4624027806a118464a40038006008e4d384e11365000e03a80f3134e009c0018cfb11aa268c1ab835d0dea288c0148009004600fc127895f1466161c49d804f012601e42e8857b13a6162c24e8c6718f20ed4070810312f9024e090812309d500a618d80f3134e053c41480ab13a60324100821508fe24ec4de862f005230b4315404782e6010401040039346009c4d38003004600ac0148cfb008d000e4d384d9004e000c073831b01e604b44148043007e0104049412d804e039c07989a719f6274c064805300f627cc6ef817e81cf000c01380f3134e053c19080e7025a0024026806f09b202ac100821500f616bc4dc85d702fd04b64d384d901ce115c19080030636009c03a80f3059a0b0c11d812d139a2814029832b008207b42c388d110290cae079814d029e00840558173040216bc4dc412d8192377c096804f00f605fe2bd83491856191c66d88cc825b24d40bf80530c7d039e0138003063620a401f845701e6269c073812d09e613644b7412d81e6000c18d8829004e00fc22b80e7025a15f42bd8c610b1617cc328831b1052010401f8075059a0b0c195823f0cde07c413d849d0ac601cc279857f076a319a195c0ad0765) (ReplayFast.packedGroup 6 0xcfe302858300fd04c60c88357026225fc1408b3082630ed429e848719e628e2073c19103aa039c2968a1081cf06a40c881d5142a0d5c02a802b012627e4388845f071617ec321864706920d2c1ab847d00aa326419f8481083a0ed4512852d143e039c24385930261289629e8cf2942b0d5c23e853d0bea3264240851f0a5a0ed46798a1e8cdb19b44ed88c513d6230c28f89ec918714f41e0466d863614fc20582d108060fec0b9852513da13d4238866c8e1f147c4f5466d8a5627aa0c8c191132119a61a7845e832319b43218c2b01020644387866903522314477851f11e209fc02e88c28cdb0204387866d128b012446d466d81021c3c334847f118a23bc29588e10a7a147c478866d069e237c1e0c49907821472336c1a90cd91c3e3878c2b0c8619a40d4894518fa231423f8a0b06ba19b2505ca370a5628a24fcc45706ba337a4a2c0490322231438785bb069216dc63080530cd211540d4894506ba337c1a5838902420fca4a2c53b147a0a942af46038a3e29ea024c40d00920b3c15e8602918b14f429d89c28e1f06a4334847f1189189629f82cf058a1254312823909a519a60c881e31349180e6a4866904391296228849514d20804029864f13fd0a1629e851d076a180a0c8c191010207ba0c8c4a502e611a44a189450e1e064429f853d08a2113c14289f189ce295a120c32b084e0902142c2c505960a144f88351035214f428e83b5078a044c30189db025e1a8a301c603155927c62738a3c928b251404088e513b3139c47949438a7e14f418d8942939f14fc20582d108060fec51c8a25063613d24cdc4730a7a14ec33946398a76147c31c8a1d0742275a387c70f142211444a284a514311c3e04081ef0102235c4cd8a1506a205cc23484a513e2274429f82cf0a7a0b1422789cf0476286c114870e939f136c510499b8a7e14f40b9831b128a28642348942928b020424f81ee864f0d9419345298a4614a45358a590ce70e84283434b86ba34da145c35706ba28920cbca3d06a223ca040c1d703c202040c8c2cb058a0a0a040c28b010206440cb899b069e267a0cbc03b08e60cca0c9c193069e0d4c514419394820d64512419183ca2692040c19303ca06a40408c2b03ae277c4ff80cb128a089c02c8190832707840eb82c505960a0c0eb8193051627620c9c1a9010230ac0c9819703ae2642145c2cb058a075c0f0834b0509064e0c9834b03ae19ca0c9c1d703c2064c1458acb00c2149c52a4673933e01844c8428b942a01844e8419383ae06a40408c2b0516064c4c8428b8352075c0f08081051614fc110867313da08a453d849509a519ce0f08c830c73149c2928a16851730ac4e789f10a4e282c29889fb051633744fc408183c2079429d85f5010227fc4f8852d141211c42938a0b0a6227ec33989f518c6115c1c48329074a00cc4ac408183ca075c0d481e10c8602044d244518a7e14f40b9831908e6113a040c53f08160b4420183fb02e6114418d808108e613d453e40818c7227440408a108c730c6c29f840b0a7a0b4420183fb02e618e427a844f092a2cbc598c52714712cbe2798b1d8a4e29ea53aca7309e628c231cc46d08e218e423f852d13d518e631c852d14e9114601d8451163a2764597866d1421276623e847f13b12cbe31c866d1462135c51e4b1d8a7e14f40b9831908e6113c2498a7c9597149c4f64a7d94fa14c42928a1e94fb29f450b8a1f0ce6147c50e4a7d8a5a29f42938a5e94fb19cc2938a7e88a3114450a8a4d09e614b42988a2514a219cc520445188fa114450d863914e6139453e445188fa13cc251845108a60ccc55eca3109ca28f22b4ca45145a0d44472445588ae115451b4489891206ac2b48c2d004d00fe23f803e91c716a44714ab387ba093a47dc2d511f51606015845b0651074601581d108fa160433645b58b6a2ae45f3835b17f116d62da8abd06a22faa2dac34d06aa2ac2126c0610452333c2da824c804b00945594abb80a62ace0da807a955b1224657438d86ca00c41c68cee95472c8459881af151117462e88152825b10640964aa180ce069a54fc3e5086527f64fe842a95330b543004a93886629c607d895294cf0a5431e406d80da19620b0c2e702c128fe51f835d06ae2f02492c2a71249024e02a8092846b0aa411a410588320412083c0ed020d18be172862e85770b3400184b30576087230cc41f0c31298e1708d8484b7053412d481385c20b944094a53883232242174a4f85b60b4a525c2b5050d004600880090155291e170859c9487314c646414f88360b9c0a7449d893a113a51dc6330861072e0e581cf03a20d745dd41cb9476072c51fcbc306a22f1a51dcbd506a22f62507caad141e2aea519caa3153e0d3c550412d825a10c2517cacb168a0d9459f416788320b840b34a1382e6284a515c2490c79289e0de89ce8f8f0b8464546f58f8e1bd2511ca87168606f459747c78f8e072c0e78a18940b28145f4835117ed284e0bb8218941f0d3c5594a0586ae0d745f04a0188da131a4fecc5d0a8927de20c814e90eb05cc4fb4579883615e40ad439f87c621d21cec39f073927de0ba81e888d7165c6ee432f88d60cba3dac3e50f6927ce20d8dc502b91ed61eb83dd0f6927961eb83dd1111278611582271671277630f843093af110421b850693a7106c16f85a18862)) (q (ReplayFast.packedGroup 6 0xfec0b9805d14ea13cc23684f514f62314038405d80ba280c2728a0c80bb190c615864518c2012402a8173012629cc41f846d1246020401889e700ba261c1a28a5b0be60f3c19f40938c8630ac2d582cf057a0b1411d809309ca08744f180cd0452021447440938092015418840658a7e14ec500405f89ae26d202cc4fb103900ce01883268027004c1e9805900be004c1e98a0b00260f4c20383fb0752017c019804900aa024c40d83910726019447740738a5601ca019c1d50066004c1e9804907f614ec2038059075236f453540338066004c1e983370a7a100c203852b0a4a01644778a7f037a19044f5403380260f4c02c81d5134a004c024847d08aa00cc51b8199076e26241a0827b050a27aa1a0c03300e6004a0ccc0490bfe31842bd806580ca25ca039c5311439019602a834b08da01cc6ae40338a56004e02f803300260194009812a80cb14b4510405f83aa2692019c1d5134a00cc22b8453157900ce03286450c86318420e89af086a012402a817308e2017c0198a39193230ac29f853d0dae113c24d849313aa28d465884cb096100ce02a8d3f08e2012429e853b0a0e0e2419489f9006600c446080cd11f1019620e847d002601240cc84a300bf015469f847108fa004c21a80490a7a14ec1c58a1f14222574019850707120ca42fa8c9900ca0a04512897b076a017c1a0406580aa0b1416589d1037a235c0328282871707344ca41998092287425181cd1411004e21a81d5009223140098a6b14fe11f422a827d13d6066432184a3050b06dc504419984fa27ac030847d0a7a32641a083b50a3a124c53c848d1411004e21a89b100260754024805504fa0e2c4ef819912d60d2c6ae843708da01cc142845111c906660cc8a2c87170e2c13e89908717231422a804900aa0e2c27284df072e0e940db848d050a28d421b8669069625c21d2c04900aa27d433489590696357421b8073074a234a1cbc47d18c2191425181b713290e2e0c788c508aa11f402483fb080e10841d8838b155a0ed42348cdd036e25644fa866918c219141cb814107dd0e2e1c585fe88d316dc1c5cc610715066622f85f51856326423484770936124c4ef8a6900c2066465844698a7a14741da827d155a277a210c1d5009201541a58d5d086e11b413e8073084223944ef828508a306d44ff442191e627bc1d2c1bd05090e5e1d284a2802710d40ea833714b2297c23e80128333132c0cc4013918a29745148a5900920e5c0098967084223821cbc53d0806101c1cb864113b51086024805507f614ec2038d3f07522974210830d903a140440d40139452012402a83fb080e00ec186827d075229744ed839712ce329c09d8012872f0e5c34081b713f510d60ea89a5118a327a210c1cf13f5107652e805988e201621e0c38d1235019601d8064874b23cc0de89ee87172a0451e866912e90d2e022818a80b3015429e853b1a7e016219fca791a7e25c2145ca3916f20d9449541d9947a29846718a8083ab0764145805508d21374024853f059e14f4162817309ce075436b844f141a124411d8311845e27ba0eac4e703aa12444f781b514190a2e26e89ac845f08a440a41d989c627640cbc42100e70b3c15e8d9280b32334283404980b201cc63e81970091075602a8d20809301244f88072832f139c0cb407380e626920c8c28b11be0d3c46d4073809201644cf8357118d01a606680728093012403480598076033402a82cf057a06140c5846d0439012602c8131009228b4098817308e602044ef805508b227fc0da84a4809301641af80490a7a28a40c483c11471062628f88c5146d01c628f8a7880d3251402cc31b0a7e102c1688403058a0fec165817300d2020427a805900e20a3202cc19106ba05cc034808106b2016429f831b08060fec20582d109ea238416282cb068a0a3202cc1730a7a14fc18d844f092a020402a82cf08160b2c203803b0312080402c806519d6036c0108d9b00e7032c04c405994b6032c4a089fb13b606dc02c864e80d306441ac835d009b11c4236843708ae0c446648d15009a01cc03488cf11c223a447788bd08fe189447684ab045e075446188f083ab05b427684350b7a06620e8c055059e0af4066821d030906464d2813182e611a44a1412f8dfa33d2094c4df14ad015602a819103aa07640b9808108e204ba028c05102520d2a097c9a5135e14b44cb405580aa267a040c53f0a7a0c6c24e405580aa02040c881d911ca075446b853d0a7614b44e188ee81cf132c42c4055866e06440ec808101ce0154024856882570af41628303197901f626f8a6e80ab06440ec80e70a7e015423b848314d2066c2694055832207640ea80e7143201540d4807d08e211cc5358a2d0a4614bc0158a6d14b228941da83c5090217f44c1407d832207640ea80e71432015419b81a90a7a100c203812b145a00ac4628a6b0a4629b451283b5090218142c1807d0c820f140948982825706440ec81d5143214f429d8451093614a453640e78322039c228849b025614b4298852714be266c53f412b8322039c228849b03aa18e450f40e783220754073812b118a2872095c0e7032206a40958093118a297409781291312149c53f83c5144904be1ab805503a104ae0738a3702620484097812b025228a44b0897f074a31d2098c35708fa06a419f81310901) (q (ReplayFast.packedGroup 6 0x9e1028548802704f40b4808f002607945cf816d032e01840c4813d02d2004c0cc81a906322fac60580270b5a30ac66784dd1819065e09e808f02d2004c0ef8bb283132f3409ec4e70025009e1038026802706640b681690352023c18c81d5037a2fa457a8c0508b6065c26f8c071796120c255836f045611840c4813d0cae2ec41928c7b03b6075c5ee801317390756065808e827b301425581a9031213345d8865703ae193409e84be8313120c0c441d18e460c8c39441bd82da0d3c18c8b588333138c2728197981205b41a7831917d505b618d8b6282d30c6c5b18443087a12a418c8b6d069e2d6209ecb9d040e3012047c3190636023c09e84e70b6904f6502835506be0d6c5f1408f811e139c0b4831b063204f41a68353155d05ae19c872682d30c6c18c8a0e81cf0ce4073413d95560d6455a408f86360c642da4081805e1d5202dc2f302d100fe28c8b78805f017418d8319006a00bc5ab8b5b06ae0d4c5458b59007e020421986330b2e309c0a9854500b605042968b4c80b700b418c831b16ae0c3c00b800f011e032c59f8ae700b602440cb813d01c215b209ec16d02d604f20cbc5bb0b6612b4245813d9666075c5914081805e0c6418d8b5700ba00d45ad835316b20d5c5458541027a2bfc07180810d5a05045a6413d803e003c09e80f0810310f4225831904d214245af403f805e0c6418d8b5700ba00d45ad835715160334566402f80ba00d40178351069e2a3c066805d005e0d3c01a834d16da0d44547803f16a22dd400f8017001e006c5688081120618cc219874481030d942728b70807f005c0078141011e033406581e103b62d0c5688aeb164e2cdc1028488805f017401a831b002e003c5b2835d08ae0d645468b63007e2d3c0a0808f019a032c0d481e103b62d045678ae9164a2cd42568c2d005d00fe02e831b006a2d941ac8b63133e0c641648541087a0c74225803f0a0e0e742938b69077e020201fc05d063600d401f8b64806b0c6c01a84e716d500d60cb835109ce2a4421e8443169612a427181a903ce07940ef84dd16f62d545968b3d16fa116c01a80610ac2004a0cbc31909ce2d820c4c06104521974667413194863772097c16f02e20aca094cc1b0c5d0396317875080fb01f421840df89f627f2042c0dd02a50206221844b0a3901ee17082fa80e70f5c3ab405d8e82020403d805d0c6601cc218408187a601ee03d874100ff10bc03ecc4b0c6501ee3a08073882e1ce202ecc270b2e0c642a2815309f203741ca83af0e79016622b835d00ba337a02ac4e30435014613c8cf68067019c653402580a600942fb8032809f28fc519403388b600ca026c2090c9d01265b281c3168100fe2968b6680630f8c6e04013840e06fc64a400180aa35040098049006212cc000803f009e291451688e508b6265406683c10099013e098819711bd00fe0008013007e291400989f0807f0004027813113fe00fc534804900aa0b3c16285ab13be08ec117404f826227fc0da85ab13bd00fe000813100f90006000803f146a137c51e403f800200fc03f804d11da137c479404d99fe26b201fc001007e004c0948a4c807f000401884530092015402688c5007e29e429d804f13ce06f42bf864518c201642c0404f84fa180a01fc53f092a134c11085ab007e073c513403f809219b4029803e809b00040268071058a0b2c50d804f18f204bc141404f89322c72026c31b000214fc29e8173009a11dc227847100e6285c296841c809b127c03a86f50062114c0248c5b093e01d437a831b0062114c024853f0a7a05cc25186470692013452d8495089e11c426f81d8809b012401584af0be6013406f804f135d00060008994809f01540b984711a7e0392026c0551422285c50e85f31a7e2572000c0310966000401d81d0800301fc23c803108a6012400088db039e128c3218c2b009a16ac4ea404d84520212000c07f0062114c0248055071a013c02888bb11ce23bc0008c610c8a13cc032851f04fa23c2000c04900aa117c460834b009a0f3c28f800111e218fc13e88ce80a30124229838d096601540e784f30c8a31842c0838900a2239c4d7804900aa14ec18640518092015416782bd043a3594493845f1aba23e2027c0310092114c1c6807f093e015437a84f30c8a190c3238c6118560d2402788bb121e00ac028871111fa01ec11082290cde242203dc031096605cc042890901020a041a284710516245c2908926809f012424f86f509e6190c32a807f08f200c42558055059e0b14027818900f613320c4c221045219bc467404f80aa0124279802b099201fc3238349009d0396040895680f7132426585ab04762052027c2cf058a032455d807b047e013c337893680ff004c4cf4031802600c403f8a488127147c528407f89ca295a02ec5f7157500c602480550a7e14f40b9831b026201745168a65107e11b448d8081089e27fc01889df08ee1254534822900fe2444472407f836a014c6918aba80bb0c6c29f853d02e6017424a844f08da137c53b40718b56189202ec05d0b562654032c1b713210176038805d00fe0194539407f809213cc322864718c20d24032807f005600c447480cd123d01fe0328457009201541948185009200ec02288e912da039403f4071802605cc518846d0312273a02ec31b009214fc20582d10806) (ReplayFast.packedGroup 6 0x102c20182c5019601a40108087042a19bc65483d1032e0fc40c9421589be08fa108c00f03b600cc0338175059e102c1658407007a09ec0348ccc83cb14f429d846f0ce507664c8822f1359065e0cb89ad134a15f448041d18816100c1fd8407044e34920dbc0011196081c4744169800206dc0b489c6836f081c102891e832f00044c64169841224120a3c4e7136901ae0fb80f305de0b4c161800300d612cc00f82188247028c6d74085838608142dc405d82fa0842023cb171512048c57e403185360a543bc402f801e11b422e401f801e011c01c401b90fe0b4445340139446004c54781b5166d004e0e781b71509003e00f801b001e0c6c1a0802f00ba0f4c00986bd07ba065c39e8595010a00c2047c62f183a141202ec00f1526007a017c01b001e00bc16886c2805f003c00f801b068200bc6d186890c3e017410a83d7003d017600f800f05c21cfc1f189f6805f146400f800f0e7e0f8c170801b068210bc4e589f30c6202b407e8c1b02d20bbc017401b803e003c54983d30026006c007805d03b203740f2401b811e03d4086801f001e006c12786330b2e023c0c58153051e03741f5814682d71464531400f803e003c3908013011e110c18d844b03a20fa4395851d0a3205ac60184e717f60d34250808d0da90746007872100260fac1e9831b063203d435d82e70dee294c39381d106de2d5a183c0c31b9900be31d85f10c66165c0178c6b0886112c28e800f071a08fc1638287051e01ea0efc0c305e631aa0cbcc211836304c0cb8da283970b942658a52838f0bcc6b341bb8be20bbc37c828f0c55023e007801f011e1c8435181ad87ca0a840c5c24f0c7617c403d408f803e023c219863b0be2062c007807b03721a820c5c29b001e0a543504081815a020209bcaf1134e2f42039c2eb18a9003e0398a99001d02064f0880c80e7003c16a82e90606255400f80730832020421886310c66306c2cb862f072e13940c54073801e15741a4400f803e10640078137085a18cc2cb807307661a5209bc01f0832003c1e98013068901ce6ee815301c61a9a01fc1bb007e06fc0e181ab175900fe1ce81ad038d00c621e844b0632077a00dc3dd00e5005e61d83d70ae1003e00b8d6909ce005c155808d087a003c0c681f0802f007c20c8017081226ec2ae8431006218c460d82e90c020a9c08982b71ab20caa00bc4430896147400b8279007e004c09b81410751005e00b800f0036072c16b855d116232940558584839710f422184a9003e106401f801307a60d94221844b0a3a10f418d831909420c1c153850903962afc2918aa8807f112421e84c70886112c28e83a5007e1cfa1d4c2e9127e18021d2c7370de612f43a1435b859e0d6a1cecba503622ef21ccc2a10b3900be017801e831710f400781f704320a940c54395818624f20e8c1d10e4100be264839509be137464582db083210c43188c1b005e15521cbcd790d3500be5ba817f12aa1494017439589920e5420c8c8b08620b9c31886bb183618a407a872a872b13243e3439388320fd21c8cb99174206dc5c541b9837235e21c5cab107162ae2107c0ad041d016e061805a871b1bbc6ee872287170d3c561434b869610aa1b2c6cf0db63704372405d80ba1d0a1adc00104310d666e48ddc86a7000416782bd043105ae395816b0e410d3618d831917ca2adc1ae8bfa81f703ec17d434b88d618ca1a4c2d9033213144e08980868b0fd4351403186821af435f86b500621b2a1a0c41708361b0219fcba317a606ac5dc432989fe30d2193c2d91b050c7e0a98597062317ac03d406182fa092c5c6401f803e1ccc03081e592fa054a09fc8ff1b220e62072c2991641007e072801f001e0794078813f00261d020f2c31f01ca0c440308443087a005c00782a50dc2062c0d381e5064e2c3c58581ab16110c9e21e844b0a121434192c4110aba13146dd431f81ca0c44152832483cb0c6418f84f909fa13fc3b181e50eb10c9621e800f031a1c1c38d8061003e1b840be8245160e0a9c07840e581ca36a43b140e586221c6c61d867118360392188c31100c210f400f800f08960c943b1850909fa30ec58a867701e217746c487071b7235a437043258622360218ec4c50b150c4621e800f0622062c37080610aba1d8c27e8c3b0cee19ec2ee85771b72055c383809b19350c46175843d001e0a940cd83031a060ae40c6823b09b607aa187cc330df10b4617082d080c3018407186ac860f110c21e831b063212842548ac117da0d445fd41e588220ec2030c0610e6607943a0830f06360c6414a8306861f110c21e808d0e821b8425484a1053e2d420f2c1e50282110c21e831b06321d0415486e1095212845ad8b65061b0d44547430795122d341a88b4e85a325444a9406184f20182164c519051731341954285972a2e240da8a9484f30b5c2ae830683cb037421e844b063203ac3ac81df875e14240ecc319063e06f620883aa805f00bc3a581bd0e15075625e8bf0837b37740dccc5f0865066616c84c50a99056e056815a832f03f428983cc831330840ad416d83722a8a0b4cd8f0ab21c54265874c827b0a7c515408f87c60f9c356403585d63272009c013027a0d4c01a808f0632139c5ad413d863200d418d8b56806b004c1a68359063600d45b2408f80260c6c5b58319069a2d82030c02f0ec5))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc35c803f0e6a05d40b981950d06168c1274015869206cc00a406b85421aba01fc173063900560ba8015061e05dc0bc8173007e14ec16c8a13042e12cc04d8003149e167201fc173035e1b240ca8310802b06bc00a81bf007e0a743464015851e06bc21f8175001a005400e817912b621d401980f100d60d1465f82d901f2330408f83c5043f2e0c1d741bf85421a3a0d9c34902ea05cc0d981af063a0b840df828f06821b8c358831b0b22093a0dfc17305f617ac0ca875f043e1b220d9c173035e00fc18e86c905c2065436286830bd610646d182fb0a260a3c1a2403f82ea05cc107830f056a0a3c0d981bf142600fc2708b8a8693006437683490d9a092437380190dda1b340d786b302ea0a7c187c30f0df1083e0ba8177047608e4264820e86930d2400c86ed02ee0d7c07981af015a1acc37d82df0df21094612435f80321bb41a486e705ba0bec2f48c2118360b4438080f50d660d6e405822b18510d26147829b06821a4a114c081045106c60ba835f06922eac0d88bce869306ac0e18bb4867f0d6c00c4331898a284a18ec2d906390a16175835a84532b8c576822915c9076607581d88303136411e40f9803a003407c8181087e1134287898f052a1d6c1708284863706542d141b785c206da187c5e91842306c12742f3852a0c3c61d42cb98ba35fa142c8d505f5093e40587471851087e20d82fb13ba17ba0d7c17502ee0bcc1b2416d9af21a62013cd790d49006617480188047132409b822b04522bba00cc033001a05dc00a81790032008c16b82d3015600e2011c43f089a009c01181af049e0a14284817302da0cfc10f831a850b008c0d7833f049e009c222843f02ea11340b981410556142414282cb03020ebc1d38c96850b10fc226850902e605b6066816c849f06bc011843f02ea00340bb8015089a05e412782d30072142406382390dd20cc450389e9044e2532127c43f089a0c042848331067e093c36682ab05090cfe006801d027603c2127c17502e60cfa0d7c1af0e120d240ba8173049d0d260ba817702f20c2c26d8705187608ec33884190dce306c1728348835f06bc0b98175007e0d360d48445087e12a210fc173071906be0118027087e11340b9830b035e0d3428482cb1876087c0b6434d889a256c232817502ee136c11d8341001a00740788391069a1aa414d80e316210e460b9838d083205d40bc831b0d321514172867118360d266df8556835f1b8c3af841907ea0234357416d82da082c1048b9482db2b6c1038ae08047009c0b6830b00460d240d7438d81c60e320d7c43f02ea11340b98509035e1b345e9820717450d260ba817306620b2c44c8207152e06d45c54023887e003400e844d02e6008c65a850906920cc45a5820716590d260b98bd317460d2458a438d95f6081c57c4349840e0c620b6c02702ee05e40b682d302da0c0c0b98175117e10fc006801d089a262c4c982070d9a008c65a83310a120a1618c8b0282db0c04142817302ea05b20c0c4fd03010a1618088750dc61b3425e86d8843f026c10f41af850a0d245d481af15490d960618238804f000c0138c4486bf05d40b98390804f009c0b98175192e10fc0bb844d0a12099c27e833102fa2ca458f84d5048a08ec38e426782ea05cc59d8b4903562caa013c43f089a05cc13386e30d9a142427e802684cf0d7c133895a86bf003400e8301196a0d7a013cb49004e2caa1afc43f089a14240b98b04804705d40b9802284cf0c2c270844d02e62d4c594846504ce2dda1adc17702f20b54509864b05a50d3627e875e869307040d58a9a868b05d40bc865e8683023443a433189fa1c2218dc4fd0d5d0c660718692859713f437142c5857a2ca41028b44857b082c1048b1e830313fc3ad408b811606040f440df87ba037a127c1eb007e1b32126c71f02b908be17980c302c5085625e819684230f7c191839a83cb308c28241db848e0be20ecc4ff0c31074617082a1036f363c60b807a832f366417e402f83ee31ac11c8c43005e085a0c9c2e10d1506462d2815c82d3165c61383ac827f03ac09f406f80de31ca007c00f0a9d042e007810a828f003c2d74139801e1302095c00f0b0d03be00780ee8127003c6cd4075801e32b2038c00f0a0500860078020806726d4019812a807b00f4198406999ae0a1a032c1290ce100ce0198147134900ce0a389b500022654019807100ea07b403484df00ca0b3c162823b03b101a61ab835d0126137c272899f059e0b1411d8065118604e403489ec827304e411489ac8273000416782bd043220244c682071351024e1af89a080e3024c4da8147132a00cc0388139059e0b1411d806500020af446781ed11da08a42728219036e202209cc033132a01c406580cd00022644480898d03a20212049c9b5132a00cc0328093133e137c15e84e5197a0bd430082a50272233c47681b7049904e64da84e5019a05a440788110eee036e20b83f481270af4272835a80d327540f2870e806726540a389b50066231c4da89950b56051c019827d012609f406d83b51362267c03483bb12ee04e41f840db932a26d40a3803301b609f4000898d1362267c23d8d4b19a21202049c35f06ae06445208a5503ca024a06dc0010386073c4654069936214944d04033801e0b2c0ed8033080e09ec06d8067019a084413e8175059e) (ReplayFast.packedGroup 6 0xdce20b836106e50f3e17080f887971064165416d88360b7c0b6843087930f8c3f4426b84d624f219ac335043509ae087842904d6331a1e2c0ad10150f060a980eb10f507760ee8b3c861b0f041e2834f06190f165b2835d15190f065ab8b5b06ae2a2a1dfc41b0b410ef608e811700310eee20d87f2876f0fe41e5438b87e62dba0bbc177071505b60b6863a87671314621411f84ae047a1d7c17f098a15740cc82c11ad223aa1d6c07306a5009e0138b8a87531ed431187b884870f7c27f8538828f090c0d28146874f171416e81f51272268a1d2c103073b163c003439985de36aa1afc35f07190e5e2188c5d1919024629e8c8080c7018c048439180c615ba003c063000d0e36031862686bf018c2b6435b80c6159213ac2eb05aa07dc13a8d02869b216428288828693105c3d743458b2e35e2134c41904d10cfe0fb816305de258a198c2b703890c662f38da482f301cc0bc4317899635f218ac41906270d8428280b70996169a102c20516590c46265896485ff0b84317824718310bf6319859711fd09a621886330c76165c61385f102a61514134807a85db132c3e342cb94e210c215dc1851aca0cc2103c19b049d06c6610889b0362202a0ebc9b70c6106c603184fd00ae358461d85d70cf60344074857702060554642858c82c718c4218406380c60c5c18a84191baa28ea062c2d7001d018e18b831500c60aec2f44063818a1aac03181b10e6103160b180c5051e018c0eb8730818b018c39880c50dbe0a7c0ebc1d70bd201ea0ebc317062a185a062c0c50e3202340eb86c7011e1d3a0ebc0630e6204341788dcb0292081c3ae40c580c61cc4177819b03ae0a543638965018a13242e941d78336018c3988295061d018e0eb86ab00c619c461d82790ec1075e0eb8063862e0c5415d4037812a0514031803700310aee30b816388461d3a049c1070232024c0b142a19b9a046605f80bb003102fe05f8118850b0b2c61d426b8792082e24c8cc8840f0f4c1708206827f13fc09f4207862e0c4c28c8d8f083e0ef20ebc5951af106c6150807a835f18543448d9c832f151429186f88307060c25381f082f307dc15b82570432310c020801882ef05dc5f7835117f905de1ae835717cd05d66108c1b06b505ce17782a51a0104e60868dcd028602ec05f805e82570b942658c8a813307ec04c410b818608f2017c1d706210036006802e81e3003415d40ef801a0a12007c00d001d024e006810a80e7003409c4071801a04aa02fc00d01dd00fe00680928043003403840198042003600c84e702e600340ba8c96804f070454e401d836a2a5a00cc00d069a06c200ac3e3082e01fa006c05f02ea05cc006801905aa08045098015132a2d2c19f82ff09c207aa006c17902ee00fc0cb81af05fa17ac2cb8073001a00740788afb0632272401341af852a005417d83fd0bd6165c013419782f205dc01f855f02e62d2c5968015040a081c2f283990d5d05e601f872f07261a7a01fc03f00bd05de0bb801905c20b9c17286b9035e1c320bbc05f02f201cc17081770e6a0b9c17286b90e1a031427e834482ef0b6c16a8da080bf05dc369805f035e1b4416e81970dc601cc366834903ea0bf42f485eb0bc6165c0b9817700be01cc1a48b1f04be054a0cbc1770da6017c0b9835f0d9a0d2417e8b1f032e17ac1058648841f038c58641778032017c176833f040200544ca405f80be05dc3698073003105de3588177041e00520bbc6b105be05d417e85e91842306c12786d1011e1b7202fc6e30d6205dc0b9826b00be1b4a135c2df06be1b34135820f848e1b44177820e84d70b7c0b98b1f11b209ac2e8435f82e6080400a82fd032a17aa02fc05f00310d2636686d3048e06bc36843458d3e10fc006801d089a142407880e316050d060c1858a86631164194c045075d02e628c8d8f07b626f201dc1ef007607aa048c057012202e218ec257070d0c6e27e8666824b03440928102862300ec68c42bb814e024c0778912850b053404982ba805f0bbc0fb8239034614ec16c802f0126053448e402f85b214ec17781f705763204017426788360f9421789f30c66165c07c812502a50996075832882c3109c0b0422385ca17320dfc2e902fd06ce4db85e881f735fc6cf863081f303ec217407385b20cc2035c065187500561a4801505aa284c262806a8047008c57b8227176d01ae035817702e60b5410b809b02aa166c304817702e60b5410b87490136284c2598da50ea501ae0bb817300bf0b5410b809b142612cc2f24015802a0d240b9805f1426086c16c809b00d601cc39a406b813601ac16e82950b3901ae039871c80bf00541a4805f01f20ad416d817702e6085c04d84b3098a01aa0b6c5f1125d01ae2ce85e5051e1c7412486e3068201aa07cc4b3000605dc0bc8173023e03e438e8717032a151c319867b0aee05b41798d7f0d6e372c38940f982f205dc2598003023e05cc0ba82dd049203e4371868b0d5e023427181ec823f14ec4ce40f985ba12cc0ba81730a8e30e4338867b0aee054c12e82650bc6088c1128b8b09ae2e1a02fc4b30692017c04d84c50bca1cd202fc34902ee05cc10b834909660b6439a85470cf615dc6bc869f087e113428484fd04ce1b4c01fc2a9068100561a4801500be00fa039c67d02a9017e1a4817500e60a1402f8352807f)) (q (ReplayFast.packedGroup 6 0xc76170882b052a0ff2128c25103610c66047884284a3057c12887cd185e03d46e68413109602b442184cb0632211c141813d10210c661b083790ae909463818250845b092411642f785e20712141c08d055204e20afc24705ba2722068c8ff1149018e21382e100f616740ae831f0bd202840688c2100c6057a11ac21d019e0b1c0fc87830505022e0cd8235049a0aa404542f581060062045c0c1017a022c00c42f38fae21ac14a88ff186e1be209fc13f11150b2e051883285231be417d82dd0fad04fe1bc83d5027d05be0b781710bc509d6173840a84cf0d84265826684b3132c12c42678a3235c2032c065191909861c8837e84b302dc2d8424f8a321eea112c687044906b60d68342845b23fc14882f6836306c4116824f11621ef402d890d0ee5093e3c9824f0f7a01ac3d8424f8f2606c4116893b0ee60c943db88ff049e1652116c7ab045a09643c3422d836222c43c387ab045a096609887bc845b08b43b9893b036108b63c987870f5608b43de878705c605fe0fa817e845b06c43d587930aba0b5c0fa83050efa09140be80a30baa37720d8c7ab0f3a08b40d881f704b2098406181df09921ec4211896501e60a8a130c79d0f7a0bcc3b94259836208b4133809b02aa165461082590ee60976061800c84b30f1400641b18f3a1e1c11681b101860b8449e87b91bba23446c741b18ee61e1c1168ddd03621652116c22d0f3a0b4433a422d8f2608b43b9425185ba0a5416889530b3a0c7c2f480a1013a3084112424f984214143d8422d811e1ec2112c89b1016034405983a483fb0b644758552835b01bc0a5411f83ee0bbc08f414b892a16ac11e40a990a618bc43c40a786e20cf419d837b06bd01f611781c702160ae413d8cb280b708bc02d8403029609d2016c02d072a029c03e80a90f2e00b420c876d035a10c20ddc417077506b631881bb0c7502a60168395014e00b403e8a9f015206b20d8cc1b1842093c6d989b6835b06b43ee40c5987606c4338407d844a00b417580a7072a10641c9876d05ce01f41df8c8b05ae10c405684c9173618c4319823d047e30842cb827303fa031447f87a6844b03d42ae839300fb029c3b6841b00fa1eb20ebc41706b1029e07a80a6832f00fc13340a7814e0e4c0cb819d88320b2c3b44197805a22c40168393014e1dd420c8431072e18cc47d8764814f00b41c9819d032e029c20d8358814f029c1e58780832f106c1ac819d07260b9c20d802d086204b431886330c76309c2f8861104ba065c3c4419d805a0e4c458841b06b206741da87890d22106c0d88162833b0bac20d81f712c6058a0adc4d1033903162ae82eb018a075c268851b051a08f407e815a83af15740d280c4815302a40eb4207817a030400c41e383362e14079401f8002007a0a6c7fd02621f22054c6311836308410382ac814f14ec17781f705b2099c00680a9014e030400c814d022d00c61568b55052e00c20e7c9631b1906661b084fd0cf104962ae82d703321314192821d0432239c238812503c506e664684bd01460c620d0c3e30855065620c811b0aa905fe25e8ddd014616542cd85490bc6171c13040db88b235741d54081858205fa016c02d01021e3c06d8862810300b407a82e50102023c26581cf0ed9020620c83f50f4900b607a802d07a6107420c82e5025a322c2188513099218c404083e307ca1daa040cc211016226c07e83cd0b560202016c02d032a03d42198631183618bc0dc876e832b00b41c584330c620b8c1df8c210a0a106c60d8c29045a065421986330b2e18c40a989fd04c6178a0cac3930f65034e1438289058e095c12c81a1033e0dd2016c0f5086618cc6138597071600b417a83b5063a08946ee83c9083606544fe854702a6055463e84b301360d8c517861304a20e3c27780d30ac6173a1e4c1b90f290dd60398374844b10cc319859704490e2e1c5802d083a0b9464584cb083210c4318855d127605d41e4438b805a0e2c2ae893b16de0fcc19284330c66165c3188c1b0c5e05d46ee87c882eb05d45a5438b805a10cc31985970aba0e2c19282258372089220ec3e507c61e32003c4eb000d102e172876687670f941f183dd0f410c5e172831684cf0b641d9424d83ee03ca0aec2df049904ae16c84c50aa50496223850c805b0ed4095840b083a0b7c13382df08361e3c34b843113a618c4319863b1842165c2f8815d02a6055403d80d100ae0494016809d07391076205812b01ea06b43b3435f82aa151c050809d096a12e41af440b82560e4c3c5412b872604aa0b3cddd105d04ae09582dd02cd085616e821487a30b8c1e8432998fa0ca212ec7970f3e0e5c3c04215848e0852112cddd0efd059e20c87c702ce10c411286310c6618ec2f185970be2054c12e82fa844f089c5d7412b8f3204ac3c54375807e087200fc1f7003d0b4e05680fd0af107260e48b98839f0f94529405985aa0402015c02b00b106d60e781b5176904de0e781c11741008e011813683c70b54262883d03c6086210bc41706e905e60f08cb9042d007e0d18179003e0b4a1a9ccbb006a09cc17581f705aa0b4c26b835282f309640d28178837b0e040de440788c6241a18ecc3b0fb1045e08b831c8803136c0f743fb9876200a1fcc91504390fbe2008d86829b053463b43df98ae150a1e8c0b7077d04a621781290c61) (q (ReplayFast.packedGroup 6 0xd8412c400582b20a54002886501d2228a014c02910fe222c27f80eb006e026c0ba8d6a806f003c014888b01d613fc00d8819053221fc262821b02f609c42ef860b02bd00a6170801b000a2194452822d103d006e00781b1005200fc069805d0036168c2d485970d1202bc32880b28037202c00d8036807f044401f40b385520a2407680b28037001400d8864805306c4154800f01a6023426282d9043a0b040fc80cf005208d2057c0af000a034201fc109007d02ce0cf803e80bb01743f140af91fe222a040c41103f9018e2ae830b01020492030c66b0485017600287f6806f221405b885a8043165461085051109006e28288a2801f003c13c801b001e048441980631081006e007827902b6003c090801b060e373414180f5015a04540108061048a221444681f50a32088a010c063027e219200dc01b0fc6109c057885b02b61044007887f0146008440c8299110a0d8402e8037081a35946ae83b10bf20ddc0d7888c806f1f8c40c829910fe22141b080a305de104409781bf002206f42ca86070cc60bcc06e80b30a261464446811307d2045c01b83cd03a7052c63840b381ba0b9c213841106561a0c3098377016613e413183b105660c84101836a816702cc29941bf86c205f4051872d07122b6425d84b7040606fc2ca8ddc837f0b9c2138c1b0c2e178c6c7832b04aa094c2b58517071904be43f836102fa12cc09781bd0c0e0da20dec01105ce109c60d86171b1e30a41bb888d09920fa40c780ab00be18b20c7c0bd1ba104be56e84e101662b5a02ec87f0fc622141b08389025e017206dc3e90379017640c800f00ba036a097c8190a2235540598ade81b720640be887f05de2e4c5cc8b8d15aa12ec25b80db0b7e170c2ec820d080a07cc097818f04fa074c28f8b96825f08e411d80c709b6218206dc2e7084e1cb460d86171b1e0cac44685150a2e044c1c68b1901aa15aa02ec17d096636c402e8b990b86152c2708c1b172a2e4428f832a80430bbc046819b1bb6139c26e84e3187a154200dc295015e056c208800f0242018403187f712a6006c18781b3004217b41f48381103e063c2e080db02fa092c19e81d2815f02bc14a87e3052a0d0a057c00f02b60b94057812f0fc503b612b80ed070904be213887f025e091440c8885099606fc2ad8519111a044c1f48318837f0d8426580b7084e183a097c0a303ea06fc2ca85c305e6083412f89a30b9604ba0dfc1f50b9204be11888848167128443b40af82420b940fa82470c7a076c2f485eb1842306c2f1812f0c5e094c3fd82471016078c44d80b3015e027c1d2415b801e09e40ad41b391ba01ea0adc00f0242056c445887f09fe35b407581758b3218740afc21110ed056e03188a512fa23fa09fc063048e299c45341159032018c40f406190b60c74432400f837e04fc0af8061001e0b843c38293055a0d6c0d983950f99018600782ad0546057c0d88115018624f40ad824b00c23574107415b83a2209208ac2ad05460b840d98114827f20cc00788190f3a0a5c1568174822b05d43e041078336030c08580bf045e03cc08a81fb0032022406780411bad003e0af819b0626041c061810b02b603cc49e84cf0572003c09f410782be0c4c419888508461f8c08385951bba21fa083c2e7020d0c4e0af819b12920c4c061810b127a132408289648627057c4a4830f83360082083cc211836202c44d80ad01fa370c31b810680430b8418787cd07fa1fda007c411001e008426b855284130824564415f9292057a17dc42706250bce165815682bf057c3ce885b068a03d41ac415f82be03d41ad82fb06bd057e170815f10560ff4432415f85e6057c17f88a286bf0b44436435b85a2212a1a2c2e5111a107c28c88850996156c1a2868285f70b8417d85e91836363c17f80f511590d663f18343811e221219ec525171d04fe09f888c84630b94118433b8a2233e40674319811a30c217cc3db04a10bce18c87cc85230f6c1d4417581c605f40ba8afc83cb05f43e041e38b2e0e9c0a841759aba2c820b8c5211b71041e17781e28207328414640e983ca0a42002c063036203a419383f7185e040c14a8005020d040e19383f7185e10444a985e902ea0bca074c1b100c603a40028295020603d4083c7d70f82092417c85e9183618bc3fd410385b2131408180bf185e04346e682f107fe0fdc05d812b09f223ac16381711b9e017c07881070126086c63f808707560f4c2738c73009f0b84027886d0a3235d46c7404f84a2209444f8249009d094628c8d750d0d05c667081a70519040e3eb87c1027a2012002c1b1011a0aa406987d7052a06c40818113000a0fa40a44005876a06c440080eb09fe05240a183d30ace1fbc1918bbb16360e6c00286210c3616342cf85e10cca31ec6b58271091614e2081c2e1100a040c28c868708221a14095857309f214d41ec87ee81a70b6461780d307ee04aa081c80503b22002069c2f101ea0434154828301a6373c67040e985b213140ac82df084e0a542ce8291063e057404d809d014217a4070821d184207cc40585e300ae05c41ad858d05a2040a031c1b104a20c1c1708221064a1c0c3e6842705a2254c14a815d0bd2018c18f859d1842306c1b080e901c203ac04e880b0656185c02b8515000d0c9614a8324836706cc17d425184a20c72192c2e107f9) (ReplayFast.packedGroup 6 0x18443f24019800e006402e8a9908320f8c21786330c76309c2f88c3b12a6027c3f2405d8032001c262806300ba10641f1842f0c6218ec60d85f112a602a202ec007083210c4319859702aa026c050809d043631f41f18419086218cc2cb815301ba18ec2f8863118363084090895300ba04a43ef87250449017620c87d101aa036c08b4019800e2a6400c855f01ea373403780cb16d62a441a8835706aa2d845ba8b6f18fa0e8c64383a1160900661f1807f000e131416c8c2f00ba0fdc209812b085e006431882f718360a3c1e780a880ff0f8c00384c505b210cc319859702aa026c10e82c7058207e46e5841907c610cc319859702aa026c318860d183604bc54981190176024c03f8087106902ee42a8687110501fe1b980e7042d017607a810d05060fac18c404b87aa05aa01fc02d0229006616388ea802b00b408f400987660f82003c009003204e4069800700961bc416480c4800f00240038019002a04e4069883907c603ec02e803f1099012e20d807e801302ec00380090556023402540098176106c00a800901ee04c408882bb07d20a144494111824628ea07bc009000e03dc4dd855d103a05f414c82a7164103de00480bb000e00540bd82bb01ee225c1e981448013005400481108247165c6138155057a151a088c0bb08360f8c21786330b2e055416284e5040a2d2a07bc2d70aba26aa025c41b086218cc2cb815302aa037404d814305a6033a004c5111aba10340c2818719f20aec0258009086e13da05dc139000e005400c80bb0fe213f414285d70fda00fe06e82a7007d02ee1f180190272106421786330b2e309c6ee80ba81bf128414c8d62802b005400c812f0f96001c13c88490dfe0a14062406191a20caa00ac06101be005400c83d707c61fac39d80c51139037e003801505ae15746b480f707ba26cc1f1881a80c30f7400a405d8836057c2174015800e018415582e90222044c08082b7050e144c0a78061011a001c155813902220064089805d028604b406e80df09fa005409187f281bf1f640e587fc80c3006409c800705d2044408982a70c020adc1438513029e04b4030831b0532106406f87be80c3200c3e180eb00c1051620d834a8223001c00c8139025e044445987ff1876106c2b84111882a044440183fb09fa19c460d86871b6a1f5414c805d0f7d04e613c8006825b1fc446487ea80c313fc14c84a100c236e2084c113186103b61f48c4081ab23fc42b40bb98761fe205ac10901d902c60468dda813f221c1e8885c800f04e41e5841901760e24173809f000e1bac4168c1506c202ac3188633077e04b430b8c210b2e02d405885151136054c06a8260813f0f2c20c88791b92059a003c2e708620efc0968c8b0c6218cc05a80b106da30840b785971baa226c0aa84f10772035404f8006827300641e587c50fba37742cb8633182a1f7a08dc11b10a1045e17380d1085e18c46108c1b1b1e0d3207cc85f011e2242069c0d3029a30543198597184e377461d87ce81a71f9c0dd87f900ff0f8c03f40bb81f2034c41880bb0b2e18cc60a888081a70f7407c80d3083610bc3198597022e02ec418411781f2034c20d82fd085d034e00c80d281f305b400c812f0f960c943fa40d3825e1f8205dcddd0781012e0258d5506190066069819700320c1c08b819e8033034c6e680bf021a106405d82e101da017c00c80870272051414783d301f1065e0698415060e373405f810d0506045c05d80ed00be00640438139028a0a3c1e9842b0c6218d460d85730a32363c29b8c590942204a08bcdcd017e043415380bb01da045c09c416587d20e04135411993ca215c094888081a70c1c617810d05e2104c08c82a702ca0f4c21786330b2e054c06e8143011a034a0b2c2f1032d046607a8307025e046442288ab10d20bfc444411985a206bc43d410f8832372c16d82bf021e059418f80f901ba0f4c1c38119028904be47f8597025d04660438118835f22041838857062e02b46e6419f9b9a03d4056887d10b20c5c4414197821a0c640a481c5010e095c1504175937e19c209fc13f0f5102ce01680b3023d057e47a863282b300b40ac413782be04dc41d415f979e0724553415b905206d44dc8bce82b3047c1c9813f8f0a04c43dd412f8c662aca092c08705e9047e1c987a88237023c4384117810e006208ac3930f35044608d8d9c80d30a9c0868601124a0a0c15b806881e30b5418240e9888223da069c3310c0103461eb839e816737743c240af882a0d22055cd7f129e18c2040c0ab019d01760cd808d1ad2311c15c82ab05d6100411d404f897a028c0ff8c8c807f0fa445c40299b623554274402180ee2a0a007c1e50f990016007800505d215744aa401b82420a42002c005001a003a002c00f098a001409089490036008442d887f0fc6221407182e50846132c0148157013603d410d888d02f61464133855b11161a0c20885db128e04aa014c4cb08460b942ca8c1b0ab614644af402185c21a2c002401b800a006c42d80e30042054a00dc00505be1a2a002c00f05b206c41d7800f000a003600680c1032e03bc08f4005803606c400784c500521044040832702560b1c16081f909f2001402e810d01ea02fc0e2809301e2017c1478087043605146a083d309ce31cc027885b04a22232002c2e7000a216c43f8885006f)))) (q (q (ReplayFast.packedGroup 6 0x3e414b8046800306a402e802105d61804181830901f209f413f827701c608bc03e8029000200cc0098653192633e2019cd5503ee015a014c2eb061206a42898c9709c2246407382c500c20542010c12100ba00a415380f9054a0a3c175802700fa038c17380ff023600e401080330cfd008602e80e301ce00846d88d5d0a222c041048afa80430174055817d00422be201cc11d029d00860558073194e008201ac4fd01be1512019c1a505de07dc16a80ef01220eb4028402985de00d403a803306120adc6c480ad0242009c1528039051a08dc0148b4b03222cb40e080cb152100e601382a7007101d60568121004e0a9c17782c704660a3401cc0fd0a82001c6bc818b0b2a109c0c4403382420c0401a803905de137c11d803300a100d6090854105de00d40a7807502c2255203ac1210a8205cc01a8103029e0a9415382ef02160c2415c840f099e0cec2a080c30a8e151425984f9070601d40ba814709ba01e423a414789ba04da085c121054a0cec2a08173006a040c139814f054e0bbc18084df031e08fc16682cf09ce1394061854509f20e0c0a38475065a01e404040c39abe001a01ac2a5054e0bbc13d8239006a08f415c833b1ade136c64b8184804f030c2c4818704f60ae408584df1add00760138899035600720c8c1cf0165061e17780c30b1209ec1b2417382420a9c003854102a6142c00583f30012038c589417181d2332a0b0c0ef06a5053e0d180c1020504860c38cb30572103c05682ef056e0a1c07e81c705ae340c0b98121015601f4073842705ce05842d185a90bb61a2414c832b1b3a046c08980f901c605c40c84121830e32cc15c81c705de0adc143840f015a340c0b980fd09fa30ec3388677184217740b080b3001e038414c8db904da038c157814f1216044c090418b80fa35840a7418789be0c2a0c2c0ab1ac203420bdc2ef1b2905d605580bb0262029a081c2ef020505be17082e5012505b62af8153181d009e0138baa828f0bbc0a3416b865e0cd20b3c05d01cd00e606080c90071059627d80e682c70f54096415f8abe142c0a98b7e82bb0a6c003415993ae332a041c083011a069a003c0070361055600382ca82a7001c4c2414f800e1dca0a6c0071055051600387d6827f001c3c9413d800e21ba09cc007115104be00388a2825b001c3db412b800e222a094c00710d5049e00388b48247001c4564121800e201208fc0071119046e00388b68233001c3fb4117800e1f8a08ac0070f390446003887e821f001c43b40fb800e1ee207cc0070f7903de00387a281cf001c42740e1800e1f3206ec0071085036e003884081ab001c41940d3800e211a068c0070ef9031e0038824818b001c40b40bb800e2042059c0070f8102be00388188157001c41340a9800e208a053c007103d029600388ae8143001c410409f800e219204ec00710d9025600388668127001c42d407f800e1fea03ec007100d01ce00388a080e3001c44a4041800e20da012c3db17f1000e4b484d912d21374126819b0006032c0f740038006086c4b4824d0336078426f80c119fa31f45bd8ad316962cf45488177004a2d8200ac4c31331000e001821305aa093404d819b0116031c0f4828f148e01bc0038d610361000e126809512d207dc177800304320d04020807104b6081a001c4b30986000c00a406f800e223a031c2b51a110016003804b00d61f8c42d82e3111a0014031406b800e012c4468007000a0c1c42d82e500c7001c485888e8097017400382e1009624c445b404b800e0b8420f804b00c6242c45a830710de04f4141882680c7001c1708519052a242c0d9880680bb001c002400f800e003a02dc007052a0a6440c405789c20fe201fc007138900b62118310803f066c49a4019800e221200bc26f0aad00560fb82ef012201c40fb82ef012231540d2801f00e60862006c2b71495001e00c8017001a001c0168393007e00543c887bb121a04fa00ac007001a00fc01683930029006600b88b1000e00340168393003200fe07d800c80331e4400ac015062a1eba00bc3cb001a001c07d803e801b001c1c9800d005a1dc402b80191162001c1c9800d005a1dc413a80aa801b006400b8007003224ec0064057850a1dd200cc0070726067400c805b000e0e4c02b8007005a0e4c05784310c66165c16880b280b7001c016839303be02bc264825d0f8e1e5c34e803f0f321e7c60a836102c618cc6ea860d0b2e309c1be80a680af1e5c3c081d70f310066003802d072602bc218863b0be2015c00c89530f35015e3c882d10f15005e00388b100b6056403e810709920e4c003801700ba1dec1eb829900ad0176003805d02ea323202ec393005a093c1eb8194802f00b41c980af002e1e2202bcdb70f5900360168393015e003400c87af00d61eea00cc3d705ca00b41c980af085618c460d8129196e155a006c02d07261e5400b8790800f001c54c801900ae0034003830700ba106419f400d800e003402bc0071532015a02ec7db04d21fc202bc01900ba3164031811b01f202ac20c829512a6167418f815d139a062c2f4809d0142038402b812702de0e72031c7db0fd20bb43e9405d8032017420c829505a2043c052896480bb10644288871025203440b288728033001c54c80070032003420c81a10c7617c43198c270c6230ec003830712a6) (ReplayFast.packedGroup 6 0x3ac5a78b41039a2d92011c003003a0084005802300da033c04d8005000e00ac075829d148d008e001800b004631f4002800701d600960278a83151e070c5434023803a16ac01c40218006017454c8007004a3584055401d80460b5401080cd01960074001805d01220c2426f82290051008e01080cb003a000c02e80230096016c2af8029177e089c5794023803a008a010c021000a0096003804f052e038c6bc8599078e00ec09940238016001c0b7868b0055001654c805d0abe0012010c003014e02841b0801d018a0b9426585b1016e002c059401d8006011c010801d12f202ca010c0cb019a008200ec01309c6137462a823d0192018a00ac0510b56056a002ca990006017400a8005015624cc057400583ee000c177817b001e014426e8c6b18aa03242038004802b002c54c816f0186000c00a80a1016600dc0624015953201740018029002a16ac00e846702b5005602884e309ba005463e8d2d0435005606a807704920092002cd1d00a1000e00a84df01e2000c003819300ba35840374003811a005426e8dd9011a005426f800500060fa4084400380ba125c2d5808d00e2000c22384d30872141c011400380ba000a002c05d0006001200dc02d00ea2cfc5ae801b15cd00b65b98aeb1686006e115836f0129005600a805900360804016801500b201742af801b051e03dc0c18c7d19ce01540f8402d80ba157c0d4866116962df45b58a91011612140ee8b74804b00642658092802b016402e855f00360234066808902ba00541998b610abe19845b581e701dd008e0a980f8803701742d58025005a006c0f78d27047a008c014402b8126006408882fb022d006e152802d004a16ac19b81a90402017400182a9005200cc2478dd318fa006c02b838915222cf45a5802b16c100ce2d58cc9015900b601280cb019a00b416a8179061500b600b85ab00ba02b4014402580ba139401280cd0436018c0f08c490abd00962d584e703de0a94019401b958630445e78bfd090a16ac5da400d81520104053400b81ea011c005816f00ba157c006806b02ba0174023801b023e027401680e48037057402e81d11b1e02e40378683093e309c2a384b309d234141f8801900c20092006c00b00d6057408a81b701f5002e023800b05e202fc0068069000d0036023805d005203d4006828f054a00d400d805d02360b9403980b8806b02ac01a80c6801b011c02e802901ea003400dcc4d05ca041431785570a32048a006c2f11892011c02e802901ea046c0b3868701c61a0c2cb81390146055a005c00d0036150407a800a801b0bc46e5810d00d618041538925001a126c086804701060fac0a4401b80ba011c093813d05ca03d40ec811a8017054c1f6801b001503fe046804a81fb13ec054401b8036058c1d4407797e62ffc03b8ac481f32b1c5fa8077180103de5488b6100ee2daa077c07516e903ae05980a1011e0312073c12b00820442072c2e11262029206fc13d0262053201ac4fd05f1002e285803500162c4a06acbc5179201dc55340c381860442068c94b056a31aa010c18103ee008201cc03915162a3c03a8a8c807300e45ad807716c900e6045803916ad030e061893105be0b7408c8047013d030e02e81388133018c635409185822484031407b840e0262025c2a7026a05041478091015e012c02e80ab015e03d403d80b28123017415381410276157c039805d02be2dd40b8821e80f706cc03d815f0a2617ac1c08090815b157c0114091876e05a201cc35d0071022e1ab803880ef0d4401c4075869e00e2039c4a1007101c669e816a80c30ce401c4029805204f202bc00907e6142c0058153006a2c4a028c03902ee31f409b404f80ee00e2023c107060e00c2020c323007100ee1f380398076043c01c80f71ac20174039403980e22a640208279007100ee02e893300e500e60988072806b038c075812c80630174000855f0062001a00fc2ef003d00ce02e855e804f009c0cd805d0002012c037810f023e00cc057402780020bbc01381f718aa022c11c84df09ba012c065815b015d009e000805d009601bc00c811101aa009c0cc4029987619ec2bb80291af204fa014c035187619c460d82e90cee18741538601056e00e40a282c9065600a404e40398c020adc153840905ee02741418265025100d6049816f126100ce1ec80348053044c6ac402782aa0442010c0630471005e0a58346801f31bc6384001804e00040108513001e0a2c08c400f800230ec00080270052008428986710cee306c2ee800f1532001c195807f09fa038c2118016801f19c460d80270042144c007832b01c1009e01082eb004e24a401d400f806600a400080210a260bac01c82b9007619c460d84fd0656003a01dc22f05020d92007c4bd001e0f7c158804e807318040614033925a0a940cd802105d60c0c6818ce9057200ca014c02105d60a3c18583031a060adc15c802903360b0c019c0f31b5602f424984db03d600ec0c683bd087500a6014830700020084289828b053202ca014c29b05320342000c05d000202ac152819b0042144c175810119d20ae407e80f306ca02b4120807c80030174010851305d6000415c82d501ce05f401480a50846039413e8187047208ec03e80ad09920b9c471880a8053000416a81a900ba00846aa8d5d19f2004c140827d0286)) (q (ReplayFast.packedGroup 4 0x2cb2007c005000e005c06680b5010e009c092811307d20fbc03d40078002000c02e8007001e376c0ba80118abe0052007c4dd000e0bbc0c78005047a068c02f8012800f001400180cf0022074c0038081008600e426e8dc30061001e0028003019e00440e982ef00ba063c0fd84dd01e60072002c00300ba032c06080bd001e017c00284dd09ce00940cd8006800b006c00e85ab0009006e177819b03da31f402280d700720364105828c801f032c177800300ba003c16380970466008c01280210036082c66481ed051a06b421b80e9031a0f0c19440258192032c001805d09c6139c00381a915a62cf45488b4b16fa2dec029804c8047032c009400f8182032c177800300ba003c01084dd09ce0e640098007800e05d40278a908043032c010819b03da31f401c40218196000c02e8013003b001c0ba803918fa009200dc0cb00060174002401381da009a002c01302e9000e00180050045000e011801b004200742d5800301960334025802b18fa3444017809909be016c016c02d17bd00be066801b019600ac01180870006362a016cbd700ea2f6a015c96f01a1008e001803100370074001802300ce196432d80cb001616ac0158079005e006c592804901d500ae001801d0016008c550843700ce196432d80cb0b56012c04383330036) (q (ReplayFast.packedGroup 3 0x6e403f400d800a04bc04f800b011e0462004c2fb00f9001e06d80dd01c20bec0a6400580120014000800300ba157c0138113001a138c26e8c87003e001c00780e7007e092c06d804101a5003e64384e3000601745e28bf10022092c007806e8023034c0b2815917e9003e12584bd0221003600480050006017400780b1015603f405d80a1001a029c6d38361097a0d9a007c00100ba157c00480050022032c00b803d01fe00b45b0829f01cd0026002800100ba0fcc004816c800f029c055800d03aa02ea002c005000e13746e1800f0061001e00380cd0002088402e855f001e00c40ae8ad316ea2d2c330808503c2) (ReplayFast.packedGroup 2 0x1740028001014a04e409e800b001100060008003000a002c003400180020014006801902220194049400d800a0174001800d01be027a006c21505fe04ba000c00d00ba000c000800b001e0b9c0038011014a0bec09e401182fe00a2007c07d01c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19226 : (runProg 6 (evenMask 217) (s19226,get4 s19226 0) p19226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h26 h46 h60 h63 h64 h72 h78 h80 h88 h90 h91 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u29 (R u26 (R u14 Z1506 14) 26) 29)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s19226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5293 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z6474 u88 88),Z1095,Z1095⟩,⟨(R u109 Z2319 109),(R Z7795 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3645⟩,⟨⟨(R Z167 u8 8),(R Z5725 u103 103),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1406 91),(R Z6708 u64 64),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u49 Z2586 49),Z3881⟩,⟨⟨(R Z535 u27 27),(R (R Z6044 u16 16) u80 80),(R Z535 u27 27),(R Z535 u27 27)⟩,⟨Z1645,(R (R Z7197 u16 16) u80 80),Z1645,Z1645⟩,(R u26 Z2965 26),Z4346⟩,⟨⟨Z921,Z6258,Z921,Z921⟩,⟨(R u109 Z2110 109),(R Z7489 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3357,Z4955⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5392 u103 103) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R Z6532 u64 64),Z1148,Z1148⟩,(R u45 Z2395 45),Z3715⟩,⟨⟨(R u14 Z265 14),(R (R Z5781 u100 100) u112 112),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u60 Z1432 60),(R Z6820 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u60 Z2648 60),Z4080⟩,⟨⟨Z565,Z6086,Z565,Z565⟩,⟨Z1712,(R (R Z7400 u16 16) u80 80),Z1712,Z1712⟩,(R u60 Z3055 60),(R Z4516 u100 100)⟩,⟨⟨(R u91 Z971 91),(R (R Z6324 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2176,(R Z7556 u64 64),Z2176,Z2176⟩,Z3460,(R Z5014 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5476 u102 102) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z6576,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u113 Z2512 113),Z3774⟩,⟨⟨(R u72 Z332 72),Z5964,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1490 93),Z6872,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u120 Z2764 120),(R Z4224 u103 103)⟩,⟨⟨Z611,Z6144,Z611,Z611⟩,⟨Z1789,(R (R (R Z7425 u16 16) u80 80) u88 88),Z1789,Z1789⟩,Z3158,(R (R Z4572 u100 100) u112 112)⟩,⟨⟨Z1001,Z6368,Z1001,Z1001⟩,⟨Z2223,(R Z7643 u88 88),Z2223,Z2223⟩,Z3512,(R Z5203 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5545 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1316 26),(R Z6652 u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u49 Z2532 49),Z3854⟩,⟨⟨(R u26 (R u14 Z465 14) 26),Z6004,(R u26 (R u14 Z465 14) 26),(R u26 (R u14 Z465 14) 26)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6979 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u120 Z2877 120),(R Z4296 u112 112)⟩,⟨⟨(R Z750 u13 13),Z6196,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u45 Z1873 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3317,(R Z4703 u112 112)⟩,⟨⟨Z1029,Z6430,Z1029,Z1029⟩,⟨(R u60 Z2258 60),Z7734,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3570,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5313,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R Z6484 u88 88),Z1111,Z1111⟩,⟨(R u109 Z2324 109),(R Z7822 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3675⟩,⟨⟨(R u72 Z179 72),Z5732,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u91 Z1410 91),(R (R Z6782 u16 16) u80 80),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u49 Z2591 49),Z3885⟩,⟨⟨(R u91 Z541 91),Z6052,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7212,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2994 u90 90) u124 124),Z4362⟩,⟨⟨Z932,Z6284,Z932,Z932⟩,⟨Z2136,Z7498,Z2136,Z2136⟩,Z3385,Z4964⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5422 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,Z6544,Z1155,Z1155⟩,(R u109 Z2421 109),Z3738⟩,⟨⟨(R u72 Z285 72),(R (R Z5809 u102 102) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1447 91),Z6833,(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R (R Z2678 u100 100) u124 124),(R Z4102 u112 112)⟩,⟨⟨Z573,Z6094,Z573,Z573⟩,⟨Z1736,(R (R Z7406 u16 16) u80 80),Z1736,Z1736⟩,(R u60 Z3062 60),Z4528⟩,⟨⟨Z989,(R (R Z6332 u16 16) u80 80),Z989,Z989⟩,⟨Z2183,(R Z7575 u88 88),Z2183,Z2183⟩,Z3465,(R Z5023 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5492,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1206,Z6584,Z1206,Z1206⟩,(R u113 Z2516 113),Z3800⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z5974,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u93 Z1494 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2787,Z4246⟩,⟨⟨(R Z616 u80 80),Z6154,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1815 u100 100),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z4614 u102 102)⟩,⟨⟨Z1005,Z6386,Z1005,Z1005⟩,⟨Z2237,(R (R Z7659 u64 64) u88 88),Z2237,Z2237⟩,Z3536,(R Z5214 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1323 26),Z6660,(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u113 Z2552 113),Z3861⟩,⟨⟨(R u26 (R u14 Z476 14) 26),Z6012,(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z7073 u16 16) u80 80),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u120 (R Z2888 u88 88) 120),Z4316⟩,⟨⟨(R Z774 u80 80),Z6210,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z7459 u16 16) u80 80),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z3321,Z4926⟩,⟨⟨(R Z1036 u88 88),Z6438,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2272,Z7748,Z2272,Z2272⟩,Z3614,(R (R Z5269 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5322 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1121 u30 30),Z6496,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u109 Z2361 109),(R Z7839 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3697⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1424 26),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u113 Z2605 113),Z4061⟩,⟨⟨(R u91 Z546 91),Z6062,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7245,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2998 u90 90) u124 124),(R Z4388 u102 102)⟩,⟨⟨(R Z957 u27 27),(R (R Z6300 u16 16) u80 80),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z2150,(R Z7506 u88 88),Z2150,Z2150⟩,Z3434,Z4973⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5457,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1172,Z6552,Z1172,Z1172⟩,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z3758⟩,⟨⟨Z315,(R Z5838 u112 112),Z315,Z315⟩,⟨(R u29 Z1477 29),(R Z6847 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2731,Z4190⟩,⟨⟨(R Z588 u16 16),(R (R Z6110 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7412 u16 16) u80 80),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u60 Z3072 60),(R Z4535 u112 112)⟩,⟨⟨Z993,(R (R Z6344 u16 16) u80 80),Z993,Z993⟩,⟨Z2187,Z7612,Z2187,Z2187⟩,Z3491,(R (R Z5031 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5532 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6592,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2522,Z3816⟩,⟨⟨(R u1 Z408 1),(R Z5982 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u120 Z2820 120),Z4258⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z6170,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1822,(R (R Z7438 u16 16) u80 80),Z1822,Z1822⟩,Z3208,(R (R Z4632 u103 103) u112 112)⟩,⟨⟨Z1009,Z6408,Z1009,Z1009⟩,⟨Z2241,(R (R Z7684 u64 64) u88 88),Z2241,Z2241⟩,Z3546,Z5224⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5709 u100 100) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u26 Z1333 26) u30 30),Z6674,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,(R u113 Z2557 113),Z3873⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z6024,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z7117 u64 64) u88 88),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u49 Z2907 49),(R Z4329 u100 100)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6220,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1998 u40 40),(R (R Z7474 u16 16) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3331,Z4931⟩,⟨⟨(R Z1041 u88 88),(R Z6452 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7762 u64 64),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3619,(R Z5275 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5368 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),Z6512,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3707⟩,⟨⟨Z244,(R (R Z5762 u100 100) u103 103),Z244,Z244⟩,⟨(R u60 (R u26 Z1428 26) 60),(R Z6806 u88 88),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,(R u113 Z2615 113),Z4066⟩,⟨⟨(R u91 Z555 91),Z6078,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7308 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 (R u60 Z3005 60) 63),(R Z4403 u112 112)⟩,⟨⟨(R Z962 u27 27),(R (R Z6310 u16 16) u80 80),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z2159 u46 46),(R (R Z7511 u64 64) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3454,(R Z5004 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5471 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z6564,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R Z323 u8 8),Z5954,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1486 93),(R Z6855 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2751,Z4210⟩,⟨⟨Z601,(R Z6122 u88 88),Z601,Z601⟩,⟨Z1770,(R (R Z7419 u16 16) u80 80),Z1770,Z1770⟩,(R (R u60 Z3078 60) u64 64),(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z997,(R Z6354 u88 88),Z997,Z997⟩,⟨Z2205,(R Z7631 u64 64),Z2205,Z2205⟩,Z3501,(R Z5042 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5536,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6632,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u49 Z2526 49),Z3821⟩,⟨⟨(R u65 Z440 65),Z5990,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1535 93),Z6954,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u120 (R u104 Z2869 104) 120),(R Z4278 u102 102)⟩,⟨⟨Z724,(R Z6188 u88 88),Z724,Z724⟩,⟨Z1832,(R (R Z7446 u16 16) u80 80),Z1832,Z1832⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4656 u112 112)⟩,⟨⟨Z1019,Z6416,Z1019,Z1019⟩,⟨(R u60 Z2250 60),Z7699,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3563,Z5233⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5717 u102 102) u103 103),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1391 91),Z6692,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u49 Z2576 49),Z3877⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6036,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1628 u30 30) u64 64),(R (R Z7188 u16 16) u80 80),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,Z2946,(R Z4336 u102 102)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6238,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z2084 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3339,Z4941⟩,⟨⟨(R u93 Z1076 93),(R Z6460 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2314 109),(R Z7781 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3635,(R Z5283 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5296,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1099,(R Z6476 u88 88),Z1099,Z1099⟩,⟨(R u109 Z2320 109),(R Z7796 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3649⟩,⟨⟨(R u72 Z172 72),(R Z5726 u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z1407 91),(R (R Z6779 u16 16) u80 80),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u49 Z2587 49),Z3882⟩,⟨⟨(R Z536 u27 27),Z6046,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7199 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2978,(R Z4349 u112 112)⟩,⟨⟨Z922,Z6272,Z922,Z922⟩,⟨(R u109 Z2115 109),Z7490,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3359,(R Z4957 u102 102)⟩⟩,⟨⟨⟨Z35,(R Z5398 u112 112),Z35,Z35⟩,⟨Z1149,Z6534,Z1149,Z1149⟩,(R u63 (R u45 Z2396 45) 63),Z3722⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5791 u102 102) u103 103) u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u60 Z1433 60),(R Z6823 u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R Z2651 u56 56),(R Z4084 u100 100)⟩,⟨⟨Z567,Z6088,Z567,Z567⟩,⟨Z1723,(R (R Z7401 u16 16) u80 80),Z1723,Z1723⟩,(R u60 Z3056 60),(R Z4520 u102 102)⟩,⟨⟨(R u91 Z979 91),(R (R Z6326 u16 16) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2177,(R Z7565 u64 64),Z2177,Z2177⟩,Z3462,(R (R Z5016 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5483 u103 103) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z6578,Z1200,Z1200⟩,(R u113 Z2513 113),Z3793⟩,⟨⟨(R u72 Z334 72),Z5968,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1491 93),(R Z6873 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u120 Z2773 120),Z4232⟩,⟨⟨(R Z612 u80 80),Z6146,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z4584 u100 100)⟩,⟨⟨Z1002,Z6378,Z1002,Z1002⟩,⟨Z2224,(R Z7646 u88 88),Z2224,Z2224⟩,Z3527,Z5206⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5551 u102 102) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1317 26),Z6654,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2549 113),Z3858⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z6006,(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨(R u29 Z1567 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u120 (R u104 Z2878 104) 120),Z4306⟩,⟨⟨(R Z771 u80 80),Z6198,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1934,(R (R Z7454 u16 16) u80 80),Z1934,Z1934⟩,Z3318,(R Z4704 u112 112)⟩,⟨⟨Z1030,Z6432,Z1030,Z1030⟩,⟨(R u60 Z2259 60),Z7735,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3589,(R Z5263 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5317 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z6488 u88 88),Z1114,Z1114⟩,⟨(R u109 Z2325 109),(R Z7826 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3677⟩,⟨⟨Z181,(R Z5733 u112 112),Z181,Z181⟩,⟨(R u91 Z1411 91),(R (R Z6783 u16 16) u80 80),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u113 Z2602 113),Z3886⟩,⟨⟨Z543,(R Z6054 u88 88),Z543,Z543⟩,⟨(R (R Z1657 u80 80) u88 88),Z7224,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R (R Z2995 u90 90) u124 124),Z4364⟩,⟨⟨(R Z933 u90 90),(R (R Z6294 u16 16) u80 80),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2144,(R Z7500 u64 64),Z2144,Z2144⟩,Z3422,Z4968⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5426 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,Z6546,Z1158,Z1158⟩,(R (R (R Z2456 u40 40) u46 46) u64 64),Z3739⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5817 u103 103),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1456,Z6839,Z1456,Z1456⟩,(R u49 Z2682 49),(R Z4103 u112 112)⟩,⟨⟨Z579,Z6096,Z579,Z579⟩,⟨Z1737,(R (R Z7408 u16 16) u80 80),Z1737,Z1737⟩,(R u60 Z3066 60),Z4532⟩,⟨⟨Z990,(R (R Z6334 u16 16) u80 80),Z990,Z990⟩,⟨Z2184,(R (R Z7577 u64 64) u88 88),Z2184,Z2184⟩,Z3467,(R (R Z5024 u102 102) u112 112)⟩⟩,⟨⟨⟨Z87,(R Z5494 u112 112),Z87,Z87⟩,⟨Z1212,Z6586,Z1212,Z1212⟩,(R u113 Z2518 113),Z3810⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z5976,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u93 Z1495 93),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u63 Z2807 63),Z4248⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6156,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1817 u103 103),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3195,(R Z4616 u102 102)⟩,⟨⟨Z1006,Z6394,Z1006,Z1006⟩,⟨Z2238,(R Z7667 u88 88),Z2238,Z2238⟩,Z3538,Z5215⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5567 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1327 26),Z6664,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u113 Z2554 113),Z3864⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z6014,(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨(R u93 Z1581 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2893,Z4325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6212,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1949 u46 46),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3323,(R Z4927 u100 100)⟩,⟨⟨(R Z1037 u88 88),Z6440,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z7753 u64 64),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3615,(R Z5270 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5329,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z6498,Z1138,Z1138⟩,Z2382,Z3703⟩,⟨⟨(R u1 Z201 1),(R (R Z5755 u100 100) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1425 26),(R Z6794 u88 88),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u113 Z2612 113),Z4062⟩,⟨⟨(R u91 Z548 91),Z6066,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7275,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2999,Z4398⟩,⟨⟨(R Z958 u27 27),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z2151,(R Z7507 u88 88),Z2151,Z2151⟩,Z3439,(R Z4974 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5459 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,Z6554,Z1186,Z1186⟩,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z3759⟩,⟨⟨Z317,Z5841,Z317,Z317⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z6849,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,Z2734,Z4194⟩,⟨⟨(R Z591 u16 16),Z6114,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7413 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R u60 Z3074 60) u64 64),(R Z4536 u112 112)⟩,⟨⟨Z994,(R (R (R Z6346 u16 16) u64 64) u80 80),Z994,Z994⟩,⟨Z2188,(R Z7617 u64 64),Z2188,Z2188⟩,Z3495,(R Z5034 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5533 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 (R u26 Z1260 26) 29),Z6594,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,(R u49 Z2523 49),Z3817⟩,⟨⟨(R u1 Z415 1),(R Z5984 u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1499 93),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2839 u103 103) u127 127),Z4270⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z6178,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1826,(R (R Z7439 u16 16) u80 80),Z1826,Z1826⟩,Z3209,(R Z4642 u103 103)⟩,⟨⟨Z1011,Z6410,Z1011,Z1011⟩,⟨Z2242,(R (R Z7686 u64 64) u88 88),Z2242,Z2242⟩,Z3547,(R Z5225 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5710 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1388 91),Z6676,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u113 Z2558 113),Z3874⟩,⟨⟨(R Z507 u78 78),(R Z6028 u64 64),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1593 93),(R Z7127 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2921 113),(R Z4332 u100 100)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6224,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1999 u40 40),(R (R Z7475 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3333,(R Z4932 u112 112)⟩,⟨⟨Z1042,(R Z6454 u88 88),Z1042,Z1042⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z7765 u64 64),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3620,(R (R Z5277 u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5375 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),Z6520,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2386 45),Z3708⟩,⟨⟨Z247,(R (R Z5769 u100 100) u112 112),Z247,Z247⟩,⟨(R u60 (R u26 Z1429 26) 60),Z6815,(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,(R u113 Z2616 113),Z4068⟩,⟨⟨(R u91 Z557 91),Z6080,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7343,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u91 Z3045 91),(R Z4404 u112 112)⟩,⟨⟨(R u91 Z967 91),(R (R Z6312 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2162 u46 46),Z7516,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3455,Z5006⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5473 u102 102) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),(R Z6566 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u113 Z2508 113),Z3764⟩,⟨⟨(R u72 Z328 72),Z5956,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1487 93),Z6863,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2753,Z4212⟩,⟨⟨Z605,Z6130,Z605,Z605⟩,⟨Z1782,(R (R Z7420 u16 16) u80 80),Z1782,Z1782⟩,(R u109 (R u93 Z3141 93) 109),(R Z4561 u100 100)⟩,⟨⟨Z998,Z6358,Z998,Z998⟩,⟨Z2209,(R Z7633 u88 88),Z2209,Z2209⟩,Z3505,Z5045⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5537 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),Z6640,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2528 49),Z3823⟩,⟨⟨Z455,Z5992,Z455,Z455⟩,⟨Z1553,Z6956,Z1553,Z1553⟩,(R u120 Z2871 120),(R Z4280 u102 102)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z6190,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1833,(R (R Z7447 u16 16) u80 80),Z1833,Z1833⟩,(R u63 (R Z3237 u61 61) 63),Z4666⟩,⟨⟨Z1023,Z6424,Z1023,Z1023⟩,⟨(R u60 Z2252 60),(R Z7704 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3564,(R Z5258 u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5718 u102 102),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1394 91),Z6696,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u49 Z2577 49),Z3878⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z6038,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u60 Z2958 60),(R Z4338 u103 103)⟩,⟨⟨Z883,Z6252,Z883,Z883⟩,⟨(R u45 Z2095 45),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3351,(R Z4943 u102 102)⟩,⟨⟨(R u93 Z1082 93),(R Z6468 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2316 109),Z7785,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3639,(R (R Z5287 u103 103) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5298 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1107,(R Z6478 u88 88),Z1107,Z1107⟩,⟨(R u109 Z2321 109),Z7818,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3651⟩,⟨⟨(R u72 Z173 72),(R (R Z5727 u103 103) u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1408 91),(R (R Z6780 u16 16) u80 80),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u49 Z2588 49),Z3883⟩,⟨⟨(R Z537 u27 27),Z6048,(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R Z1654 u88 88),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2989,(R Z4350 u112 112)⟩,⟨⟨(R Z930 u90 90),Z6278,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z2116 109),Z7495,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3375,Z4960⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5403 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1152,Z6536,Z1152,Z1152⟩,(R u45 Z2397 45),Z3733⟩,⟨⟨(R Z270 u8 8),(R (R Z5797 u102 102) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u91 Z1444 91),(R Z6826 u88 88),(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u120 Z2661 120),(R Z4086 u102 102)⟩,⟨⟨Z568,Z6090,Z568,Z568⟩,⟨Z1725,(R (R Z7402 u16 16) u80 80),Z1725,Z1725⟩,(R u60 Z3060 60),(R Z4521 u103 103)⟩,⟨⟨(R u91 Z980 91),(R (R Z6328 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2178,(R Z7567 u88 88),Z2178,Z2178⟩,Z3463,(R (R Z5021 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1202,Z6580,Z1202,Z1202⟩,(R u113 Z2514 113),Z3794⟩,⟨⟨(R Z352 u103 103),(R (R Z5970 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1492 93),(R Z6880 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u120 Z2775 120),(R Z4234 u112 112)⟩,⟨⟨(R Z613 u80 80),Z6148,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),(R (R Z4602 u102 102) u112 112)⟩,⟨⟨Z1003,Z6382,Z1003,Z1003⟩,⟨Z2225,(R (R Z7651 u64 64) u88 88),Z2225,Z2225⟩,Z3528,Z5211⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5554 u102 102) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1321 26),Z6656,(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u113 Z2550 113),Z3859⟩,⟨⟨(R u14 Z472 14),Z6008,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u120 (R u104 Z2880 104) 120),Z4308⟩,⟨⟨(R Z772 u80 80),Z6206,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1943,(R (R Z7455 u16 16) u80 80),Z1943,Z1943⟩,Z3319,Z4922⟩,⟨⟨Z1031,Z6434,Z1031,Z1031⟩,⟨(R u60 Z2261 60),Z7739,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3591,Z5266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5318 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1116 u30 30),(R (R Z6492 u64 64) u88 88),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u109 Z2326 109),(R Z7829 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3680⟩,⟨⟨(R u72 Z184 72),(R Z5738 u112 112),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1412 91),(R (R Z6784 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u113 Z2603 113),Z4054⟩,⟨⟨(R u91 Z544 91),Z6058,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7227 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R (R Z2996 u90 90) u124 124),Z4378⟩,⟨⟨(R Z934 u90 90),(R (R Z6296 u16 16) u80 80),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2145,(R Z7501 u88 88),Z2145,Z2145⟩,Z3424,(R Z4969 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5455 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1164,Z6548,Z1164,Z1164⟩,(R (R (R Z2457 u16 16) u40 40) u46 46),Z3741⟩,⟨⟨Z300,(R (R Z5823 u103 103) u112 112),Z300,Z300⟩,⟨(R (R Z1465 u90 90) u124 124),Z6841,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2708 113),(R Z4104 u112 112)⟩,⟨⟨Z580,(R Z6098 u64 64),Z580,Z580⟩,⟨Z1758,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1758,Z1758⟩,(R u60 Z3067 60),(R Z4533 u112 112)⟩,⟨⟨Z991,(R (R Z6336 u16 16) u80 80),Z991,Z991⟩,⟨Z2185,Z7582,Z2185,Z2185⟩,Z3488,(R Z5027 u102 102)⟩⟩,⟨⟨⟨Z88,Z5497,Z88,Z88⟩,⟨(R Z1223 u56 56),Z6588,(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u113 Z2519 113),Z3811⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z5978,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u93 Z1496 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2810 u56 56),Z4254⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6158,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1820,(R (R Z7434 u16 16) u80 80),Z1820,Z1820⟩,Z3206,(R Z4628 u103 103)⟩,⟨⟨Z1007,(R Z6402 u88 88),Z1007,Z1007⟩,⟨Z2239,(R (R Z7672 u64 64) u88 88),Z2239,Z2239⟩,Z3540,(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5572 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u26 Z1329 26) u30 30),Z6668,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨Z489,Z6016,Z489,Z489⟩,⟨(R u93 Z1582 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2895 49),Z4326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6216,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1993,(R (R Z7468 u16 16) u80 80),Z1993,Z1993⟩,Z3325,(R Z4928 u102 102)⟩,⟨⟨(R Z1038 u88 88),Z6444,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2291 u112 112) u124 124),Z7757,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3617,(R Z5271 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5330 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z6500,Z1140,Z1140⟩,(R u45 Z2383 45),Z3704⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z6803,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,(R u113 Z2613 113),Z4064⟩,⟨⟨(R u91 Z550 91),Z6074,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7291 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 (R u60 Z3000 60) 63),Z4400⟩,⟨⟨Z959,(R (R (R Z6304 u16 16) u80 80) u88 88),Z959,Z959⟩,⟨Z2152,(R Z7509 u88 88),Z2152,Z2152⟩,Z3451,Z4977⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5464 u100 100) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,Z6556,Z1190,Z1190⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨Z318,(R Z5845 u112 112),Z318,Z318⟩,⟨(R u93 Z1484 93),Z6850,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2742,Z4196⟩,⟨⟨Z599,Z6118,Z599,Z599⟩,⟨(R Z1762 u100 100),(R (R Z7414 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R u60 Z3075 60) u64 64),Z4546⟩,⟨⟨Z995,(R (R (R Z6348 u16 16) u64 64) u80 80),Z995,Z995⟩,⟨Z2189,(R Z7622 u64 64),Z2189,Z2189⟩,Z3498,Z5036⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5534 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 (R u26 Z1261 26) 29),Z6596,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,(R u49 Z2524 49),Z3818⟩,⟨⟨(R u1 Z421 1),Z5986,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1528 93),(R Z6947 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u120 Z2867 120),Z4272⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z6182,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1827,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1827,Z1827⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4644 u103 103)⟩,⟨⟨Z1017,Z6412,Z1017,Z1017⟩,⟨(R u60 Z2245 60),Z7691,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3550,Z5228⟩⟩,⟨⟨⟨Z141,(R Z5711 u100 100),Z141,Z141⟩,⟨(R u91 Z1389 91),Z6680,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2574,Z3875⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z6030,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1606,Z7152,Z1606,Z1606⟩,(R u113 Z2933 113),(R Z4333 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6232 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2001 u40 40),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3335,Z4935⟩,⟨⟨(R u29 Z1044 29),(R Z6456 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z7767 u64 64),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3632,(R Z5278 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5380 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u88 88),Z6524,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 Z2393 45),Z3710⟩,⟨⟨(R u14 Z256 14),(R Z5772 u100 100),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1430,(R Z6817 u64 64),Z1430,Z1430⟩,(R u113 Z2617 113),Z4077⟩,⟨⟨(R u91 Z558 91),Z6082,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7398 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3046 u124 124) u127 127),Z4414⟩,⟨⟨Z969,(R (R Z6314 u16 16) u80 80),Z969,Z969⟩,⟨Z2165,Z7546,Z2165,Z2165⟩,Z3456,(R Z5007 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5474 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z6568 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u113 Z2509 113),Z3765⟩,⟨⟨(R u72 Z329 72),Z5960,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1488 93),(R Z6868 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2754,(R Z4216 u100 100)⟩,⟨⟨Z606,Z6134,Z606,Z606⟩,⟨Z1783,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1783,Z1783⟩,(R u109 (R u93 Z3150 93) 109),(R Z4564 u100 100)⟩,⟨⟨Z999,Z6362,Z999,Z999⟩,⟨Z2210,(R Z7637 u88 88),Z2210,Z2210⟩,Z3506,(R Z5049 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5540,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1310 26),Z6644,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u49 Z2529 49),Z3825⟩,⟨⟨Z459,Z5994,Z459,Z459⟩,⟨(R u29 Z1555 29),(R Z6958 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 (R u104 Z2872 104) 120),(R Z4282 u103 103)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6192,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1834,(R (R Z7449 u16 16) u80 80),Z1834,Z1834⟩,(R u120 Z3305 120),(R Z4675 u112 112)⟩,⟨⟨Z1024,Z6426,Z1024,Z1024⟩,⟨(R u60 Z2254 60),Z7712,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3566,(R Z5259 u102 102)⟩⟩,⟨⟨⟨Z165,(R Z5719 u102 102),Z165,Z165⟩,⟨(R u91 Z1395 91),(R Z6700 u64 64),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u49 Z2578 49),Z3879⟩,⟨⟨Z512,Z6040,Z512,Z512⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z7191 u16 16) u80 80),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u60 (R u26 Z2959 26) 60),(R Z4340 u103 103)⟩,⟨⟨(R u26 Z894 26),Z6254,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u45 Z2096 45),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3352,(R Z4947 u112 112)⟩,⟨⟨(R u93 Z1083 93),(R Z6470 u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2317 109),(R Z7786 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3642,(R Z5290 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5305 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z6482 u88 88),Z1108,Z1108⟩,⟨(R u109 Z2323 109),Z7819,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3671⟩,⟨⟨(R u72 Z178 72),(R Z5730 u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u91 Z1409 91),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u49 Z2589 49),Z3884⟩,⟨⟨Z539,Z6050,Z539,Z539⟩,⟨(R Z1655 u80 80),(R Z7203 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2993 u124 124),(R Z4352 u112 112)⟩,⟨⟨(R Z931 u90 90),Z6280,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z2122 109),Z7497,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3378,(R Z4961 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5410 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,Z6542,Z1154,Z1154⟩,(R u63 (R u45 Z2398 45) 63),Z3735⟩,⟨⟨(R u72 Z276 72),(R (R Z5802 u102 102) u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u91 Z1445 91),(R (R Z6828 u64 64) u88 88),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u120 Z2667 120),(R Z4088 u102 102)⟩,⟨⟨Z569,Z6092,Z569,Z569⟩,⟨Z1735,(R (R Z7405 u16 16) u80 80),Z1735,Z1735⟩,(R u60 Z3061 60),(R Z4524 u103 103)⟩,⟨⟨Z985,(R (R Z6330 u16 16) u80 80),Z985,Z985⟩,⟨Z2182,(R Z7572 u88 88),Z2182,Z2182⟩,Z3464,(R Z5022 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5489 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,Z6582,Z1203,Z1203⟩,(R u113 Z2515 113),Z3799⟩,⟨⟨(R u72 Z380 72),(R (R Z5972 u16 16) u80 80),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1493 93),(R Z6882 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2785 u102 102),(R Z4235 u112 112)⟩,⟨⟨(R Z614 u80 80),Z6150,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R Z4604 u102 102) u112 112)⟩,⟨⟨Z1004,Z6384,Z1004,Z1004⟩,⟨Z2235,(R Z7654 u88 88),Z2235,Z2235⟩,Z3531,(R Z5213 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5561 u103 103) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1322 26),Z6658,(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u113 Z2551 113),Z3860⟩,⟨⟨(R u26 Z475 26),Z6010,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7072 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u120 (R u104 Z2883 104) 120),Z4314⟩,⟨⟨(R Z773 u80 80),Z6208,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z7458 u16 16) u80 80),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3320,Z4923⟩,⟨⟨Z1035,Z6436,Z1035,Z1035⟩,⟨(R u60 Z2262 60),(R Z7740 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3613,(R (R Z5268 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5319 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1120 u30 30),Z6494,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨(R u109 Z2328 109),(R Z7831 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3684⟩,⟨⟨(R Z191 u100 100),(R Z5745 u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1413,(R (R Z6787 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2604 113),Z4058⟩,⟨⟨Z545,Z6060,Z545,Z545⟩,⟨Z1659,(R Z7235 u88 88),Z1659,Z1659⟩,(R Z2997 u90 90),(R Z4384 u100 100)⟩,⟨⟨Z936,(R (R Z6298 u16 16) u80 80),Z936,Z936⟩,⟨Z2146,(R Z7505 u88 88),Z2146,Z2146⟩,Z3427,(R Z4970 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5456 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z6550,Z1167,Z1167⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3756⟩,⟨⟨Z314,(R (R Z5830 u103 103) u112 112),Z314,Z314⟩,⟨(R u29 Z1473 29),Z6842,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2720 113),Z4114⟩,⟨⟨Z585,Z6106,Z585,Z585⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u60 Z3068 60),(R Z4534 u112 112)⟩,⟨⟨Z992,(R (R Z6340 u16 16) u80 80),Z992,Z992⟩,⟨Z2186,(R Z7587 u64 64),Z2186,Z2186⟩,Z3489,(R Z5030 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5501 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6590,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u113 Z2521 113),Z3813⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5980,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1497 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u120 Z2817 120),Z4256⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6166 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,(R (R Z7435 u16 16) u80 80),Z1821,Z1821⟩,Z3207,(R (R Z4631 u103 103) u112 112)⟩,⟨⟨Z1008,(R Z6404 u88 88),Z1008,Z1008⟩,⟨Z2240,(R (R Z7677 u64 64) u88 88),Z2240,Z2240⟩,Z3545,Z5220⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5579 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z6672 u64 64),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨Z500,Z6020,Z500,Z500⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z7106 u64 64),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u49 Z2901 49),Z4328⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6218,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1996,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1996,Z1996⟩,Z3327,(R Z4929 u103 103)⟩,⟨⟨(R Z1040 u88 88),(R Z6448 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7758 u64 64),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3618,(R (R Z5272 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5335 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),Z6508,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2384 45),Z3706⟩,⟨⟨(R u65 Z232 65),(R (R Z5759 u100 100) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1427 26),(R Z6805 u64 64),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u113 Z2614 113),Z4065⟩,⟨⟨(R u91 Z554 91),Z6076,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7296 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 (R u60 Z3004 60) 63),(R Z4402 u112 112)⟩,⟨⟨(R Z960 u27 27),(R (R Z6308 u16 16) u80 80),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2156,(R Z7510 u88 88),Z2156,Z2156⟩,Z3452,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5468 u100 100) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z6560,Z1193,Z1193⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨Z320,(R Z5855 u112 112),Z320,Z320⟩,⟨(R u93 Z1485 93),Z6854,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2744,Z4198⟩,⟨⟨Z600,Z6120,Z600,Z600⟩,⟨Z1765,(R (R Z7417 u16 16) u80 80),Z1765,Z1765⟩,(R (R u60 Z3077 60) u64 64),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z996,Z6350,Z996,Z996⟩,⟨Z2198,(R Z7629 u64 64),Z2198,Z2198⟩,Z3500,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5535,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z6600 u64 64),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u49 Z2525 49),Z3820⟩,⟨⟨(R u65 Z434 65),Z5988,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1530 93),Z6953,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u120 Z2868 120),(R Z4276 u100 100)⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z6184,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨Z1828,(R (R Z7444 u16 16) u80 80),Z1828,Z1828⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4652⟩,⟨⟨Z1018,Z6414,Z1018,Z1018⟩,⟨(R u60 Z2248 60),(R Z7696 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3551,(R Z5230 u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z5712 u100 100) u112 112),Z161,Z161⟩,⟨(R u91 Z1390 91),(R Z6688 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2575,Z3876⟩,⟨⟨(R Z509 u90 90),Z6034,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z7169 u64 64),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,Z2942,(R Z4334 u102 102)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6236 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2083,(R (R Z7480 u16 16) u80 80),Z2083,Z2083⟩,Z3337,Z4937⟩,⟨⟨(R u93 Z1070 93),(R Z6458 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2313 109),Z7776,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3633,(R (R Z5280 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5385 u102 102) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),Z6528,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u63 (R u45 Z2394 45) 63),Z3713⟩,⟨⟨(R u14 Z264 14),(R (R Z5774 u100 100) u112 112),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u60 Z1431 60),(R Z6819 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2628,Z4078⟩,⟨⟨Z560,Z6084,Z560,Z560⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z3054 60),Z4416⟩,⟨⟨(R u91 Z970 91),(R (R Z6316 u16 16) u80 80),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2174,(R Z7551 u64 64),Z2174,Z2174⟩,Z3458,Z5010⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5475 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z6574,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u113 Z2510 113),Z3773⟩,⟨⟨(R u72 Z331 72),Z5962,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1489 93),Z6871,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2757 u56 56),(R Z4220 u102 102)⟩,⟨⟨Z607,Z6142,Z607,Z607⟩,⟨Z1788,(R (R (R Z7424 u16 16) u80 80) u88 88),Z1788,Z1788⟩,(R u109 (R u93 Z3151 93) 109),(R Z4568 u100 100)⟩,⟨⟨Z1000,Z6366,Z1000,Z1000⟩,⟨Z2221,(R (R Z7642 u64 64) u88 88),Z2221,Z2221⟩,Z3508,Z5201⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5542 u100 100) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 Z1315 26),Z6648,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u49 Z2530 49),Z3830⟩,⟨⟨(R u14 Z460 14),Z5996,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u29 Z1556 29),(R Z6976 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u120 (R u104 Z2874 104) 120),(R Z4295 u112 112)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z6194,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1838,(R (R Z7450 u16 16) u80 80),Z1838,Z1838⟩,(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z4702 u112 112)⟩,⟨⟨Z1025,Z6428,Z1025,Z1025⟩,⟨(R u60 Z2256 60),(R Z7722 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3569,(R Z5260 u103 103)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5720 u102 102) u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1396 91),Z6704,(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R u49 Z2579 49),Z3880⟩,⟨⟨Z519,(R (R Z6042 u16 16) u80 80),Z519,Z519⟩,⟨Z1639,(R (R Z7192 u16 16) u80 80),Z1639,Z1639⟩,(R u60 (R u26 Z2962 26) 60),Z4341⟩,⟨⟨Z906,Z6256,Z906,Z906⟩,⟨Z2107,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2107,Z2107⟩,Z3353,Z4952⟩,⟨⟨Z1091,(R Z6472 u88 88),Z1091,Z1091⟩,⟨(R u109 Z2318 109),(R Z7793 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3644,Z5292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19226 ok19226)
