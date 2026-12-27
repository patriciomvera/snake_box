import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s32954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 130857453863016) (lf 57349)) (node (lf 95119098552453) (lf 8265006115321614434320) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 8265105207707556298792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789159081) (lf 16846323828) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 92918464454791) (lf 711654507528044572) (lf 9076897081329353392216) (lf 92918464454791)) (node (lf 11745468587) (lf 98959670804504) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1080959575597416494) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 140750642962500) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671480967) (lf 900815593925050414) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835160998084624) (lf 7379481341585722294300) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 5973385241) (lf 1008916274136907848) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 8560172030501967134728) (lf 3227907) (lf 3227907))) (node (node (lf 117657878806662) (lf 5829873768000938803216) (lf 117657878806662) (lf 117657878806662)) (node (lf 3825541145) (lf 8264952079822667284510) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 10403037198) (lf 876647) (lf 876647)) (node (lf 3522875) (lf 9076680871163843870740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 79169333690384) (lf 8781397866791225835556) (lf 872488965)) (node (lf 96218610196615) (lf 783712100156669976) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 8855247897879028072492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194605) (lf 1130533259848810532) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 1008895937198424092) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 105558753935384) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583899665) (lf 8265042163909842763828) (lf 7583899665) (lf 7583899665)) (node (lf 974963) (lf 1099009161364930670) (lf 974963) (lf 974963))) (node (node (lf 79724123619464) (lf 10939433014) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 7379562406379015110684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 16845438984) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 91268860657676) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 7084261372214724771856) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 8265042151815214858270) (lf 1548459) (lf 1548459)) (node (lf 7852597349) (lf 1107970730014720014) (lf 7852597349) (lf 7852597349)) (node (lf 3227987) (lf 9076545764274534137878) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13221601413) (lf 1008895936393117712) (lf 9002839861568947552294) (lf 13221601413)) (node (lf 31338833174537) (lf 900806791724777496) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973286981) (lf 8855337969871575646252) (lf 5973286981) (lf 5973286981)) (node (lf 13503521126143666995246) (lf 1130531060959739942) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293049483) (lf 89620801486878) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 1008923970718318616) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400632852) (lf 109956263641142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986683961) (lf 81372987424776) (lf 7986683961) (lf 7986683961))) (node (node (lf 15944596496403) (lf 1080969474624847936) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 8265105201110486532124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794717) (lf 1098963530357309448) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 82472901722126) (lf 3490077) (lf 3490077))) (node (node (lf 846763051944411276) (lf 6641602564839673528336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 774711499985092648) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 140747891441684) (lf 16443547845) (lf 16443547845)) (node (lf 3539291) (lf 135250937036836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134610055) (lf 105557411520536) (lf 9003056044246666379320) (lf 10134610055)) (node (lf 101716168335497) (lf 810742494416699416) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 963865983540707374) (lf 128107668906181) (lf 128107668906181)) (node (lf 925805) (lf 1071957876786708536) (lf 925805) (lf 925805))) (node (node (lf 9961448974183116652550) (lf 94568939175980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583686697) (lf 7084306414808068325404) (lf 7583686697) (lf 7583686697)) (node (lf 16577650839) (lf 900825484228100160) (lf 16577650839) (lf 16577650839)) (node (lf 7986864191) (lf 7969732104954111623176) (lf 7986864191) (lf 7986864191))) (node (node (lf 98966516703364) (lf 131948912214083) (lf 98966516703364) (lf 98966516703364)) (node (lf 3825655861) (lf 7379472335485979164702) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 882790748511567884) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 1153052356020912142) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 7084360451406527102992) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 900812289283113000) (lf 4362592311) (lf 4362592311)) (node (lf 16040911015) (lf 16845668388) (lf 16040911015) (lf 16040911015)) (node (lf 3342697) (lf 134152767569976) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 130857722298476) (lf 1106053)) (node (lf 125906229502117) (lf 8265042144118633463824) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 7379481350381815316524) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1049465172316979368) (lf 2097403) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110512261111941) (lf 783712101566103580) (lf 1153055660864077932) (lf 110512261111941)) (node (lf 15772016811) (lf 98961684070424) (lf 15772016811) (lf 15772016811)) (node (lf 16040681615) (lf 900818886352879668) (lf 16040681615) (lf 16040681615)) (node (lf 7852679253) (lf 1071975468972752984) (lf 7852679253) (lf 7852679253))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 5973286937) (lf 123151745450060) (lf 5973286937) (lf 5973286937)) (node (lf 3416479) (lf 8560262102494514708488) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346069) (lf 6641530507245635469328) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416614568) (lf 86866519310366) (lf 12416614568) (lf 12416614568)) (node (lf 1925349) (lf 828747553117241358) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 8781713109969049321492) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 774708755769425936) (lf 7969822192339821985828) (lf 1409392645)) (node (lf 1035923583082487970) (lf 900805692213133336) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 13423386756) (lf 963864884029079596) (lf 13423386756) (lf 13423386756)) (node (lf 132507057823917) (lf 1130537657895387172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 756694358199435294) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 109956263641112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473472743178256) (lf 1008905279020564532) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7986667575) (lf 1130538762775740532) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948680) (lf 123151745310774) (lf 9731948680) (lf 9731948680)) (node (lf 101716973740181) (lf 8265006121918684200988) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827027) (lf 1130494775062216712) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 127552744914956) (lf 3244303) (lf 3244303))) (node (node (lf 1286299) (lf 8264852992934283558928) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 1008893184392658974) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 738675560972320788) (lf 7315693637) (lf 7315693637)) (node (lf 3424597) (lf 8707908120375079010326) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 89620666875928) (lf 1153052357631524902) (lf 7231862348606289805445)) (node (lf 2751766537) (lf 1008893184392282136) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 1080958476085723180) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194287) (lf 1130534359494672422) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049477) (lf 963857187447791646) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 6641539521041959993372) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1080973869248479286) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 91268592222216) (lf 7047159865) (lf 7047159865))) (node (node (lf 46732801155093) (lf 109956800512067) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258023) (lf 6420223629252828135454) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 140747891343368) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 91268994875406) (lf 3440927) (lf 3440927))) (node (node (lf 8117414155484147122316) (lf 774698305845559312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 7084333443002902364200) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 1130493676490096662) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 118758396592166) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 109955995164696) (lf 9076897063737167347768) (lf 1237127)) (node (lf 128105521160357) (lf 94563100622872) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296242312) (lf 864786791067549742) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 141303419363561) (lf 972885282054144068) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387275) (lf 900814488306475052) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362444841) (lf 8264898035527627112476) (lf 4362444841) (lf 4362444841)) (node (lf 48934106603593) (lf 1008911876090331200) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014103650366) (lf 6789149491433807593480) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 17044108140551) (lf 756683904919994384) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339772715033) (lf 8264916051025648255006) (lf 31339772715033) (lf 31339772715033)) (node (lf 14967038111) (lf 1044920335097200652) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 101165002326036) (lf 3211569) (lf 3211569))) (node (node (lf 1351843) (lf 8264952072126085890064) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 864783493069537320) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 16845832248) (lf 1908841) (lf 1908841)) (node (lf 3309933) (lf 127556503011396) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 135255903092846) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1080943082922934288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441906360) (lf 8855220876281263800364) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040960235) (lf 1130504672546062372) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454313395251101828) (lf 864780749122306076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3020251149) (lf 109955995058200) (lf 3020251149) (lf 3020251149)) (node (lf 6510190665) (lf 1080962874132054068) (lf 6510190665) (lf 6510190665)) (node (lf 7852433461) (lf 140751985139800) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140973577) (lf 98966985867316) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 8855247889082935050268) (lf 1482805) (lf 1482805)) (node (lf 15034163400) (lf 1080981565829988436) (lf 15034163400) (lf 15034163400)) (node (lf 3383707) (lf 9076842994153359736840) (lf 3383707) (lf 3383707))) (node (node (lf 31337759285257) (lf 702640711807500304) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 1080950779504148510) (lf 499763) (lf 499763)) (node (lf 1990887) (lf 1130522263255973902) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 91269531746326) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 8560262117887677497380) (lf 4630683653)) (node (lf 1384489) (lf 1008892084880637976) (lf 1384489) (lf 1384489)) (node (lf 1761481) (lf 864785691555921964) (lf 1761481) (lf 1761481)) (node (lf 131957302050988) (lf 140754334023716) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 42334217707533) (lf 810737553727979550) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 1080973869248479256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 8855401024664405458996) (lf 16309182611) (lf 16309182611)) (node (lf 16577872086) (lf 140753998405750) (lf 16577872086) (lf 16577872086))) (node (node (lf 10134659219) (lf 105564055633984) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 8265042150715703230492) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 1130511267736879112) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 17181016076) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 6641584550441164013584) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 1080950779504394270) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 828747553519894548) (lf 6778560549) (lf 6778560549)) (node (lf 3359063) (lf 1153056754604359702) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 92369915805720) (lf 8560172056890246201400) (lf 2617319431)) (node (lf 57727112224777) (lf 92362600939544) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 8855401020266358947884) (lf 7047028745) (lf 7047028745)) (node (lf 62129856946281) (lf 1130538757541249062) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774704907479523466) (lf 783718705078321192) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 711654508132024348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 131948912148534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693417238545760312) (lf 127552476479496) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 83418980840614172431630340) (lf 10939433036) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 756691603917439006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304989) (lf 698140415009931276) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 130851414065166) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399830) (lf 8855211853688846254096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499741) (lf 7895990182247599030312) (lf 499741) (lf 499741)) (node (lf 7449927719) (lf 1130533258909286422) (lf 7449927719) (lf 7449927719)) (node (lf 3162467) (lf 134151559610406) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40133852274697) (lf 5637693464) (lf 8781623064364780814404) (lf 40133852274697)) (node (lf 1044936279962468516) (lf 1080958476085461016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663115) (lf 900815588623450158) (lf 1663115) (lf 1663115)) (node (lf 140753663541484) (lf 1062957274601717828) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 1008900880973979692) (lf 9731956871) (lf 9731956871)) (node (lf 7583834157) (lf 7084324429206577840156) (lf 7583834157) (lf 7583834157)) (node (lf 53332287348761) (lf 1080969471202066496) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248944320) (lf 1153012773199069192) (lf 17248944320) (lf 17248944320))) (node (node (lf 30238650327059) (lf 79168461275152) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 783713201681711134) (lf 35737953542169) (lf 35737953542169)) (node (lf 141302345490649) (lf 1071941932861472780) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 130851816718356) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 79169937915920) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 8855337967672552390696) (lf 516143) (lf 516143)) (node (lf 7047028777) (lf 14496235547) (lf 7047028777) (lf 7047028777)) (node (lf 3342703) (lf 17181474884) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 17181884534) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 8855446040869469945872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 810742496027377708) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1130522264732368932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 85767007789084) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 123151745204248) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510190609) (lf 7896071253637961613364) (lf 6510190609) (lf 6510190609)) (node (lf 134706416615604) (lf 1130537662458789992) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1140957193) (lf 1080962877555081268) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864357) (lf 85767544553500) (lf 64325255864357) (lf 64325255864357)) (node (lf 778267) (lf 1130480481410842632) (lf 778267) (lf 778267)) (node (lf 3293449) (lf 5534689831825006821388) (lf 3293449) (lf 3293449))) (node (node (lf 10330428896601853558792) (lf 6346391609265000529936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417835) (lf 7896071241543333707806) (lf 417835) (lf 417835)) (node (lf 1990819) (lf 1071941932995690510) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 130851950936086) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 89619861962768) (lf 1153055656032239652) (lf 11074084997)) (node (lf 57727112241189) (lf 783713199668314136) (lf 57727112241189) (lf 57727112241189)) (node (lf 1892567) (lf 8855301941074556616748) (lf 1892567) (lf 1892567)) (node (lf 7584211051) (lf 1130511269750145062) (lf 7584211051) (lf 7584211051))) (node (node (lf 80999653353768227677749252) (lf 864780749256523806) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 131948912148504) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 105558753935414) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913369) (lf 6789032397843495747592) (lf 7986913369) (lf 7986913369))) (node (node (lf 14161207443) (lf 963875884313002048) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1080949679992700956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 1130531058946473992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375389) (lf 7969822179145682452492) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020038606860) (lf 756683907336044560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 6641602578033813061672) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445)) (node (lf 3359067) (lf 118758262374436) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 95668450738200) (lf 1153029269094957112) (lf 9597689991)) (node (lf 57728185999369) (lf 92364614205464) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495625) (lf 864786790262161454) (lf 13490495625) (lf 13490495625)) (node (lf 7584211049) (lf 1130511270958104632) (lf 7584211049) (lf 7584211049))) (node (node (lf 25840603766799) (lf 92369916166184) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154485265) (lf 8855148809891132719132) (lf 3154485265) (lf 3154485265)) (node (lf 14967054551) (lf 1008923970718318646) (lf 14967054551) (lf 14967054551)) (node (lf 208914994790460) (lf 135249057988616) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 85771907383428) (lf 131948912148547) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 8855193846986918133790) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 1130493675819008012) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 9076545759876487626766) (lf 3162407) (lf 3162407))) (node (node (lf 999886538786652302) (lf 7379481334988652527632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 810740297540993064) (lf 12685058221) (lf 12685058221)) (node (lf 1908967) (lf 1130537656955863062) (lf 1908967) (lf 1908967)) (node (lf 3178857) (lf 118759604551736) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79791760605864921497911300) (lf 123151745310744) (lf 8707908156658962727000) (lf 79791760605864921497911300)) (node (lf 1044936279962452104) (lf 95663149137944) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6241755205) (lf 1008901980485681198) (lf 6241755205) (lf 6241755205)) (node (lf 16577896691) (lf 1098986071620747332) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911371) (lf 95668450803758) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583637521) (lf 7895981168451274506268) (lf 7583637521) (lf 7583637521)) (node (lf 6510288981) (lf 109956800544840) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 9002839845076273135624) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 79170474541072) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 810734797969588254) (lf 3825639449) (lf 3825639449)) (node (lf 140752589668568) (lf 1107970729880502284) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424567) (lf 8707601874500905631764) (lf 3424567) (lf 3424567))) (node (node (lf 88255274378863047984037892) (lf 1080943082922754064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 1080956277062467624) (lf 12819226783) (lf 12819226783)) (node (lf 128108608430249) (lf 15838961772) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408249) (lf 134154915053656) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 134155988795496) (lf 90119)) (node (lf 125905692598437) (lf 8855301925681393827856) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744825) (lf 8855401018067335692328) (lf 141300197744825) (lf 141300197744825)) (node (lf 1080992019110461640) (lf 16510050422) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110510650499207) (lf 756694358065217564) (lf 1153056759033544792) (lf 110510650499207)) (node (lf 11611234443) (lf 864790088797028376) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 8265105211006091182126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224480056519836713138) (lf 1044953871208480856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 95668450983982) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 1080973869248577608) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 8707745983091911983112) (lf 3260675) (lf 3260675))) (node (node (lf 117658348609670) (lf 6198808649475800924176) (lf 117658348609670) (lf 117658348609670)) (node (lf 106115288703145) (lf 8855247890182446678046) (lf 106115288703145) (lf 106115288703145)) (node (lf 843843) (lf 738675560569667598) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 9002983966861419020308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 702640711203520528) (lf 9002758795676143108132) (lf 1409359877)) (node (lf 127005338443943) (lf 810733698323546136) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 864785690750533676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315497005) (lf 1071946881670430756) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 1008892084880957468) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 963875879145439256) (lf 130304812884133) (lf 130304812884133)) (node (lf 7584096273) (lf 8855337974269622157364) (lf 7584096273) (lf 7584096273)) (node (lf 974951) (lf 1130537662861443182) (lf 974951) (lf 974951))) (node (node (lf 79724123619464) (lf 5637693494) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025196665124454420) (lf 864776895462899740) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810635) (lf 738675560167014408) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 101164465455116) (lf 3244301) (lf 3244301))) (node (node (lf 237595) (lf 7379409277394614468624) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 8855337962174994251806) (lf 1548443) (lf 1548443)) (node (lf 7047258181) (lf 698140415546802196) (lf 7047258181) (lf 7047258181)) (node (lf 3342675) (lf 7231952421693516349462) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074183301) (lf 1008885487811190800) (lf 7969876236634862157862) (lf 11074183301)) (node (lf 57728185999399) (lf 86866519113752) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047028805) (lf 94563637755948) (lf 7047028805) (lf 7047028805)) (node (lf 16175194347) (lf 1062940781927301158) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 86866519416862) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 1080981565829988376) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974708232082422267924) (lf 109956800512054) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852597337) (lf 8559955857719852957704) (lf 7852597337) (lf 7852597337))) (node (node (lf 29139004465171) (lf 109962102145096) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772698647) (lf 8855401011470265925660) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 1130537656016338952) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 6124994650483552600078) (lf 3522845) (lf 3522845))) (node (node (lf 990878240020267148) (lf 774698304369164304) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 8264916056523206393896) (lf 4362575901) (lf 4362575901)) (node (lf 16443547813) (lf 10403102742) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 17181212708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 105564055535640) (lf 9076843020541638803512) (lf 11208351879)) (node (lf 128105521160359) (lf 94561624227864) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 1008901980485500974) (lf 119310502109321) (lf 119310502109321)) (node (lf 925801) (lf 1130537659237564472) (lf 925801) (lf 925801))) (node (node (lf 9961448981879765196810) (lf 864785697394393132) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4362461201) (lf 7379454319987958022172) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571222) (lf 8265042170506912530496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 8560027915313891016712) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1237015) (lf 1008923970718318659) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 774706002426953758) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 1130511268005314572) (lf 1843423) (lf 1843423)) (node (lf 3244331) (lf 82473304375316) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 7379508356586416799760) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 963862685005824040) (lf 4362592303) (lf 4362592303)) (node (lf 2023655) (lf 11141341222) (lf 2023655) (lf 2023655)) (node (lf 3178861) (lf 135252279214136) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 134156257230956) (lf 1138821)) (node (lf 6641602578041397330052) (lf 8855337954478412857360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 783720898263105580) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1080992019110232232) (lf 747687708499165220) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110512261177481) (lf 810737553593761820) (lf 9076897093423981297774) (lf 110512261177481)) (node (lf 8633859947400709554314) (lf 1008905279020367896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1826959) (lf 98961147215924) (lf 1826959) (lf 1826959)) (node (lf 7852679221) (lf 1130534362850115672) (lf 7852679221) (lf 7852679221))) (node (node (lf 9346855575561) (lf 98966985687092) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 810733699934355484) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509769) (lf 131948912214092) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 8707836055084459556872) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301641) (lf 702640710331105296) (lf 31337759301641) (lf 31337759301641)) (node (lf 12886417576) (lf 86867056181278) (lf 12886417576) (lf 12886417576)) (node (lf 1990885) (lf 882790748645785614) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 9003074038853966594068) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 783715955024183312) (lf 8560118002699601379364) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 85767007469592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125357748953220) (lf 1008900880973873196) (lf 125357748953220) (lf 125357748953220)) (node (lf 131957302051044) (lf 1107975678689460260) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42333143932939) (lf 774708756708950046) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 109956800512024) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1080962874132234292) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 140753864188020) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731932296) (lf 131952334995510) (lf 9731932296) (lf 9731932296)) (node (lf 103916265447589) (lf 8855301932278463594524) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827019) (lf 828747552714588168) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 129751768203276) (lf 3277077) (lf 3277077))) (node (node (lf 1302683) (lf 8855148803294062952464) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 1080950779504328734) (lf 1564827) (lf 1564827)) (node (lf 7315693605) (lf 1130493676355878932) (lf 7315693605) (lf 7315693605)) (node (lf 3473749) (lf 1153049058022850582) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 85766403489816) (lf 9076897053841562697766) (lf 1105927)) (node (lf 7046766629) (lf 1080950779503951896) (lf 7046766629) (lf 7046766629)) (node (lf 57729259970569) (lf 963864884029325356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 1098969578946330662) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 1008893184392585246) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 711654506655629340) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254295) (lf 5637767222) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862825560) (lf 101164197019656) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 29139004465157) (lf 963880277192015939) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633258007) (lf 756691602441043998) (lf 65424633258007) (lf 65424633258007)) (node (lf 761933) (lf 698136016963354636) (lf 761933) (lf 761933)) (node (lf 3490079) (lf 101164599672846) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 774698306382430224) (lf 1302559) (lf 1302559)) (node (lf 499765) (lf 7379481348182792060968) (lf 499765) (lf 499765)) (node (lf 7449944167) (lf 747682760361295894) (lf 7449944167) (lf 7449944167)) (node (lf 3490145) (lf 127554489745446) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 5100560408) (lf 1153055657374416952) (lf 1368199)) (node (lf 128104447385737) (lf 94563637493784) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 864786791604420654) (lf 1663051) (lf 1663051)) (node (lf 141303419347177) (lf 1130522266879852612) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 94568939356204) (lf 9731956875) (lf 9731956875)) (node (lf 3020234769) (lf 6420241642551826022428) (lf 3020234769) (lf 3020234769)) (node (lf 5973401685) (lf 1080969471202000960) (lf 5973401685) (lf 5973401685)) (node (lf 1720439936224313406) (lf 7969741112153366380552) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 30238650343447) (lf 774698303697911824) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655849) (lf 783713200205316126) (lf 3825655849) (lf 3825655849)) (node (lf 1826975) (lf 1130531059214909452) (lf 1826975) (lf 1826975)) (node (lf 3244337) (lf 118757188632596) (lf 3244337) (lf 3244337))) (node (node (lf 1368227) (lf 8855247882485865283600) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 8265006128515753967656) (lf 4228309023) (lf 4228309023)) (node (lf 7584161895) (lf 13153894427) (lf 7584161895) (lf 7584161895)) (node (lf 3342701) (lf 129755526299716) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 17181818990) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1008885487811330064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 810742494550982700) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 882795697320525860) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 864776894858919964) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3020201997) (lf 5100716056) (lf 3020201997) (lf 3020201997)) (node (lf 7583932489) (lf 7379562419573154644020) (lf 7583932489) (lf 7583932489)) (node (lf 7852564533) (lf 1130533264412213352) (lf 7852564533) (lf 7852564533))) (node (node (lf 1140973577) (lf 98966985932852) (lf 1140973577) (lf 1140973577)) (node (lf 31339638579221) (lf 864776894657511452) (lf 31339638579221) (lf 31339638579221)) (node (lf 778333) (lf 1080987063388209236) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 1153049057083326472) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 702640712344371216) (lf 48929945329673) (lf 48929945329673)) (node (lf 499739) (lf 7379562407478526738462) (lf 499739) (lf 499739)) (node (lf 1892515) (lf 1044920335231418382) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 101165136543766) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 864770297789153296) (lf 8707836070477622345764) (lf 4630814725)) (node (lf 2751782949) (lf 1080949679992307736) (lf 2751782949) (lf 2751782949)) (node (lf 1892553) (lf 864785692092792876) (lf 1892553) (lf 1892553)) (node (lf 130307833233580) (lf 828753601303609382) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 24740957888517) (lf 810734798842003486) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763625100) (lf 5637767192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 133055269986450) (lf 8855446060660679245876) (lf 133055269986450) (lf 133055269986450)) (node (lf 135805928259798) (lf 5460866824533992112136) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12013707411) (lf 105558217089088) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 85767544733724) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 972862740790706184) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 7969732107153134878732) (lf 3408153) (lf 3408153))) (node (node (lf 10478020865789331144716) (lf 756683905859649552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 8855401012569777553438) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 1130504671472320532) (lf 15906709733) (lf 15906709733)) (node (lf 3408215) (lf 91270471270436) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1543626759) (lf 94560953065496) (lf 8707746009480191049784) (lf 1543626759)) (node (lf 3825541129) (lf 864783491727163416) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745161) (lf 8855446056262632734764) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211053) (lf 140748629696550) (lf 7584211053) (lf 7584211053))) (node (node (lf 774704907278172292) (lf 810740302842593320) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 711654508668895260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 117653516222518) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056435) (lf 129751499767816) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626131) (lf 5637767235) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 756691604454309918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034196124) (lf 10403020812) (lf 15034196124) (lf 15034196124)) (node (lf 3227941) (lf 135249460641806) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777399822) (lf 6641611572038928285712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 8264925063722461151272) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 1071941933532561430) (lf 7986798631) (lf 7986798631)) (node (lf 3228003) (lf 135251071254566) (lf 3228003) (lf 3228003)))) (node (node (node (lf 40134926082057) (lf 117653516083224) (lf 9076843027138708570180) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 95661135872024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 8265042160611307880494) (lf 15772246155) (lf 15772246155)) (node (lf 140753663541480) (lf 1130533261996294212) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96217938927759) (lf 1080958479508570156) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583670289) (lf 7379472334386467536924) (lf 7583670289) (lf 7583670289)) (node (lf 5973401673) (lf 8265105220901695832128) (lf 5973401673) (lf 5973401673)) (node (lf 17248813248) (lf 7231952413996934955016) (lf 17248813248) (lf 17248813248))) (node (node (lf 47832447049751) (lf 864770297587499024) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 783713202218582046) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474265) (lf 1130534357749841932) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 134150351650836) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 79170474786832) (lf 29140078370853) (lf 29140078370853)) (node (lf 516127) (lf 92364614500392) (lf 516127) (lf 516127)) (node (lf 108807456308923179341512744) (lf 16846094424) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3482023) (lf 127557845188696) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 6789149506826970382372) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 711654505045000216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 810742496564248620) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 1044925283906158628) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 89620667334684) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 131948911968280) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583932433) (lf 8265006135112823734324) (lf 7583932433) (lf 7583932433)) (node (lf 16443654324) (lf 1071986464089030764) (lf 16443654324) (lf 16443654324))) (node (node (lf 139277) (lf 105564055535670) (lf 139277) (lf 139277)) (node (lf 64325255864341) (lf 963856087936057372) (lf 64325255864341) (lf 64325255864341)) (node (lf 680011) (lf 698139315229851656) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 7969660049559096819724) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560988180) (lf 6420178585559972954128) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11584834534455200006170) (lf 8265006123018195828766) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1089999768121016482) (lf 1130534357884059662) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3457357) (lf 135249997512726) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 89619862028304) (lf 1153056755543883812) (lf 13221568645)) (node (lf 3825541159) (lf 810734797835190296) (lf 3825541159) (lf 3825541159)) (node (lf 1761415) (lf 900814488574951468) (lf 1761415) (lf 1761415)) (node (lf 7584210991) (lf 972868789379727398) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 864777994370547742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154436111) (lf 117653516222488) (lf 3154436111) (lf 3154436111)) (node (lf 64327135043605) (lf 963875879145439286) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 7969624018563054534664) (lf 7986913337) (lf 7986913337))) (node (node (lf 14161436819) (lf 963875879145463872) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 963856087936303132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 1130533257969762312) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 8707691942095406694412) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663780156267462668) (lf 756683907872915472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 774711498508697640) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413)) (node (lf 3391835) (lf 127554355527716) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 98966985670680) (lf 8560262128882793775160) (lf 10134560903)) (node (lf 101716168335525) (lf 1008898681950502936) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638143177) (lf 900815587817996334) (lf 15638143177) (lf 15638143177)) (node (lf 925807) (lf 972878684984377400) (lf 925807) (lf 925807))) (node (node (lf 25840603750411) (lf 963862690173468712) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583686701) (lf 6346436651858344083484) (lf 7583686701) (lf 7583686701)) (node (lf 16577667287) (lf 1080981565829988406) (lf 16577667287) (lf 16577667287)) (node (lf 208914994659388) (lf 17180983304) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 98966516703378) (lf 117653516222499) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953558581) (lf 6641602572536254922782) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 747682759690207244) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 1153012773601722382) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459926) (lf 783705505100316688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 7896017203845363302440) (lf 12685058205) (lf 12685058205)) (node (lf 15638257831) (lf 140747891458070) (lf 15638257831) (lf 15638257831)) (node (lf 3211625) (lf 127555697705016) (lf 3211625) (lf 3211625)))) (node (node (node (lf 79791760605869319544422404) (lf 131952334995480) (lf 8781695132953935151192) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 963865983540641816) (lf 1400875) (lf 1400875)) (node (lf 7315497029) (lf 1080959575597350958) (lf 7315497029) (lf 7315497029)) (node (lf 16443662547) (lf 1130537660042870852) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671480971) (lf 95662008352814) (lf 10671480971) (lf 10671480971)) (node (lf 7583834129) (lf 8264916049926136627228) (lf 7583834129) (lf 7583834129)) (node (lf 53332287332377) (lf 1008916274136842312) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 9076626821371245559816) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 963849490866044944) (lf 86871553228934) (lf 86871553228934)) (node (lf 35737953443865) (lf 7084360459103108497438) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752589652184) (lf 1130538755796418572) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359035) (lf 8707691946493453205524) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414891845003001860) (lf 7379562399781945344016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105565935485086) (lf 963862685006069800) (lf 105565935485086) (lf 105565935485086)) (node (lf 132506789388489) (lf 16846258284) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424633) (lf 135254426697816) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 135255500439656) (lf 548871)) (node (lf 99517145063557) (lf 900799095412162576) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197728441) (lf 8855446054063609479208) (lf 141300197728441) (lf 141300197728441)) (node (lf 1080992019110461608) (lf 16846340214) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92918464454789) (lf 774708756574732316) (lf 8781713156148537688168) (lf 92918464454789)) (node (lf 15772000427) (lf 900818886352863256) (lf 15772000427) (lf 15772000427)) (node (lf 1958091) (lf 8855446057362144362542) (lf 1958091) (lf 1958091)) (node (lf 2007157) (lf 1130531064315183192) (lf 2007157) (lf 2007157))) (node (node (lf 11745353871) (lf 95668451049518) (lf 11745353871) (lf 11745353871)) (node (lf 3691421747) (lf 8264925057125391384604) (lf 3691421747) (lf 3691421747)) (node (lf 53332287234073) (lf 8855446071655795523656) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293443) (lf 9076680864566774104072) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 6346382602065745772560) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532881064) (lf 864777994169139230) (lf 105565532881064) (lf 105565532881064)) (node (lf 106994141370981130044981282) (lf 747682759824424974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 8707908119275567382548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 711647910458277904) (lf 1153012775078117412) (lf 2483101701)) (node (lf 127005338427527) (lf 85765531074584) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115943859833552900) (lf 900814488306368556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 1130534359360454692) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 1080953531236483100) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 1008911876090232856) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271052548505616) (lf 98961684267060) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 974935) (lf 1108016360619688046) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 117653516083254) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 864776895999770652) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056413) (lf 1130493675550572552) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 107761535320076) (lf 3162383) (lf 3162383))) (node (node (lf 253979) (lf 711647911062257680) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 86867056361502) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 9932333076) (lf 7047258149) (lf 7047258149)) (node (lf 3375445) (lf 9076626829067826954262) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 1080953530431176720) (lf 8560262118987189125158) (lf 13221666949)) (node (lf 57727112241161) (lf 86867055984664) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899512329) (lf 963864884029259820) (lf 4899512329) (lf 4899512329)) (node (lf 16175194343) (lf 1130533259983028262) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743109) (lf 89620801552414) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 1080987063388209176) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726246480931749908) (lf 963880277192015926) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852597305) (lf 82472499068936) (lf 7852597305) (lf 7852597305))) (node (node (lf 29139004497941) (lf 109956263641155) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 8855446047466539712540) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 1107970729612066824) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 6789077437138304417806) (lf 3359007) (lf 3359007))) (node (node (lf 990895282651873428) (lf 7084324422609508073488) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532541) (lf 8855211866882985787432) (lf 532541) (lf 532541)) (node (lf 15369543845) (lf 16845553686) (lf 15369543845) (lf 15369543845)) (node (lf 3375457) (lf 101166210285606) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1171591) (lf 105557613084696) (lf 1153049060304551992) (lf 1171591)) (node (lf 128104447402121) (lf 864785690750451736) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 1080959575597170734) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192107241) (lf 1130538758749208632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961448981879765196806) (lf 864785690951942188) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7583834159) (lf 756690504405811228) (lf 7583834159) (lf 7583834159)) (node (lf 1777753) (lf 105558754033728) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 9002749773083725561864) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 17044108140563) (lf 702640708586242064) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558553) (lf 774706002963824670) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321375) (lf 972862741059141644) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 90169885884436) (lf 3457325) (lf 3457325))) (node (node (lf 352291) (lf 810727102864588816) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 1008898681950617640) (lf 4362592287) (lf 4362592287)) (node (lf 16577781927) (lf 16845684774) (lf 16577781927) (lf 16577781927)) (node (lf 3195245) (lf 17181376568) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 135255768875116) (lf 1204357)) (node (lf 8412526040113757855906) (lf 79170474967056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922748) (lf 7895990184446622285868) (lf 140750441922748) (lf 140750441922748)) (node (lf 1080992018976014504) (lf 1130494776941264932) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 756683911430455428) (lf 89620667088924) (lf 1153056760912593012) (lf 756683911430455428)) (node (lf 1417261) (lf 1080962874132037656) (lf 1417261) (lf 1417261)) (node (lf 1958031) (lf 98961684086836) (lf 1958031) (lf 1958031)) (node (lf 958549) (lf 1130537661385048152) (lf 958549) (lf 958549))) (node (node (lf 1140973581) (lf 864790095440904244) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 810733700471226396) (lf 16308920467) (lf 16308920467)) (node (lf 15034163414) (lf 1080987063388209228) (lf 15034163414) (lf 15034163414)) (node (lf 3514795) (lf 8781623031379431981064) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 7084252365015470014480) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565532881064) (lf 963857187447685150) (lf 105565532881064) (lf 105565532881064)) (node (lf 1876131) (lf 1130511268139532302) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 1153055654958497812) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 810737552788455440) (lf 9002839860469435924516) (lf 4630618117)) (node (lf 1035920284480454790) (lf 85767544340504) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125357748953220) (lf 1080958476085542956) (lf 125357748953220) (lf 125357748953220)) (node (lf 1080994218402152620) (lf 1130538757407031332) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 24740957921293) (lf 774706001822973982) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 963880277192015896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102158438002440724053245970) (lf 1008905279020630068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805928259798) (lf 140754334679156) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1543675923) (lf 900825489529700416) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 900805692481929244) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056415) (lf 1130504670667014152) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 134149814779916) (lf 3162391) (lf 3162391))) (node (node (lf 1269907) (lf 6346436645261274316816) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 963857187447930910) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 747682760227078164) (lf 7852564549) (lf 7852564549)) (node (lf 3490133) (lf 8781713111068560949270) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1006706695) (lf 89620801110040) (lf 1153055656166457382) (lf 1006706695)) (node (lf 31338833158153) (lf 774711497837576216) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047159881) (lf 1008900880974118956) (lf 7047159881) (lf 7047159881)) (node (lf 1080995317913796782) (lf 1130537658029604902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 702640716170477700) (lf 1080950779504255006) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 7084261378811794538524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856315822162) (lf 117653516156982) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1693418338862694456) (lf 107761266884616) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 46731190509573) (lf 1080973869248479299) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633159703) (lf 7084306415907579953182) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 698139315498287116) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 118756785979406) (lf 3522847) (lf 3522847))) (node (node (lf 10551816850382935736334) (lf 7895981161854204739600) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 783718699239850024) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 882790749182656534) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 129753513033766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 5100822552) (lf 8560262135479863541828) (lf 1122313)) (node (lf 128105521160329) (lf 963864884028997656) (lf 128105521160329) (lf 128105521160329)) (node (lf 7181279307) (lf 8265006131814288850990) (lf 7181279307) (lf 7181279307)) (node (lf 1153054011731837160) (lf 1044942876092203076) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87420906365063) (lf 94568939421740) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583670313) (lf 6641602571436743295004) (lf 7583670313) (lf 7583670313)) (node (lf 48934106603545) (lf 963875879145603136) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419248833) (lf 8560036922513145774088) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 47830836387863) (lf 783705503086870544) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 7084333437505344225310) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 1062934733606715404) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 127553281785876) (lf 3309873) (lf 3309873))) (node (node (lf 1400995) (lf 864770297587744784) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 900812289551695912) (lf 516151) (lf 516151)) (node (lf 7584161865) (lf 13154607172) (lf 7584161865) (lf 7584161865)) (node (lf 3162479) (lf 134153572876356) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 135256305746036) (lf 1335431)) (node (lf 1368103) (lf 1080943082922999824) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 7084360466799689891884) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 1130511269615927332) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812294115631238) (lf 900809546141335580) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7315234853) (lf 5637586968) (lf 7315234853) (lf 7315234853)) (node (lf 5167980561) (lf 864790089602433076) (lf 5167980561) (lf 5167980561)) (node (lf 7852433461) (lf 1071984265065775208) (lf 7852433461) (lf 7852433461))) (node (node (lf 139279) (lf 1008905283517022260) (lf 139279) (lf 139279)) (node (lf 64324987412517) (lf 900805692213346332) (lf 64324987412517) (lf 64324987412517)) (node (lf 761939) (lf 8855446079352376918102) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 1153051256106614792) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846101) (lf 8264843985735028801552) (lf 48932092846101) (lf 48932092846101)) (node (lf 516147) (lf 864777994974527518) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 1130531059349127182) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 118757322850326) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 900799095143686160) (lf 8781695104366632828964) (lf 9463472261)) (node (lf 31338833174565) (lf 756691601501437976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646727) (lf 7896071249239915102252) (lf 1646727) (lf 1646727)) (node (lf 131957302001836) (lf 1130504672680280102) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 42333143932933) (lf 89620801306654) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 117653516156952) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 900825483422728246) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577773782) (lf 5534653800828964536328) (lf 16577773782) (lf 16577773782))) (node (node (lf 14161191059) (lf 105564055699520) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 963856087936237596) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1130522262853320712) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 9002749775282748817420) (lf 3424537) (lf 3424537))) (node (node (lf 10478164980977407000588) (lf 7084306408210998558736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1400987) (lf 8855446048566051340318) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 882790749048438804) (lf 16443580645) (lf 16443580645)) (node (lf 3424599) (lf 101166076067876) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2617368583) (lf 94568939094040) (lf 8781532985775163473976) (lf 2617368583)) (node (lf 7046897705) (lf 900812289282998296) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 7896017207143898185774) (lf 14564270277) (lf 14564270277)) (node (lf 7584211053) (lf 140754334040102) (lf 7584211053) (lf 7584211053))) (node (node (lf 774704907479523460) (lf 92369915920424) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3154485289) (lf 7895918118056491204636) (lf 3154485289) (lf 3154485289)) (node (lf 14564384979) (lf 123151745450038) (lf 14564384979) (lf 14564384979)) (node (lf 2056427) (lf 130851011411976) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 117653516156995) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 7895963155152276619294) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338135) (lf 16845471756) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 17181032462) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572064459407374) (lf 783705503623921680) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 7084360464600666636328) (lf 12953559213) (lf 12953559213)) (node (lf 16040927463) (lf 1130534358420930582) (lf 16040927463) (lf 16040927463)) (node (lf 3309923) (lf 17181229094) (lf 3309923) (lf 3309923)))) (node (node (node (lf 79790579942186610048679940) (lf 123151745048600) (lf 1153049061109858372) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 864786790262095896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5167996997) (lf 95663149383726) (lf 5167996997) (lf 5167996997)) (node (lf 140753663525096) (lf 1071964473856475204) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10671497359) (lf 1080958476085649452) (lf 10671497359) (lf 10671497359)) (node (lf 4362412049) (lf 774704902915325980) (lf 4362412049) (lf 4362412049)) (node (lf 5973401625) (lf 8855401031261475225664) (lf 5973401625) (lf 5973401625)) (node (lf 141303352131776) (lf 7969822176946659196936) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 84023517546404981246148614) (lf 900799095143333904) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 7895990176750040891422) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709958095064) (lf 1098963530625744908) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 135249863294996) (lf 3359031) (lf 3359031))) (node (node (lf 88253503491431971867082756) (lf 963849490866290704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 963862685006004264) (lf 12953575599) (lf 12953575599)) (node (lf 132506789404873) (lf 15570526312) (lf 132506789404873) (lf 132506789404873)) (node (lf 3252619) (lf 129756868477016) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 729663413244969092) (lf 79167186206736) (lf 7969741127546529169444) (lf 729663413244969092)) (node (lf 88859811120682653817520134) (lf 756690501989793816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 7896017206044386557996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315742797) (lf 1130531060825522212) (lf 7315742797) (lf 7315742797))) (node (node (lf 80396297311661228071944203) (lf 85767544659996) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 900825483422728216) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096329) (lf 900818886621462580) (lf 7584096329) (lf 7584096329)) (node (lf 16443539636) (lf 1130534364192292972) (lf 16443539636) (lf 16443539636))) (node (node (lf 139273) (lf 105557613084726) (lf 139273) (lf 139273)) (node (lf 64324987297813) (lf 1008892084880850972) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765570287955020955674) (lf 698140414741495816) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3457291) (lf 7969669056758351577100) (lf 3457291) (lf 3457291))) (node (node (lf 10330573028832560988168) (lf 6641539514444890226704) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 900806791993557022) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 1098963530759962638) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 17181098006) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 79170474893328) (lf 7231952430489609371686) (lf 10000375941)) (node (lf 2751782921) (lf 86865042718744) (lf 2751782921) (lf 2751782921)) (node (lf 126458200129670) (lf 900814489111822380) (lf 126458200129670) (lf 126458200129670)) (node (lf 7449960495) (lf 1130522264866586662) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720907) (lf 900809546275553310) (lf 86321394720907) (lf 86321394720907)) (node (lf 7449468967) (lf 123151745450008) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 1008911876090232886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815065) (lf 1152998479547695112) (lf 7986815065) (lf 7986815065))) (node (node (lf 7748434236364146507923) (lf 1008911880586788928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1008892084881096732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 1071941932593037320) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 7969876222341210996748) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 8855193839290336739344) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 7084324435803647606824) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 1130534358286712852) (lf 15906676933) (lf 15906676933)) (node (lf 3440987) (lf 129753378816036) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 10939187224) (lf 9002983986652628320312) (lf 11208302727)) (node (lf 92919941079177) (lf 1080956277062172696) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270217) (lf 95662612332590) (lf 14564270217) (lf 14564270217)) (node (lf 7584194665) (lf 1130531062167699512) (lf 7584194665) (lf 7584194665))) (node (node (lf 25840603750407) (lf 783720904101576748) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362461225) (lf 6420223628153316507676) (lf 4362461225) (lf 4362461225)) (node (lf 14564384919) (lf 1080987063388209206) (lf 14564384919) (lf 14564384919)) (node (lf 208914457788476) (lf 6125057697579801018376) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 98966046916740) (lf 117653516222531) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813353) (lf 774706000950558750) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054815) (lf 1130494775330652172) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 7231952417295469838350) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459918) (lf 783705505637187600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12684992669) (lf 8264952085320225423400) (lf 12684992669) (lf 12684992669)) (node (lf 16577847527) (lf 11006148635) (lf 16577847527) (lf 16577847527)) (node (lf 3228009) (lf 129754720993336) (lf 3228009) (lf 3228009)))) (node (node (node (lf 79791760605869320014209030) (lf 131948912074776) (lf 9003056061838852423768) (lf 79791760605869320014209030)) (node (lf 3154485291) (lf 1008901980485435416) (lf 3154485291) (lf 3154485291)) (node (lf 5167947789) (lf 963865983540953134) (lf 5167947789) (lf 5167947789)) (node (lf 16443662515) (lf 1107993270875504708) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 11745222795) (lf 11745222795)) (node (lf 11216124825265393434640) (lf 8855211860285916020764) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5973385289) (lf 1080973869248512072) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 1153022668803866632) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 1008885487810838544) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543145) (lf 7379508364282998194206) (lf 4362543145) (lf 4362543145)) (node (lf 843877) (lf 140747891376140) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 9002839851673342902292) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414894044026257412) (lf 864770298393133072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 1008898681950863400) (lf 1581121) (lf 1581121)) (node (lf 132506789388457) (lf 15973179502) (lf 132506789388457) (lf 132506789388457)) (node (lf 3449251) (lf 17181638744) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 17181769832) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 900799095949033488) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 7084333445201925619756) (lf 106115624304824) (lf 106115624304824)) (node (lf 8855486620552901755048) (lf 2097307) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110510650499205) (lf 783715955829489692) (lf 9076897090125446414440) (lf 110510650499205)) (node (lf 11745452171) (lf 98961147199512) (lf 11745452171) (lf 11745452171)) (node (lf 1663119) (lf 864790088797044788) (lf 1663119) (lf 1663119)) (node (lf 958579) (lf 1130533263338471512) (lf 958579) (lf 958579))) (node (node (lf 6420178585566483398790) (lf 1008901984982138926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92487031301390908245950482) (lf 810733698457960476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288921) (lf 117653516222540) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 1153029265873731592) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 6420169578360718196752) (lf 31337759301653) (lf 31337759301653)) (node (lf 12886417588) (lf 900806791724974110) (lf 12886417588) (lf 12886417588)) (node (lf 1892581) (lf 1130494775464869902) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 1153049057888632852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 756694357259911184) (lf 7231952429390097743908) (lf 4630585349)) (node (lf 783718705347707014) (lf 864776894657298456) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15302459589) (lf 94563100704812) (lf 15302459589) (lf 15302459589)) (node (lf 132507057873069) (lf 1098968479434702884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 1080949679992627228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 1080969471201902616) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890682896) (lf 963869282075770932) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 974903) (lf 1130538762373087342) (lf 974903) (lf 974903))) (node (node (lf 9731948684) (lf 123151745204259) (lf 9731948684) (lf 9731948684)) (node (lf 101716973740197) (lf 7896071240443822080028) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810587) (lf 747682759421771784) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 118756651761676) (lf 3211535) (lf 3211535))) (node (node (lf 221195) (lf 711647911599128592) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 963857187447865374) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 10403086356) (lf 7852630117) (lf 7852630117)) (node (lf 3391829) (lf 9076680872263355498518) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 1080943082922860560) (lf 1153049059096592422) (lf 13221798021)) (node (lf 3825541157) (lf 963857187447488536) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745221) (lf 1008900880974053420) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058031) (lf 1071947981182058534) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293082253) (lf 86867056287774) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015105872015) (lf 6346391615862070296604) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400518164) (lf 1008916274136809526) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852466233) (lf 90169080578056) (lf 7852466233) (lf 7852466233))) (node (node (lf 46731190542357) (lf 109962102210632) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 6346436652957855711262) (lf 65424767508503) (lf 65424767508503)) (node (lf 761941) (lf 1130538755527983112) (lf 761941) (lf 761941)) (node (lf 3408159) (lf 9076473702282449567758) (lf 3408159) (lf 3408159))) (node (node (lf 990895282651873420) (lf 7379472327789397770256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 783718697763455016) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041038983332) (lf 738675561106538518) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408225) (lf 107763280150566) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208417415) (lf 109962102112280) (lf 9003074058645175894072) (lf 11208417415)) (node (lf 101716168319113) (lf 900814488306286616) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 7379562416274619760686) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303419363565) (lf 140749837656120) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87420906365067) (lf 900814494413422636) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583686673) (lf 756690504942682140) (lf 7583686673) (lf 7583686673)) (node (lf 53332287348821) (lf 963875879145537600) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640521278) (lf 1153011673687425032) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 30238247673875) (lf 711647907975200784) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362543159) (lf 7895981169550786134046) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 1130522263121756172) (lf 1827031) (lf 1827031)) (node (lf 3178801) (lf 91269397528596) (lf 3178801) (lf 3178801))) (node (node (lf 417827) (lf 810727103401459728) (lf 417827) (lf 417827)) (node (lf 532543) (lf 864783492532666408) (lf 532543) (lf 532543)) (node (lf 1892519) (lf 12349300792) (lf 1892519) (lf 1892519)) (node (lf 3244397) (lf 118760409858116) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 17181802604) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1008885487811264528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 8264925065921484406828) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449976939) (lf 828752501791981604) (lf 7449976939) (lf 7449976939))) (node (node (lf 900799099506311300) (lf 85766403702812) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3020251173) (lf 105557411676184) (lf 3020251173) (lf 3020251173)) (node (lf 130856783528078) (lf 1008905279020384308) (lf 130856783528078) (lf 130856783528078)) (node (lf 958517) (lf 1130538760896692312) (lf 958517) (lf 958517))) (node (node (lf 1140973581) (lf 900818892459933748) (lf 1140973581) (lf 1140973581)) (node (lf 1089970077883973778) (lf 8264952078723155656732) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564376776) (lf 1008923970718318676) (lf 14564376776) (lf 14564376776)) (node (lf 3547567) (lf 8707908112678497615880) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846103) (lf 7379400270195359711248) (lf 48932092846103) (lf 48932092846103)) (node (lf 516157) (lf 1008893184392478750) (lf 516157) (lf 516157)) (node (lf 1925351) (lf 972862741193359374) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 90170020102166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 89619861782544) (lf 7969876235535350530084) (lf 2483200005)) (node (lf 1035923583015338118) (lf 963856087935844376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15302434948) (lf 7379562415175108132908) (lf 15302434948) (lf 15302434948)) (node (lf 1080994218402152620) (lf 140748495478820) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42333143965709) (lf 783715955963707422) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 1008916274136809496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 1080962874132299828) (lf 14430134419) (lf 14430134419)) (node (lf 16577872102) (lf 140753998102555) (lf 16577872102) (lf 16577872102))) (node (node (lf 5570224147) (lf 900825483422752832) (lf 5570224147) (lf 5570224147)) (node (lf 101716973625493) (lf 900805693018800156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 882790748243132424) (lf 1826971) (lf 1826971)) (node (lf 3211543) (lf 135249326424076) (lf 3211543) (lf 3211543))) (node (node (lf 1269899) (lf 6420223621556246741008) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 1008893184392724510) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 1130494775867523092) (lf 7852564517) (lf 7852564517)) (node (lf 3539285) (lf 9076897045045469675542) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1543577607) (lf 86865915133976) (lf 1153056755678101542) (lf 1543577607)) (node (lf 57728185999397) (lf 810740295393411096) (lf 57728185999397) (lf 57728185999397)) (node (lf 5973286921) (lf 1080958476085788716) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 1107976778201088038) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 774711505823563816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071952929991475342) (lf 7379409283991684235292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12617996333166656897046) (lf 123151745384502) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1693418338057388088) (lf 118756383326216) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 46732801187861) (lf 5637767203) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 7379454321087469649950) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761885) (lf 1130484879725854732) (lf 761885) (lf 761885)) (node (lf 3178789) (lf 129751902421006) (lf 3178789) (lf 3178789))) (node (node (lf 10551960965571011592206) (lf 8264916043329066860560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499757) (lf 783718699776720936) (lf 499757) (lf 499757)) (node (lf 7047274535) (lf 1044920335768289302) (lf 7047274535) (lf 7047274535)) (node (lf 3539297) (lf 130853024677926) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541666230281) (lf 10939432984) (lf 8707836088069808390212) (lf 22541666230281)) (node (lf 828755251310133384) (lf 1008900880973791256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925323) (lf 900815588086579246) (lf 1925323) (lf 1925323)) (node (lf 132507124990184) (lf 1130531062973005892) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96216999387271) (lf 1008900885470511148) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362444817) (lf 774704901438930972) (lf 4362444817) (lf 4362444817)) (node (lf 6510288983) (lf 1008911876090396736) (lf 6510288983) (lf 6510288983)) (node (lf 17248944352) (lf 9002758780282980319240) (lf 17248944352) (lf 17248944352))) (node (node (lf 47832447000599) (lf 810727101253746704) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542185) (lf 7379481342685233922078) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348696) (lf 1130533258238197772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326259) (lf 129752305074196) (lf 3326259) (lf 3326259))) (node (node (lf 1466531) (lf 900799095143579664) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 8265042157312772997160) (lf 4228243487) (lf 4228243487)) (node (lf 7584161833) (lf 16845930564) (lf 7584161833) (lf 7584161833)) (node (lf 3285391) (lf 135253084520516) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 17181868148) (lf 1204363)) (node (lf 30239724216359) (lf 8855401004873196158992) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 972867689868099620) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812294115631236) (lf 900805692213452828) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7315234829) (lf 117653515976728) (lf 7315234829) (lf 7315234829)) (node (lf 7584096333) (lf 864790090139303988) (lf 7584096333) (lf 7584096333)) (node (lf 16443654372) (lf 1130534363923857512) (lf 16443654372) (lf 16443654372))) (node (node (lf 1140957193) (lf 1008905279020490804) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 85767007682588) (lf 31339638464533) (lf 31339638464533)) (node (lf 778323) (lf 698134917183275016) (lf 778323) (lf 778323)) (node (lf 3227913) (lf 78074720927756) (lf 3227913) (lf 3227913))) (node (node (lf 48932092846089) (lf 6198817656675055681552) (lf 48932092846089) (lf 48932092846089)) (node (lf 516123) (lf 864777995511398430) (lf 516123) (lf 516123)) (node (lf 1925283) (lf 1130533258372415502) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 129752439291926) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 79169937760272) (lf 9076897052742051069988) (lf 10000343173)) (node (lf 22542605918217) (lf 774706000279355416) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909065) (lf 8265006130714777223212) (lf 15503909065) (lf 15503909065)) (node (lf 1957999) (lf 882796796832153638) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 86865915330590) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 123151745384472) (lf 3154468903) (lf 3154468903)) (node (lf 64327403610181) (lf 105558217064502) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913385) (lf 76974940848136) (lf 7986913385) (lf 7986913385))) (node (node (lf 12013723795) (lf 105558753960000) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1008892084881031196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 1044920334828765192) (lf 1663131) (lf 1663131)) (node (lf 3490073) (lf 7231952416195958210572) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020038606868) (lf 7379454313390888255504) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 6420241649148895789096) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 972862741596012564) (lf 15638241477) (lf 15638241477)) (node (lf 3490135) (lf 107763145932836) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617434119) (lf 95660598911000) (lf 9002893914660080746552) (lf 2617434119)) (node (lf 7046766601) (lf 92364077334552) (lf 7046766601) (lf 7046766601)) (node (lf 15638012101) (lf 8264952088618760306734) (lf 15638012101) (lf 15638012101)) (node (lf 7584211049) (lf 882806692436803640) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171471) (lf 864783498371137576) (lf 1171471) (lf 1171471)) (node (lf 4362461229) (lf 8264852999531353325596) (lf 4362461229) (lf 4362461229)) (node (lf 119311441748119) (lf 131948912214070) (lf 119311441748119) (lf 119311441748119)) (node (lf 208914994790492) (lf 134149546344456) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 810733704834072708) (lf 123151745384515) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 8264898036627138740254) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794719) (lf 738675560435449868) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 6789149494732342476814) (lf 3326245) (lf 3326245))) (node (node (lf 855771350710796430) (lf 7084333429808762830864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559197) (lf 7379508369780556333096) (lf 12953559197) (lf 12953559197)) (node (lf 16577798375) (lf 1098963531296833558) (lf 16577798375) (lf 16577798375)) (node (lf 3342691) (lf 107764488110136) (lf 3342691) (lf 3342691)))) (node (node (node (lf 79791760533807327459983364) (lf 123156241842200) (lf 1153056757691367492) (lf 79791760533807327459983364)) (node (lf 1044936279962468488) (lf 95662612267032) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710733) (lf 963865983540887598) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 1130534361507938372) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745239183) (lf 810743601377476654) (lf 11745239183) (lf 11745239183)) (node (lf 7583834153) (lf 774704903452196892) (lf 7583834153) (lf 7583834153)) (node (lf 53332287332425) (lf 8855446067257749012544) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303352131776) (lf 8560117987306438590472) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118208171532435) (lf 79169937670160) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 8264925058224903012382) (lf 3825639465) (lf 3825639465)) (node (lf 140752589668572) (lf 1130537656284774412) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 17181081620) (lf 3408183) (lf 3408183))) (node (node (lf 88255274414894044227608610) (lf 1008885487811084304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 1008898681950797864) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404841) (lf 16846225512) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375481) (lf 130856380121176) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1089541) (lf 89619861536784) (lf 8560036937906308562980) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 774704900767711256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 8264952087519248678956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194637) (lf 1062939682415673380) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 963856087936163868) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 105558217064472) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510157841) (lf 900818887158333492) (lf 6510157841) (lf 6510157841)) (node (lf 2023543) (lf 1130537662727225452) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 109962102112310) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 1080949679992520732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827037) (lf 10402988040) (lf 1827037) (lf 1827037)) (node (lf 3490059) (lf 90169349013516) (lf 3490059) (lf 3490059))) (node (node (lf 10330573028832560971784) (lf 711647909585862672) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548467) (lf 900806792530427934) (lf 1548467) (lf 1548467)) (node (lf 7315726437) (lf 1130537656418992142) (lf 7315726437) (lf 7315726437)) (node (lf 3244369) (lf 9076536757075279380502) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 1008885487810928656) (lf 8560118003799113007142) (lf 11074117765)) (node (lf 7046766631) (lf 864777994168942616) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 8265042159511796252716) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 1044926383417786406) (lf 7449927727) (lf 7449927727))) (node (node (lf 95117487743115) (lf 900806791725080606) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468943) (lf 131948912214040) (lf 7449468943) (lf 7449468943)) (node (lf 102762089264516544363790356) (lf 1080969471201902646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986815033) (lf 78074452492296) (lf 7986815033) (lf 7986815033))) (node (node (lf 1220629) (lf 1008911876090257472) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1080949679992766492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 1130534357481406472) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 8707836057283482812428) (lf 3473693) (lf 3473693))) (node (node (lf 121506572181645) (lf 6420241635954756255760) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 7379472340983537303592) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 1130537656821645332) (lf 15906676901) (lf 15906676901)) (node (lf 3490139) (lf 134151425392676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 4496736280) (lf 9076770962947600744504) (lf 1122439)) (node (lf 128104447402149) (lf 783720896249823256) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012041) (lf 95663149203502) (lf 15638012041) (lf 15638012041)) (node (lf 7584194665) (lf 1130533261190987832) (lf 7584194665) (lf 7584194665))) (node (node (lf 81604190059559036492267526) (lf 810742501865848876) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3154452497) (lf 6641584557038233780252) (lf 3154452497) (lf 3154452497)) (node (lf 135804250415255) (lf 900825483691229248) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711431637323710524) (lf 6789140484234552836104) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 810733704834072708) (lf 123151745450051) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772813337) (lf 7084324430306089467934) (lf 31339772813337) (lf 31339772813337)) (node (lf 778271) (lf 828747552983023628) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 9076626824669780443150) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140077751713934) (lf 810727101388193808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 864783491727278120) (lf 1564735) (lf 1564735)) (node (lf 1958119) (lf 11007123492) (lf 1958119) (lf 1958119)) (node (lf 3309929) (lf 130854232637496) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79791760605869320014209028) (lf 734173611149213724) (lf 9076843038133824847960) (lf 79791760605869320014209028)) (node (lf 90068884478223274941366282) (lf 1080959575597105176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315496973) (lf 1008901980485746734) (lf 7315496973) (lf 7315496973)) (node (lf 16577880275) (lf 1130538759554515012) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 864786790463569966) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124835161132302352) (lf 783712100693688348) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 48933972287513) (lf 963880277192114248) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 7969876220142187741192) (lf 3219847) (lf 3219847))) (node (node (lf 117658348609682) (lf 1080943082922508304) (lf 117658348609682) (lf 117658348609682)) (node (lf 4362543129) (lf 810734799982854174) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 698140415144149006) (lf 876645) (lf 876645)) (node (lf 3506491) (lf 9002893894868871446548) (lf 3506491) (lf 3506491))) (node (node (lf 99517413531813) (lf 864770298930003984) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575929) (lf 1080956277062533160) (lf 4362575929) (lf 4362575929)) (node (lf 128108474212521) (lf 16846274670) (lf 128108474212521) (lf 128108474212521)) (node (lf 3187075) (lf 129757942218856) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p32954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac89351fb806e02328b7c21b05fe1d668b7875888cb176c132846523d11cb63ff872ca3f30d0c10e442b808210aa196c32d06520eea8fbc60f0c4947d6199815a83b7076c8cd51b98bb2116c8dc51f38b2600728f8c5b3008247be22b842aa3cf16dc8f351298bae116c89451ed83d608b28f5c5d908ae47a62db860880ff005c069407d80fa000403f51e788ae180a8f2c413004e108a8f1c0a9025547868e7862aa3bf03dc09451dd8e761d1a8edc289077545d624681288f2745d43c951d9837a057a8ebc04523ad44b62ed912ca3af118421651d58576086a8e9c2bd0435474631691cf8b2a1a5a8e6c4130b5a12dc211515d88b245728e5c4b90845472628884310a19471e2e0915e8fdf0d343f747198f861c628e2c05b0125470e2f191c180be10f28dfc035023e1ad28dec5b50c1145060f091408fdf078c3f751bb830205fc00680f5011d1ca63fa8728a373137421e51b7801a00240bd51b5801205f23f7c5cf00ae0872398c7ef0e6146ce136834188ce025219ec341073e0cf28d8c5610ae943ee03590faa35f158c2bb51ad878a0f3c60a418383063da40c98fd8830706440cb8f6a82ff060c009817ea35746ac8d68fbb049a3f6a8d6c25104b23ed28d5ced11d96093c76351a9a02e3f0c18e8f76a34f3b0476b831d1d8d1a760f4803f04150d761ba835d06de2a3a34dc38106fa2a0a31ac69d0b161a6a318c6350b1218c23b2c7f30ec9469604f80ca83bb0e8c1ce856503b903ee07d801ca3470cfc1c351a1947e28ec1ad8a3ca33f166400e47e1826205f214cc7830fc107e60f0802b053207e28cec13102b9466e04f81068d6b027c06746b18d62164435a50b5835642d429c422f83d61794117457b87ea441a0edc56b03b515e62bd851f0af146662a891448f03206c1cd878f0f01465e1a99195902e1de63fe8778a3271704217510587f244120e3c1a9038d46462b28574a31f027c066518d835e06a4066518b83da0a0c00e5189a12e055a8c3c3f5080d42060788128a0bf420436286c320bd420683486c92101461635d86b920b5460e1d183b5055146060228158a2ff07ac2f0859aa2fb1e3438944d78272135c259517b84c2178402e822aa2f31a3c34689e6a2ef01e43a8c75122eb200438a476b8fea1daa8b9c5f3043645c63c687d8a2df1ffc3b3516d82363cb2408c81110261e928b5c281059545a673183171b7d459e0a7868d1b7d4596347868d17b1458e25e916190121ea63fe87a8a2bf118c8aec03b085919fe2cd86d30cfe14e28adc5bb0cce18aa33ec67d0d2d45661b6837f196920160f090ef03f91c2640287090f8e15ba3fdc8090d9a1c2e38587faa2af150436b4421882610828aad1551f9608cc7dd5155849608fc7d95153868a2f828a8c1e103f1453e02d808ea29b0f2c36c514b8baa180a8a4c69722871b4c8a151478826168c22184208e471c8c3a951458ac615d28a1c67b0a71450618b85a5005e07ea89fc281014a041a89ec11b022a3c5a06ac13102b10346068800b01a944ee0d283eb02d60742371c6a50dc544e61e786230db944de3e587cd0f1510460d581da82c31344879874882b7056c0068160881f07a401c85c30662099c108409788220e742074095812e002404a513580b6025237fc04508511bf600386ff0df944ce3749131a1361f1239ac7fd0e6944be2db8426a25b07ac131822ca25716940fc512989b610f2893c5db045944962da8604a24704c40c0512183d2011c00e511f8b7a10ba6cdc28105511fb63ff87ec9b33366c6cc8538a23b1714023842a8f2f1f0c3cb511b90021d4288cc6790d65445e1888386a1eb0d6c527413382660eea3abc4db0d651c1e3838756814f06bc0534745a1ea1d12885d10b0e89445631b82d0a2271794116511183d608ba09bc13702f5443e098817aa1231544848510d820a0b42885c8130f8944262ca8698a20f0a0416851058ad606ac08281dca20707ac2f3822ea2030f5c20647238fea1c8a878c1a921e11cae3f7872a8fcf1fd43f350ff8cf21a5a87ec8010f2543ee2f3822c800b001400085a90c4a10843f387f50f2943e639d87c6a1ef428c3e347b18f6243d640988028f6f1f343db50f38e161ed2878c3d7038d43be3cb87c30ea943b61ea90c4a1d71dcc3fe873ca1d30a0485d50e78f2620043ed50e587ce0fc463350e38d1e0f2c36d50e185020b3286fc5d70c0543762c386ae8c1b183436186c51fb118367ed86c71fe5182e30585870c19436e7f08ff90d92400a86cc303063d435e386880ca1ab02a430d90c4a1a7177435750d187e62e1a858c3cd2161433e84d8802a19b2054865d0a3218143261ea8406a1830f2486050c783da07bc1dd50c585020aba861c6b90d6e3fca388c7110eea0d4a860c54f0d1e1b6a85fd0ab080142f63c3873b900e1cea85dc1ff21730f6415450b781fe077285ac13903b51dc64038770a16712ac26850b18a9e188436e50af85020f641dd50ad8346153c0db50aba1461e1a854c1c703860f6c0ae47d18a9e1b6a3c6c7ff0eb11c3e387878c8df71bec3e88584a14f04c400e50a583560772851c807100942863c2909f90261d1284ec8190e971f343a5509b9026204284cc0a9055d425e1c183d3080d42561ec82aaa12720444098784a1230f740e3470d8e1a1d020e2c1a90389423e30c83b50a71) (ReplayFast.packedGroup 6 0x10a2972c45508594b8e22a8428a5c3169495752df8b8a011c21752dd804e01ea96dc5a50b96196494c92aea45300840269228a5b304c4197815ca5af096c87d52d589ba11543fe4299853201e226cc4d909aa14e2969c5b125294b462d89151051a1ad2967c29305f9449e12f9126a59b16dc8f75213890e484a8e9c5d123a54b2e252879f0e2d4b2613485b9258f0cbc10852c186324b02962c5b50c054b0e2d88420a58316bc0fd52218b62488295fc4610c112f861a18be0a57b176422b91bca57701e495cd17d04354ade2ec92b588b61822959c05d0125439e21090e70be54ac608f808ea55f00ac1499150a55b00c418b81faa557170c1085285a50a1f6a954c51f09c54a9e1ec90c4a54b16e4951c45f25431764304529f80ba449a94ec5b9041d4a6e1fa9096a533446c3ed85f2a52f16dc8ae52958972108a949c0550576173c8b752918c9e180a947c5c504214a361ea840725170ea415752898b8a083a943c05b01194a1688d81faa50715ac2085281806616942f987db2236454414691bea46f00cc91b81faa2e3173c8b8527ba4f6491a93fc5cf048a086a20fc031083d49f62f380f704551f8616485e1222115fe098857f0fc120061648800a4f704140bf520fa41e44aa294c56f0e3e1f1a144c2890b3503962948531091d038e072800301c549e609e801ca4ef163c3155275a25611f4934527387ee1032938c50709de2b0a3ffc3f70ffd49be2ea85b30cca1812936c47b228d49ae8a39269a4aa129220fc4b9083d499e2d98604a3f3015c8fc440b87ea102a4bdc50709de25ea8b8d1850cc645c2932c035024d44ae016912aa4c716b421152618576086a92fc26501251c0638080e08baf175c304525d8c9208aa92dc3d7038940ae184813c9027204c815823f2035496625d8cf88e031ca438052578a5615d292ac79f0f29494e2b281d8a4a3026c37e524f807610a2926c05f0fe9492e2b581d8a44311f4210521780b60602907d0e722e545c68b89172a3ab45cc2d180310fb643f421151cb89de141c55651bb88e2123a8c2c0550576173c10d51738b4617ca8adc5df087940d6331865b206944ae23e9146a1b716f421650b7817a0072854c6ed012d423e2b290a4a03f15441ed81c6838715440e1481384aa08ec80f4807a28a158c92048018bc208aa395c72b000d1ffe2b590a48ffb179c21e47f58bb210f22f2c5e50d5d1fce03091ba8faf06a485447d58b9e45ca3e9c59f242d1f36308915a8f971b54847460d8c1a436a3e1c04d24411f0632a920e8f7f01448ea47bd8d6e46123ddc1e122551b8e2ad86e2836f068c0db41cd834a07320e9c1a503a507de0f081f683fb07840fe41f583c207d20fdc1e103f506e60d181b88377068c0dd41b3834606ca0dac1a303691076209841c883f104c20f4425882610920eac1a503a907460d281d0839f06940e7421f83c6087a10cc1e30431086e0f1821a8f730fe485b478f888e472a3a6c78f0e991d0e3c787428ec71f343b1409d8f9a02723d6c7cd0f951e0e3e687ac8e6f1f3439b43078f060c1a38dc7830e351c163e187048e071fcc381479b8fe61e6a3b9c7fd0ee51c7e403871e8737201c1cd476f90261dba3bac8130ee909fe3fa827e8f3f1fd43cf472190021c8237cc7ff0df116163eb85848f471f542c247a18fa6161228ec7c10a391df63de851c8edf1ee428e47638f7e147238fc7bb0a3912b63d184ac8e3b1e84256439b8efa0e6a183c76f060d09fe3b1827e813b1c7c04e47038e3a0272003c703000d1c0638080068df31be400347058e0a001a8e8c5bb23a149262a89190a2f707ac8bd41f98b5607e28a0c24f228143261fa90c8a12306a4848413d835a04f2341c6d30d050a2e0f6828a845707ac115422983d608a20e0c1a90381070e0d481c2839306a40e4421383d2084a108c1e9042108360f4820c841f07a4107422783d6089a30cc6d50c310c3e0f7830e841707a410541d9835607620efc1ab03bd075e0d581d68fa30f443e852118bc64842896c0672259491e0359102a48b1a9c4c5524387120f4c1c5457f81ce0072159c57f0c810ab615683a105654906291848ea47f17048ae523d8c9219ba91dc6490ce5472e01891caa2e708fc8b951c381ee049a8d1c45d09b6470a3bfc3a7073a468a215c5bd08551d063a0839b0f9a1dfa91cc261045b01740f585e1045948de188815ca46b017413091128ec31e0c3b0521784aa485a8fcc24323f148ce2ee86aca2e7078c15e865922e548c68b885f2a45f00ec23191c4a22707ac889522d89ba143a3d3c8070f4d472e20985a3239544662f29118a45704d429c44238826108a10ec1e3043947e60f185cf23f148a60858078a44f16ec87f52258046064c03d51d383c6474a911c4cd0f6b14743da87fd0f7948862e791d4a43f168c2e586590be5487608b8078a437184431542998e360a642f9521985321c6a90bc65f0be548568be8074a37301a48dc5213891614e2908c06909c210f23f2c8010fc91c963ff8724a41f0a5c2d4848123ed48363ac82fca2df078c8b7520b806e024a3f8c6410ec21e0c3f851d78b6e475a904c09901c1481e26f850ea40b0a5c24080baa40703dc04a477b90261dec1cd51e78bb2479a900c3d9067d47560f1823d23a947fe2d986110cca18ba8fec037011d43ee0f590faa24f)) (q (ReplayFast.packedGroup 6 0x1f9c74dd3ff0c49302e01d81af0356384c2408c0b17820afc04281071b051fae01d865504621fac70984811816312415e8e9b1c151fae118803b049608cc3f584811cda390c71b47eb846616ac11880370caa183c00f81a915ea189462487eb0e0e3a6c0fe8a69028a36b2738cdbb028e29a23acc7591bf9390e2ed822a8eb306bc0d691211c3e00e400f83a3076a0abc30786550eb239c468b8e43044e356a721c23d1c8539c632a82971ce212042d487c1181631243f482bd0f2e108474d84451a4d3a6e11585db0cdd39c614b8d2f1ce2089c71b4e71857a08f45db47598caa010c01c81af035a448400f8231040a39c414b8e9b1a5e36d408b93fb1c6e0af42e8805105fa1d6410d53fb846206bc0d6912104b6097c72b8e6d0322172c22887d324324bfa74dc297035212042d487c118162bd460c87e9057a1e5c2108425029e36b468d825f089636e2738c2310caa183c01c81af035a448400f8d611a2e390c6ad825b04be357c6b4844b0b961f4c3ed90fd24d9390e15e85d100a21fc410d4e1fa82e39c41d183b5055e06b41d581af1c3e50041664e1f9ada06b40d793fd1c3e504c74d82bd2802390a70fd3fd035a06bc6b882bd2802356a6b6ce1f27f635b270fc293052e387a6cccd99057e0aec7234d998a6e14bc29385331b0a0af46cc4e71a82e0eac1d183b5055e500c24682cb1ce206b40d7940d28120072a0ace370576362aa06cd5b1a96355c15d829527f95026738829707460ed41578e7128065054467858d281a50249ff5415a8065052a0bc1ad035e5042a0ac231282a356c119823f1aae4a746b45415852e504e23f940ca82307a400e540f87ca1002a06c1ad035e23ac00e540ba81608cc1248d26a817382c11e8d22a80f501c125823f1c15501e70d82331c7d39c61d183b5055e500c0d681af1ada390c00e81e90b1a387c1498233119e501c7389409885a116422b8272a80f0e8c1da82af03d2387c6b6829308fa23aaa02c08b04e5500e0d681af280307ac00e529984964a643dd53ff88fe11ec6b053fd835a06bc46e801ca7f70a546ab53f982da073a106c33104194fde05b81b8a7eb13e450a46178daa185c29c53f383da07ac16553f182ee05e400e53ef8aae068c2a1871ea7db0a1c16853eb8aae4e64898856ea7d3150c9f290f90add14ae298852b09c54f9e0e9910ba21615ba9f2c3cd015a06e29f1c5870b1e18cc33753e18152035c09342d3810204a2167c2d307520b3a9efc0f727bb192416853638dce4cd41b99362a7b71a9426853d98dda15e29ebc637042a0fd416653d5895e04f29e9c063044d4ea69d48808a7a318ec9e7c3f30abe1ba29e6c471014d4d7e09f935ea213442431753cb8a961b723c0c6a7060a1e0437353c984420e229e3c4f91555443e033910ea78b0f4c99753c38ff61f429e0c6cd266a1b9a0eac6eb213a075288ac0d722294efe2a891aea77b426c18a53bba766435c0dd53b9902e202418a85130db94ede31d86e4863f0c141b0831ea29b1a3c8a653b58a021b329d9c6230a961b7a89cc54b22714ec61ca8320a75f192407b848e89a312ac27584d0a75b143c9d5c5610aed4ea63d484c0a72711c49c953a78e0a1e8a9d2c6290c4e166a9bbc55b26ed4e8e1f386e6a743203c99d539f8d1e4e029cec7b709a14e6e0ff8309066d4e662ab8314902312ac27586a50982204437353278aba0fcc352932726754e560629394a72f18ec3745395817e00729c9c0eb014d4e460ff826ea71f1bc42bc538d88ea12f29c5c76310194e2618293878d2a4db29c2c55f06294c8e2a386cd26461b6a9c1c5ef0d9d4e06182936ca6ff08541a8536d87964db29bec5e104514dee2a881c4a6eb0f749ba53798c920b329bbc6a50dcd4dd62a8931ca6e713e459753719006438a9b7c5bf04214db6190877326d7202436d536987a2153c30d86dca6cf07fc19c536587aa4cba8cad19506a14d8e34886cca6c310e42cd535f8d0a0cea9aec0c7038133163538cc4a6b7018c00e53138b164c4a64fc68d0d1e327a9acc7d10d1a2aaa9a6c55126994d5e18a868d102a428c8ab535586da1a9c18a868d0a024cda990c26726414d4e2a390e2a6a30ccc31a534f80d2443a9a6c6ed235d4ca61fc9328a6970fcc373909d03a54d260a281b6a68f205485190e2a68b0cfc9a1c3af05554d06203933f87520aaa99ec5470d1a1b6a99dc68d0fa14ce686786daa66f1b3499ac70b102d4cce8678314a6631ea425e532f87ea1032996c55124b54cae35586e6862b0fb435386e685370c5414d532981e6423a993d0cf0dcd4c962ed8228a6471c2c4044199a6360662990c03901251ede3db8818a63f202438586d0a63b031c0e3531b8e761cca98cc2a9262f0a1431553158b761a64989c5950c55082e021820aa6231544878530f8aa2071a986c5b1255d493622f924ca61701340888074a6130644956875100f9429e03090a6a60f047403e44c58ede1e9426253058262138a981c0630fc14c06012811722ee4b8297fc11900f94bf62e785a525f7198c2f952638976498a400c06310014be60b886fca5ef008c2249294a5eb00fc10752f3862e07d2978c75f087e1c6403c52ef849216bc18e80750ea207ea964c043259148de2d89236a5db15a485251d9807a4762975c0430b860cd410852e98aaa12ac91152e78082) (ReplayFast.packedGroup 6 0x6bc6e3912122563732887c021245201e4027925d221d374e12b930125b60134027925d1ba6443e2468d7e9d63047432782571aca376c6ab85a5004a3aac38a871921fa446c3ef81fb1d6217cc6b085cb0b9a11546b88d4109b6456a758c3111aae00942d284230d2218d46ba4eab80f2013c7554ddb84ae06b40d781e90b7e448400e8d61003e010c6a68ddb03f23aae92e8d509bb71c5438c90fd0fbe498c90f91731aea35c42e685cf0c2235e46ad867922fd375e24681248fd7092c97045eb89b64462024c003076a06b41d181af009217ac68b8d2f0b7a44841548d2304964b6c69e86111a92199c31647e1835a06ac97f818d0fd517ae12b8003035a06bc36186bd0bd644846a092271aea389c98092db00a201347508e4b0fc236726a0c2571af238ac98092db009a3a942468da08bd739e49138e7c8093000c36186bd0bd6095c02445eb9a82489c6a2404980061b24755804921fa1f6c2f5866322e517ae00186c91d56012487e87db243e1e543cf86bd0d8610642f485eb0006376c6eb848d023a04949fa84a69baf139433384691d6248446eb4eab8d7a1b0c38a871921fa1f7c90f8ddb221e199c75892271d55443e9ff912b1ae9376e75292271d41375e6ed92691af9012612b802708321e3c8e68de7221e045c03c804900a206a472591f51b59012688792ff031a06b40d781eb21f6096c6eb80490039375e0d481ab1bad443e0d48d4d23ea35d26ebd10f02b60ccc6eb53ff8b76489c90d8ea4a57b18448bf5269831a4bfa92ec1ad035648d626e817ca3e7081c154519f835a06bc8cf4e9b887e10b2738c241032e01ea70fc1ad035e47ca2c7c58f0c6535b625c8bf2939b16cc3f1c6650c051d6608d847d139112ee4e38af3015e30ea001c0031bf107e6027818500e9000e1d183b5055e387c00184bb1a3e07e401d8ded006e00e414b85a9090208346d48661023631244e48085178208cc6d685e124b908363f1820d010e1d623f1c0850eb3046c4e4420d841a30ec01c81a915ea007c5e08a69028a051c21287990e0e17c40fe8e1a841b00e401b820d0baa1d648de420d83522bd41d183b1067e083460c475983522bd401b803907460ec41368a69066e051460c41f9803e0e8c1d88d17007600e401b8d611ada355c3ac8d690baa07e49ff87e308ce46f41368a691abe0cdc1bc8c188fc735346b08d650972310a0fccd4d1aae35841d183b103f11d6612587bb0eaa1e5c9364641a4d2108225dcd53022e0a5c03683a3076a0abc23f812b139108360a78c42800b10843c980788007387c00783a3076a0abc29b852f0756149c29987cb0eb20b340018231000a092412b825309760ec42998d571ad2357c2dc85db2226083225dc5270a6e387c29785330f960ed41d58759059a000c11880050492095c25d82d107460abc08b93ff052e03dc4e444cb8fd21e5c210420d8b36083434144bb801e0ec429980470996386a002c00304620ed41d58759059a149c29785370a661f2c70f800f0762001425d84190eda092c69b84cb8bb616dc889859b257a1a0a25dc0051a2e0a5c1d183b5055e0eac3ac82d11a5e120407b8e9b139100161da83ab0eb20b4407b8e1f007235b401d83a3076a0abc1d58759059a000c6fe81a90a5e14cc002876d1ac2092c1238e6d1cae48d489691b31cfa373473484e309962be462280af139900161da83ab0eb2387c01c8d6d0076000c16682b50caa08c49ff800483f335d419f84bb063a306a002c5a90c1e18943f187ed0c8217248f64003876a1d6415a8e1f003e0e8c1578003000a07e43b682950b5645443a987e71ce234f401d8e749ce31db42d582950c1e19543128e9b00764ffa0fcc3a3076a0abc15a800503f239c474dc11b1a2d39c601c8dde83f316a400f81a9052a45443a987550fce1e5c0fc8d711a7a120401b8af51ce210920fcc5a90832183c32a8e9a800b007c002865503f2345c01d80391ac235b46ab85a905fa4544902d11b0ed107e632a829705fa1da43f2911b0f8207e43b6c76d008e00ec691476d9a5e00e470940059ae234f414b803b1cea12045e080851391000e3ac82b51c3e007c0018d6d280216ac8a887530ed6047433082fc80070ed41d58759059a387c1d182af023a010c0d781ad22420ad400f81ab0006001432a9205281a0a5c17e87690eda1f9438c87c100ea36d40c29409a36e3732902c655035e06b489080790e2a1c5c87e876b283100166b88e75052e12045e0820504b6306461383611cc1000e0d781ad2242000ca04800500fa1c5438b90fd0e421daca0d8d71240a39d2a0dc65528330bf414b8d610b524ffc2104005809e06bc0d69121035650640bd86550c1e35446e6829709020012a0ccdbb03224b5c730540980065034a049413888a39d2a06c4451ac1502632a829705fa1da439093ff0175500600f8d6d1aae388c08b865505fa1da43b687e50e421c643e08e13008a36a46058075000611fc05d4c0b835a06ac0c287eb82f6371a3acc7591bbe1fac3ac8c0b0462502c124824b0456176c69b4c0b8fd6347c60587591bfa35b432a81f90ea61dac08b82fd057a491c6f153fb8ab24f9a605c7eb1c3e1d646fe8d6d003e355c68b85ab049245443a7878d248e356c02891d28fd7354c70f803b07460ed415787591bfa19543078d6d0fd6302c2d581f90ea6))) (q (q (ReplayFast.packedGroup 6 0x181e0d58143034206b41da83a3055205ec08e852f0a6e123c3b68d530526181a3b6cd1b138d1c8e2af934a8c0f1c8c08e8e231c1e371c709865b031611f496593068343000c2d981af035a050c0f5801d0a6e0ed41d181a90a5e0ec48908457008a0aa42478607023a1db40d0828f0e460cdc5428d1d0526385c3f08e231b521c5c32d8c0b0f3e28a405b84a49a3b06a45798c1714ce05146db81971b612a161d183b1066e355c6a68d5f03220c5c5424291844e03dc4db428f84c643ea0d0c1af035a07ac00e804508ae44842f381a104c64afa0d0c1ab01ae179c0d083a303520ec419b911101ee268c4c789c713c627bc1e4830507e6157c0e9874707360a3c1488d568edb000c0a183a3076a06bc0d691210552181c08e84570ffa13240f5801d008a007c2f3876d1aae353422782491aca44a48dc8d791aa2013c096818503f24bbc3898d750e5a46f40ba8263068e357a3b6c52f0a6e1db42474d1b81ee491a3b6c44f248e115c0d781ad03d6007402291210b66179c07b8d1b1c460a4c948876c9a37115c0d781ad03d6007402291210b66179c32d876d052638bc3f6c66b0c051db62d989d10cd61db44d68249257e385a3b6c3a307560ec413183370812270c4e089c506b6399a303c1af035a07ac00e80452242106468b8d3d0eda196c14991eb1a360e8c1d882631a560cdc18b8c21056719ac6a44143876a06b41d581af1a6e050c68b8d270236376c6b68607059a34f415e85d10cb634748908d2300560a4c17e87690ece446c3f682b322a134766938d171a5e110423e8d33225246e46a28d1d069a3172303cd6d087e34dc2ec86069adb376c0a18d171a6e176400185b3035a06bc71986110cca3ac40f49121003a34bc02186070c5e11f468d845b040235b46994eb1800634dc71986650c2216cc1da83a31d2b0aa43174e339bb6050c6938d171a6e0ed40d683a3075606bc1668d3d057a196c719912108ae0aa46918293181138ce68b8d2f08fa2f34637860118f5376e0a18d271a2e34dc00185b3076a06b41d581af046208eca058d2b22424b2495b8d2f1a3634cc23e84b924de0b3469e82bd18e9050e0018d370b6606b40d7811d028608c411e82532816356c719912125924adc71b8dad1c7611f425c812b1419050e08e8d37000616cc1da81ad074606bc0a18d5b00a24b3c6ed911900f21c4c3c691d31d2a35c26edd2cf0286356c028811d035a06bc8908ddb1d6235c403c917d23a54b3e0a18d5b023a34dc0d681af088a113c6b08d652242376c8eb91b91d6235c46a68d51030a23a223ac3110c69050e0a18d370bb211d26edcd371bb6000a23ac43f0a6e0ed429783ab035e06ac30382cd08ea123a934ce130cb64b3a90ac4451c6d23a6028921523a5181e00185b3076a06b41d181af0c221994317860705520804a084143823a34dc00185b3076a06b41d181af028623a474ac6110cca18bc15481e9003a080493748e9804217640d681af11d207a400e80431d2a014403c87150e261c5c87e878d0f3e474c73a8dbb08fa498c20f8ea11d12116c962864f09493a5647481af035a07a400e80430042391c71b8dad0cb611f4965807d03f2064c6e591b91c7523a601088e91c6e382c9868e53a1de4882474c02100a201e438a871322361e348e98e23261a39d20a1c11d1a6e176400183b5035a0e8c0d7912108ae0aa46ed814300a223a20a1c1af035a44842d9814311d3391c705865b052631043358e528287008403c87170f3e1c4c3c68715223606bc0d691210352078c8e98e23052607d447488e715e600740228dbb0c06050c32786fd015612926edc66523cd34de02483b5035a0e8c0d78d691a6e38fc08b823d24d23a546ed8e6d22420aa470d82730526375c4d64ddba4d23a54028823d022e008423e844500f21c5438990fd0f1a10842be87bf1bb549a6028823d022e00840d681af0cb60af48e9875d0ebe1dac38c82fd00f20a4c2228e1b224239b290dc121135d47d60d681a900860cbc0ab51198042009c6b051098e2a446c7558e808e4709241298e0e81771c8c05d4eb1804a00846ab4eab84924c326edc48d1b25374e165864c8093000c024843f142e35062de8426942f11442218d2e88eb04ac08342059d12487c73440499d62347c12b80490006068408e82051aca198c6ed8d570b4a009475587150e2e1c6487e879f0fbe17cc2e585cd1ae2350426d915b08aa12346b084a7094a0494211853d08ea4ba450b42059ba6000c2df8eb1243606bc0d68dd322423ac402485e90cc60814734846908fa33f2102cd1f023a374c33181af035a07a400e8043224207c47588257000649d46da8e752232172c2f985a11cf2081409589bc840b16fc10282012211443e92e8dcc9ba7347c0248ddf1ba647d2758cd1f0006012475882570bd206b40d481af221e47d470b81e9224200747348469008644ac23e8db70f322cb467c81470e364bfa8fac25726024b6c0268e89091a363a887c0030092347c7588dd31bbe000c68f80491d62443c327811d1ba6095c0d681af03d2448400e804324ea39d46da85cb223217cc2d091f51cf1489e2ca8632a3eb000c0d781ad2242489c73e86bf1cae47361988634a23300843ed87df21fa1c640fc925d2231443e08e8dd304ae06b40d78667221e1c5487e8e2f224244ac7405119835a) (ReplayFast.packedGroup 6 0x35e488f8d689a9312346a44d699c2636d42df8dc1054a084c19782769aa70a340694d49835206bc6c18d23854a034a4dbc5a30841037e106800300da34cc6fc83b5075601ac03282cb01be460c13981251a2e26bc69189ad05b626f23f7ce3f1c8e487c71b40df80da000c03589b704ee0194034804b001208343f780df08a2364a06fc43f00da34cc6fc80df21b6285a06fcd691b9e38fc6ba80210136037c38991f503f236e23f7c06500d201ac0258d330fde35a46e78d931c7e35d46cc47ef80ca14dc297848f002a37e430885bf0bbe166c032806900d6012c69986631a9236146bf8d4b0b9e008403c87130e321e343ef87ef0be636842d086791b3935260358d331a921c4c3c691851bc535269148d52936f000c032806b041a01b46998d491aea11440328435024a26da6a4c3ab000601941da806b05960834036921a9a6737e41188d491ca634cc7198dc100d6000a736c43f223935262ec8d489ccf15d43774d499a9208c46e080030b6610d43044e1b8b664ad26e0c03f1c3535266e082312816176c73387ed1a91399e6e0940b046209242ed8e2f0fdb16cc3f64e539b82347a719cddf04a237d270dc5bf054a083a703c11f000537066e08ddb801200d40014dc78b664ada024c1ad035e01226e0c05f1b8208c4049940308be501a6e0c2310b7e083c1528db780be000a6d8c7932449366601092290136037c38949e584d24ada10cc23d0576062c1a1930b22fa08624e0c9c1016e27926bec3b5074606a40d780cd01a200fc1554d79835a06bc0f5806b00391be62d8803322ee45422c1c23700f1037e0f187250f1a086c10c80df0b0605c437c4d718576276a6b6c55f03a535962cf82450be535862a783d10db9355e85084009a9b01ac1134d3d9bea08fc6f14d33847a095c71f4d238cce381a68bc5370a5e123a571c2bb135d2a162af9385213a44ea3f0c7eb0e57481417e441f857a48348e941518e560542106c0031aa6043408b8d8100b2347a0afc0330b62057c98640498b1a0072001c049083e07ac69e83b5035a0e8c0d483b1035e354c08d800304ca098412e82a9003a00dc0428089066e349c1068443150a36d44c2896b028a2702106ce6d1c360a4c3ac415fa1de1082001c20d0006107c02481eb1a7a057c2f0926f0456354c08d83b5035a0e8c0d7801d00720aa43f08ae322561e6438387eb1bbd2b8e01c81a9150a35e46918bbe8fc3198c2218649150a35e45e2420d8006107c02481eb1a7a057c9378d53076a06b41d181af1cda11f400e8039006e0aa470d8db9052616c4106415f8092107c0f58d3d035a06a468b87e10462098412e8ae31aae35a46b88d611abe00cc2d28443243e1f6c88d81fb22820c446a6803702bd2b8e024841f1a2e1f8412e83a3076a0aa408d825d03d634f429b81ad035214bc0d781ab003a02140448d27091e041c15a8d7d0eb2110c6b247e18092107c0f581ad035e1f84024841f1a2e34cc0f58d3d076a0e8c1d582a91ada007c01b8227056a0b44571811b1afa03dc3ac4d7d9cda384c73a8d7924d248143f54ae39ad235842218ae29af339b41258e129adb06b40d7801c9a6734cc01c94169a6707ac69e8a851a66110c6b48d658526386a699c1eb1a7a2a140d681af003a007c01b8ae302360a4c23e8e1b206a49aa571c1a91aae35a46b88d4d0b62092c33185cb23aa487c25c87db1aca446c22e81fb029e2b8a68bc049083e000c2d982650bb635b2542ca851ac11fb63358604883f012400183b507460eac0d781ab0fda0aa420f8d331af20b340838d170462501c2d992a29adb117c3044d17821235b468b8d529adb35b49fe4d79891a107a699c41f091a34ae6f182bd1bf9107e1d183b50fda0aa402480031a5634cc6cc91ff280e35141498d750fd61d543cb841f2256505220fc11b0b7a00ec69e8829083e022c2164d759b260aec71f4d459c160aec6c14d339a560eac1da82cb07461fb415481a91a66237444380b7120534ce695811b07560ed416583a30fda0aa40248003035a06bc69e8d33003a3514a038d6d0526384c2218e1a9adb26fc0428bb69a8b14dc2978d369a7b06b40d7803b003934ce695811b07560ed416583a30fda0aa402480030a6e06b40d4852f035e007469994071a6f47fc2474d339a46349c0428bca9a570ed41d187ed055201240018537035a14bc0d78d5b1a96355c119848f1a66007401d8d611a5647fc8b88d689a670eac1da82cb1ab6352c08a82bb024e20aa695cd6123fe110c6b44d27940a263c05b89c69a4702240438d1d930626e405b89ac9a2f0a4c6ef4a858526384a3f6c1af035a07a402487e1807200723b6c3b5075606bc0d58107091a0b3220fc1ad035e233c00e429186322ee20a1c5b30cca452a024c049028637d20d0c4451ca63aaa0a1c14300060ed41d185b303421844332926f04be3a520d0c143051e000c2d981430bce0a4421f87ed03420a446a484451d010ace22784451cd10a460d081af035a050c0f5801d00060a4422d82b30eda19ac6be8e671d22094c0cb93070e2a442487e8e811c5e11f4021841f1b811db60a185e7000616cc1da83a30ed90ace00185b30286179c1da83a305661db6302825f0c0f0aa431842918342000c1488d171a7a34bc32d847d056633f2148c52f0a6e123c0a1811d0c0e097c14882531bcd)) (q (ReplayFast.packedGroup 6 0x219e1e2933c906f153c0dc47e38e86203c99e47c380c608ba3b6c76d091d1e6605781b88f2b13e4670476d80ca466a1abc61b0ce1084e01f82a504250d562dd92bc837b0d5c1ca835480ff00f40de807f23b11cb6028927e8a6f0114217452f80b6448a293c4db0d610ace2dd91e0828748c410d401f803e347c15981430757016470341439bf2050c396805f087e376c29b81ad0a5e149c0d78003085615d46bc801d091e37b41d583b50596110c2208e831b1e38ec33282bb120e1274484472d8566376c69981ad035e017c396801d1b020eac0f593f312020aec6f1472d9bb606b40d7808b003a0eac0f593f311a2378c15d8d80856736dc6ed918c840b16c410241438566376c02f8003231a0acc02f845d1bb606bc0d6801d000637e42158e1f087a137439685370a5e047c24781431be91cb66f681ab088622f448f88670d6705ac6e1420580660812159c01f1a3d037e01985b122a1007e06f8df90a6e14bc00f800300ca20dc247404b80ca1db200fc04b087e37e4215801f1af2037c1da81ad075606bc3598065091a48541599413003a0b3415e912911f21a9c70146b3809610fc6fc80df0bb216cc3f18d1680971cb400f80df1a6637e46bc91f100961acc3b681091a9237b46bc81af035a00740f48795004e01e4389878d23a612343e147958f3238da359c01f1af21acc028804d1b091ace1d5801f1af20ed4165811d035e06b4025801d03d2467c39680df1bf247c469987950cca1acc6c58e371c260aec012890100f210c4389878d246649842e98e7c8d6734cc00f8d7901be37e40f48799004e01e4389878d0bb216cc0d481af01a60a3430186f90862351410d85d30d6638aa3ccc1a9035e1e64705404b8e5a037c6fc91f1003e35e469981a9035e012c41b8d230f2920de2ec85b30cca10d43014795823a1e543e1c1a9035e388c73a87999aa61be23cac1a9035e196c6a9841f1c161be471b472d9bf2037c29b852f0006019439691831a6d1cb6699801f000608340258df901be16cc03683b5075635e4034806523de0b2c092911900f21c543e1872d1ab635446a582191abd1cb60d5872d1c6e372c6c2841308fa026c41b89a525f227c2396c7990e5a37343ca8d7e8f8737e4134926f1a2d1e6672b8d890f2b11f46b8472d868608646c5847d13e10a3e12f8dc0840b10848779150803f0024001804101be37e41da83ab0bb2081410a801f225246e422d89cd059a0a3c2228dec851f08546958e031b860d3462d401f80a2176401f803d0082007c00780091bf216cc69982b3051e1cb46d4811d00f21be4389828d0f1a474c8ff8dba8e5b01041598051007e007c6998df90f2a1c5438990fd0f1a474c08e872d25ee385c74486f9051a47fa396c03f1a6637e42be85b10436388c15a872c8f2b047403c472d8c220ec6332864c851f0acc0288d331bf236d47098e690e5a047491288e925de1c4c73a8e790f1a18442cd86791cfa174c3df848d1b15081608e8df901be002400180a9007a00fc1028de30f2a010400f8d330f320a3c50b819300fa1c5487e911b0762395c9698e0e876300240018041007a00fc1d183b1066e007c6fc87c31c26498c7138e2f0cd64c523e1cd331bf21f0c97992c1051a39e47408c0b8cd6474250bce691c2e396c3f7c5b126111f0e2d892ac8f771eec4b7814713111eee0a7814912c91e660048003007a369a3cac5d90b6614dc1d1852f0762116c4e68795091e0cdc06b924701ee04740d581a9131e268c4f1855f07e60f240e987470e7606e42a48a06840b1114102479584c64ada102c009000600f40208db51c6e1cb408e82048e5b064c3ca8e68840b0024001803f0082384c01e8db501be10fc00f8d3305661fd426485d9225246e473e8dcd009e07e409692ef0e2639e439691bd02ea098c1a38e5681bf01b46fc80df040a10fc2158a171be91e560c2910e840b08146fa471b8b7a01042174707822201e22f5c0510fa9081606f8d331ad21f0c0048041007a00fc3f7811d0cc61c6c24687bb0b46302c90f91731c4636ec2e693091d4a398411782b5040a1e543cc876b0e0e0bfc0fd83fd222d081690f92630f1e3a842f58204981700240d587db0fbe43f488d8719084601e403e804f181646dc6d14c0b9b42302a3ddc1ab1c2636d42d28e750b9617cc3ef871903f2502238dc6630082047401f803d1a6637e438d8e131b6a362c2d2804d00f21c5438c911b0fbe07ec2f9831d0b9a172c73c8e7d1b2639d238dc663023a00fc01e806d1a6637e40d4871b025203441468dad0e2a1c6488d87df0f76487c8b98da90b9a498c6cc4dad80f201346c0471b83561e6438d8079009a013c8db8d7e9b4305240fd4d999c4638ac7138d938c2219e42dd917e8fdf047406f87c3007a00246b48d330fde01e403e8051009e36b46e5925d032638ea3f7c0df0f8600fc01e8041001e35a469987190fbe364c6cc87190fbe1c5487e8d331bf238dc3f78dad0cc618442ef926322e6392c2e685bb1c9e19e42cd4d999a661c643ef92fc9b27384c7058d838b4635d633185cf0be51f0e6bc8d6901be34cc0d481af01a6463414681090f861eec3aa871900f235260288de28f8746340848df9035e06a406982a5051a35e46998e0b0cc6014420f80791c461c4c3c687c31a9135a606f806d1bf2007c01380250046) (q (ReplayFast.packedGroup 6 0x2f94965926196ae3f7e35387229e8341749fa81ff1fbe0f642038c6d1e8209e42ed911100c6019c0eb8b9b01b240d608e8ebe9e830f642038cbd27ea07fc7ef8c6d127a042402e8aa5206a2e6c82f80d902d63d04974817aa06b4a0c93081ff07b24ba490b8569206a4292930c1ff07b200dc01a9260a06b4fc48c59034a7eb0f6420393f518d93f7e1ec8407197a0f642038c6d27ee07fc138826f02122a941b68fc505ce0aec15e8cf71e963f7c332860100b24b4c9fcc035011d4fde1ec840727eb0b7c5f553f38d2e0cfa9f2c63721361b929eec05927ba02329d0c3d1215a1d0c9d053dd8016041a9e5d34916ed4ed69da8c62a76f12cc29c41738aba0fcc6bc8173257d4ed666e931d171d08d611a824d04823eca11acec9046a3b1a12cc2590486090476842599f9609647644ea587e24dda0ccc3d1033242b25fbc3d103623a9486b8bf6a693085c9a452958a9e0f4430d86df252a33a298ec3ef26394ece1b68aa4a72f00d4154536785020b2c87080d70c6e42746b6535f81ae4f72104c20911791cce3d38732a6b70fdc203422d85a208b4165535780ba47b29a5c22727a6019c0eb534986d63f129a1d0bb24630304918532b87ee425a991c6370ef2205c372505d87fa417298ec63b262b3aac84ed09d279d4c3631b86e4a6131d2c40c9384a3eb0a048864e378c5238da82ed05d05020f648fa81ff0556186c1e2920d07ce10043c287872136428c36e85130a961b9c3538ccea21b0fe4886530781920aa2859c4ed21654c060b58352a5ff058c2085261a1760ebc19b505da41a41741e284010f0e428c1719260a3eb0e2c8fa52fd8abe44ea97cc54b08fe1b72979c3e106ca100295bc0a90c364ada977c6a70dc945c685687d1027e45c2974c30902620cda972c3c50db54b865b48eab181d4436324910ca3bb477475552db8dee3f9296ac6a7276d0b0616086e4a5a707fc15652cf87861e62965cbd301b22d5a727cb69176a393c56b52c39ce2206a949d29318554afe84e81d0a57b07bc8c24bf7980a396c5fb529187ce4a4288ad3cf222a35b295bc6dd255b435c41b52a3a1461cec2a788370dba02a430d92a6a52b20343868798a5274e145b44eab8abe3aaa948c803101e35c473851f58de647d47f251e1a3c23212931cc0f1cae2c12080d263185503ee08080fa8733153c36e42c187320b041a85289a1461b7293fc03f0d6949f60d68309215d47562a783d124d206da07fc0ff23a949ae3468501264549a686b87d0a4c7395c58e51f586fa47d2930c86718fd497658e8799199d48ce103918ea463032400e52298d2e0ce2910c0670455486e34b833aa42b054c0aa801ca41f1a5c19e520d86fe0d9c54c51f586ce2f928f8c5c30d2d47be9f88410a3c303645da51d9875e0e8419c51d581f2007285ac411216a06028e8c3390676472e021820ea33f1cdc3c5518d98560d945374c478c42311a59bc54b0a9e2cda30cc46f0c314616184801ca307395c3a1880f267633ba6afc05d1abd45fe1e7854f1cae435c36e51778d1a4ed28b8c685067d452e166910f05a144c60208468a243071488481c68513431c14483baa2330b8c1778c0ea22f00fc94e505d87c64172887c06323d9442601e80cea1df071c0e2803d0d6943460ff8272a0bf44fc8cd90baa0bb0f846315035813e42ea758c30b07753aae06c81d285630ac419f4e8387b23a0a752cbf70f322ba2750cd5722753a5688d81f69d2301741134e898f0e428c744428b814a0a2a744c3c5267a344a741c2ab1d030c9c1dd4e7d85ea0bec6024e7986fe3f9273ac3e1217d39c638784009cd30f940e941cd82d60732730c3d903fe285c19f4e5b8c3e4f2a72bc54f27c9394e6cc820f007211a2727d0b10a9e435c9f242b1875e0ac2321c6430c8a166a723c3db038938fe0ff82789c77159c2474e3787b20824719c281055523a611e88e88433014410c4d658b9e3592717c0511ce138ae12593009c4f155c9ab4e23847e4a4a70fc443241d385e22191709c270fc49cb41a1804a0682707c0ef05a5382e2ae93f883f3008c0fc4e0787924d226fac3d926cd37b601792f280d701ac93e4de3805648826edc0312529373e28191ca8e3b015493044ad882e1c720d3c417095902760d3809c8e07069c381430783ce0c1a13fc1e504fd364e1e68d929b0b157c6c24d7987da35e241bc3d1106d373601992c29b9701a492e4dbb8062498a6dcc3cf276536de1ee931c9b6b01149724dad80d24b526d4c23f2309368e1fb908e9b43417c35b86bf0d7a41723dcc1ab0f71077e2b581de842716fc10945378b8214da6ccc04725111ff603587fc89c70fcc84f909b0abe36140e8869f02c6138a6c9c54d27ed363e88e842b0551362e2af8803213e426c0e98d89857e4f3a6c2c3f30dcd36061e8854f0e76428c0db935f0fa135fe2a3814707a206da6bcc55b265535c62af909f213607441a386e68f3315343cc41df87f204140ef4d698aae15ba6afc059059d356e323859b0da60c2c85746478446191c8704d538aaa150c2b7416182c207421a4d09b0dd21b9428c83490ef535461d48d4b873a0aaa0a8c09b005205426a4c55d02da07426a2c3ed21a134de2b28d338dda15da695c56b1a4703d48524d178ade44c43734a17875e0e7c0ff82aa923f0b34168809f26b522f61ec93430671) (ReplayFast.packedGroup 6 0x50d684d9435286f18dc9e7543587d6069484f909b1ada0d2c06b877b04f60b421a5c3ed0abe36141a581d0a8671c8c56b4eb18da63ac2a18c03d007e0cf2a17d42f17860bcc602542f85d60be4629464b8c960b42984ced11d9208e476351838a4611c489051198332460c9848383223150b62808d0ea85719e486e8696a8531a9c7f154278f6e1332a12c4af0a7146368c68c36a83b1d24a0dc73503354e7619d941f22914d86247846f26c14d6e2ad86ab1af213b4255816f27394bd6353941aa527507c97a8336a307460ca0e92930de60f6c9ad5293a83a4a4c379542390064cf2a10c6a724d54a4e8c183db0332101c1ef929305b208baa0fc3370b860ceaa0ec199012e4462a09c0690301446688c941318d905862ae84ed02c1506e1b6926aa8330ce42df91d0a82f09c413c805d2221505654c92951491504e17182d9186d504640c874b1a91503684d8d84a307460c582819905b22bea8c1d18303324462970c06102f50b061f4909b0eea0b043bd526380b202328c1c19924c6460c61b526387a6498c9ad92e0a4c706649318743101e4cec63f54098d4e2c72a03c37f1d95500e85587d0a79711ec6e6536787ee42929a5c14727414d0e2f186ae9c9f4d0c1f88e4f23ba4c745a2534396d24c746295269a4d2395a970c19907e20b64949d2e10e9620649494f8f8e863e3a98dcb0524d2498a8eed1dd1cad1d061f481a30e8104060808b8f07f71ce41f8909f1d55096612c83fb1d954c2698482d905be2f0a984cbd305d6303a96ac5170f4e130285ed0bd08014b2e98d819ea547152495152bfa33600248c74e7d9cfa2fac17c8cf6a56f15241e192a3828e06da94ac0d91fbd192e32591ed059549f684d9384a4c31a9c3664c8387d24b52193c3d9064e320a103c3d9040e4e5a82ec5e10c99089616f82f9190906660cc822507ea417465e83f917362a1455252318182029a8f9c3d10f311f0e32482ce87f7095c11e903e844f48c43a442258332417411291f324c232f41fd822704c21bcc3538edb203204443e18f54a4c34a8c1ec8199074e49f40ff8337075242ec01e82ab1bea1a148f9905d044a24f494a8b2902a6030400e806324c14a8e0cc822507f549f68f9822503320fec113d3d3044e4986033924aa4bb03ec9254f5787a242b27a1cf57068e3d0a8f9d05d044a31b43798cbd0d4e40647ea82bd19de404c34690d30cf2405a112c19907ee08941c1834905be08be6318b77150a29f2112d24703320ea41ec8225045e07fc15582710cd6025a117c22f18c60b7c5f250af963a0f4492e422f83320fdc1174a5ba74a186630c859a845f04549308fdf2795089637780968333089482e92cb033218dc5cd822f19790666112905d173632f41f6819905020b4406b93091ad905862558160845f08bc0b58aa4845f0fcc2af92bf279d08961ec840d044a08bc95181eb03320a041ec940114b6178493e891f05520cbc0e04a5b845e47cc0cc4225a59608bc1c192a303320a0408493430bc208942ed857b14b6035c1a492b700de347c85752b7a56e29229a1c3d9033208bc20691f387060a048f9914aa4fb054c93e85251c8d4b2e8828198a15f348476890af04960c9c7634a5b87b24ffc52d4cd98d4a336295bc3f31ada1d1c3a5881916ae4e1458e52a387b210340cc90e123e71924377517187e64d9a7a0cef1047e3c4a5abc3d12545296e8f9808c845f43240ccd05d1e82066452d92b720ba3d040cc8a5b197a1a9c379901922e208ba52dc3831d22089c033934b28110d265ab8a5b150a2f920ccd05d03320d2495bcb9b154a2a1465e52318e6a06721a4d05d033231b416f819925960d248b8d05d197a2fdc2b486a70d6240621a4d05d03322fac965819920ba32f40d58c6d127a0f6435383491c12406459486b1280248c42b483bb08220a0c9f8434987a20fa40ff83d91faa4adc15b82bd06921ce44019170a59706643795231875e0c249a14f8f901e1b7a641c29f077506667a08383033248c4a018c8325962f4c6318a7d16ee05ac7c882331f1d320e02d92cb17a6320c53e5403a4620f641c1832728064b2c5e98c6314fa2ddc037816b1b86371476283bb00b20a7489e540380b64b2c5e98a7d280e01bc68f523187b20e0c084923128065034154913f2279503608493ff28134b2c5e98c6314fa2ddc037816b1d89500e1ec8383246204241038327011a4b2c6318a7d16ee1acca035231821204dc8db817b011a06b49658bd314fa501c641c06f1d9208cc7634199833230062b58bf788220184852419983563d041c183d902122fdc0cc8ae9280248c486383bb2316054c0e094030506500408483d915d230049f88bd314fa320c286806f09ea3b3aa00c3d902aa03240e04c0185064fc428682df14b62f9460086a909ea1ac47fd4ae9811a4ffc01b81c083334a0c7a0838306b2058c5748bd314fa2c140378199028e31fa574cf4107060d6416f8a5b17ca2ba41e886a72801501e5e98a7d00de34841dd829d02363ada918c11d1a412fde7a0838307b2103408481ef075e0c2c184832705560aa4a01923117ed500e0d581db03ad2fde0c0843917ed50069358bfc97ef1fb49d2915517ee2ba29ffc0350119095669682551a714fde17382df18094ade2a783d1075e285c95b90baa7eb17dc2cd52e9a27e466c15752cb85be))))) (q (q (q (ReplayFast.packedGroup 6 0x40468681990e82025c1ac822f282a526c336861b262a3aac3a390a322990e6e13e83c707354c565c783cb0d1e0c149dc86a70ee6519a336c1991a1a025c117941529360d643a0866d0c02098c13693151d561d1c3a490a30ef25284a51c6a726015286667949d8a96438a98ad49d174201c415e8ef08cdb0664a4d866d0c6e4c54a4e549f8d1e1b62a4ecb8f07961a3c35394690dc9526e5c08a85191d4c06182835f260150461e586dea76b0fcca089376a6670d7c1904c5382020664a4d8c5323c3326c5cd855f197a4ccc9a98cee98a7314c9b291e105ce08ba8f0d3b523c23f7c5da549b9a1a33dc24d8ce89a1b0f5c9394c538c62403c623cc530c3e311a629cd0d18a5432e1e490caa7eb17f49fa549985521844a4bc5bf0c5551e600c8015020d519630d82aca8bf1a34656532387a2517a857c35b28d531361fa83d528f104060809323033242bc1f98c4d28ca2c3c64d8c8f07a21004a3dd093270951960cc8c4d215e0fcca3d83bf08021e143c3909f21361cec6c286a728c951ee594934719793136a3d8c4d193551ee1b98361197942be56b8b81173642bc1e483e7080242aca3d5465971e51940868d6ca8ab0fcca2a52418a3e4902a21c3e7288552562588682a927046c7915465906e2c7275ec11b023a3af2a31c54f28e550267aa81111db54c8e8829462a32b1b4c18683ba869f005c00680cc83bf005c0664101a8c604040cc83f503be0d3c5878ad707e645c458e9409042a0c141b091951b09445684f909b22290d3e1ea83f5033251e41a780af17510d3ea3c92ad28f5077e080946303320d3c5878a3106f22c74a04830507da077c08281630af64c8c1a95457820a15ea856c6950a8e05249b6434fa8c604041408199069e32a41e891f30e86203c72d910d19650d3e0d183f5079242b439c946528ae0fb4182834ea15b0f243cc90ad156d52461df937ea873156ca1c42c1860a0b02a47c1491eed52361e58e5aa91751bc86b935290370f4440d547386e242f4703481b902a206ca398e70a8eb07a40f58270a8c70664a318b0f15164d2c6565463a8ea2c1451883cb07e20de43478b1d28120c14a3486e70a261464a3190e2a91300d406654878b0e1932a3ad46528ea50cc1e481a315320c1486094638582200a8cbc16f232d42b60a290aca8c30fdca2ec3d508190b0635382c0a8af2a64a19c54f28ad4dfe1f39486a6bf0d346c2531b8f0a477684d93769caf1a9c72b50eb8c0219d2857c3731735395e1f68361060a06942af8d850e461e0440b80d704f61de49bf82ca9c9f17642cd4c4d86ce323a3a0c3f107da318a080d0eb02021d046268afb05de2ca2626cafb189a0fd458e8ad707e6157c0cc8b0f07960694a048781286609ec9af4c4d95ae2c141f7827d03322c3c1e581a51d561d1c1cd830516391d06875810115ae2c740cc8b0f07961d04594929128c11d0656b8741163a066458783f528c51d067278b04820304040cc8c1f21822034386946f1899040617790eb03320404a2e8c9a8203395c3a1880f03320404a3d83f50e720f44a1a90ae8203477408083050e824c6aa0dd41b0e7951761e8945d07ce432e8658787290f0dcc200547387a251ca875d0eb0332521c5878e570e86203c587933b1959521e88282d926350d3e3ba877b04f6077c0828163059608541a750eb8332307c615836121d5465e1f686ab232e35e2a32c37906c22a62875c19915f630ac60f8a6f079251940a283050d1e43aaa42c2a928fb16fca3e54838c6e1b8aa40c2ab007e08462dc8210a8ff427c6b6547d80720842a3dd0c1170151e614090d5102a1d1c88a54778e86203c87147458e8a438a98dc68f263551d62a78a7d28af515c86054738e76428c856831b0fa151962a79464a8e3176c887546f879215240a781b6a70f153c0a79386a8bb517461b546d8f0e51ae1f08400a1ab0f442a7873b2146435288ac3f3222942be58e8199191e4304406870d215d51a61828815102e1dc4a33c7790e160c841a981890d9951967038e5714dd518e1e59435100651869a98b3ca8bf47cc86b8e5aa8bb1a3c93450d5906e435436e53478a9e4d1c9c2545b808e4a3a3a0c27d079e1d0472b51dd83322c3c62b8b81183e0fc48ee41018202318aa2cc5b50d3143ae8758320a8af20343868e06a7ef0034009808c9f1f153c1e88f8f106d4aae01f92aa844b4fdc1128bd2a8a700fc01e8336a8a303447984cd98d4e3362a06d40d0f09512e280819aa8771a9c99b52f5802200240674d7187da35c439c520d8abe0fcc0e8511987e635c26b6c3f31ad9066688c9105033146369069456869310fc6e641998692066497a8349033246329d9d3b30a12140468053b3957a13f4557527da4fa200a8c6d43b28960bbc5428b9a869346340cc83830691483690693b2a31b51448c68b8f173629241b29452a8af483465e518da8a206648c692f598560bbc65e518da8a206648c683cf05de4bd28c6c3eb186e463453783c528ab100485092fca8a71bcc7f25451a232513e1e99186a89b18c48074d0d8c4634323e1c1050f85512e55282ef14dd512631b80d7059d511e87d82ce86930d24175943aa88b50d440152f5997a2a9497a8ceea8874b0c3745441850e4f32a1fc1ed03d60b32a1ec337283e083aa1dca6f16d22a1461554398d561baa8edc6d523b5) (ReplayFast.packedGroup 6 0xf6c90a92bd2979474630d801e8f97364c3a1880f227119f689c899886530ca402587cb0ada1bcc1e990970cfa0fd48e88063222217dc9f151d18ada1444a6b8bc9296d1f2e194856d23a21bcc1e98407074e0fdc1fa94ef29461f2a8e8c3290ada012c1ed86f3080e0e9c8e8866f2832473e2dd91cf0c6519f633e86b4a3a34a3430491d10b221a5a946c5b50b720ce2194c56d216a0ca28d2c499093e33e427d8aa8a08b08f412b904486530ca4946912308060f4c1fe804b0c9e10e487d856d0a223fdc52a897b29ae469401e939c9c4f0b7c17594c8928f26ec71389b28653448c2018329013e43ec946843900ca0f4c1fe856d009614443278ff7128e29544bd92150d6a4e7601f9155237a0cfc16f82eb075e452ca644ff79d9e3fdc7e4811d00a20af411e916f8ba245ba2a9c55308514a360258dcf0ada144403287f50ffa10f42c885870d2e3b3c7fb8fc91ff23fcc02884510b421f52942d0f70db5447e7f98ecf1fea3f247dc859f1aca009494247838f061e2a025c04b0c0215b488f9122a2930fd4923511f870609e496f91c908d142d61c186f2a03b011ca6d4ebf8d4e2c6a75cd3eb1595345e08d8eb88d9f1c2c36748db8aae345a3acc8db115205cc46a455387b6055402081c083b7150c29e89928097076c21884330916121c2b6912323921d64025866b1d7d012e87d804b07a6019433785fb0aa6101c1d383f707ea528c97487cb82b250f22a9c6b107a615b4201918f0aa642d494e901d27e6056409a8333003652543e5859aa03b0c2480e50b5855e0edc85a913e8eb3448c87d804b0ada47241e981db0862122c24387590cd64a3423485bd008a011c2a99149067d1d668918431001a504c00590fb009615b48e483d303b6019424584870cde17ec8f5911f0806104408390e11d0203443ac52278b16489a946c00d0aa64072891c56d0de5190623d85a90c81447e0068553203a4e7402194eca03b0ecc18593b683b715b48e481da86770f6c95e833b067207a490a41dbaa06076c3378ebfa23e11a20edd50307b610c4032856d0cd647ac74086f32a0e076c94690c9080e027c1fb810683b743ec0d480650806541487081db2246391c2928e83053a3afa770d01d1dd608cc770501d849208f480e5507a3d643ec740929d1d7d5416201832987b606a403281c1038e0ca429283bb218e029490a55038ada47240aa83db2a0619bc234871b0381540e0aa83db086219ac8f58e81038243ec01f8ebeaa030fcc9fd54ff878a503aa7ed4fd133153960f494e4a9fb26046c989a4a9f753ec41582d7105153ee17782e311b953e6a2980d2a9ef2d7c6c98acca9eb16342cb86328b1f161c2c754f382fe04f2a78c99905d21652a77c00b0012041a11ac2351d9609247da54eda2920ce29f9c33f22864fcaa75cfc91fe63d3470b8fe6928f140c27c8946a6e7140c9b954e9811604a2a73c4f9187953960f5826ea68b0f649a254e3826a484aa62c3a7073a0cfaa5fc359080152e6a62837d06ce2d2a75fd4bf1fea0a547dc410f821e3afa740c5071d01043e08781131d6d3c5e02f803901213afe78b81191d7d442e2ac910b03a13a0627794b886570cac74054e194a20d9c52954df9b3252942345031a062537c11c82511dd5537e7708245203940c68188f09046e411252ac5070a062952a6ec5c10d2d536e1ec8041008a0ac2a6cc5cb0be5535e08d811d1d6d535621e85910965530e34693c28eb33fd47938fe7052e1d625a3c2ef168d52de7938ff71f92046c15e89d90922276aa59c54125c952c628189c6977b52cc5de518587b606a4863918507753f3e15f82bb1f9d25ee4bd8c0788622f2627c8503140d2ef65e494b129862ef25e4cc0717920bac4eb467da8a650c433e85bb0b6a19baa59d4b72965534e2c885870d2d53460f494cf83de48a25b6c50709f229125a4d4cf16da0b8c17a8b48a99f266c4d082dd132d2db65b682df169948a62cc858d2451533643383c5217d532e85191388b2b2d345af82eb13410a2e1ed81a90b2a0a2c75854c99812141452f54c787de4feaa62cb4d06d62e123cac5030f29530e16a82d913695306063812aa97f3f247678fe71fea3ee411e844508f60812a5ec1c9003a148409e53f3841e4fcaa5dc37b06ca26caa5cc4f9157552cea5989bf05d226baa5bc2ef05c60bd45db541f86ce25c290dd41f243552d61b689eca9670b5c16e89aca9630b7c16a89c4a8cb157ca58536f855e010c9b747778712025a1ccc3d10e76428c41b8399015251921cdd301060a0e6c3bb54b1879652be70990cf1cb5348e2b583f71a4552b686786dc844f05b411354ab8b861a62a2fc68f28bd52a61c1830ea94f3f141a68f92a60f080498354a580720232a51c0170026041aa50c36120d5526e08182cea85f1a9c5f247498e924dc299ad27d22714a4e64191efa66a1b3a73ec56923dd08961d39292820308940808e7c844b50bc080936504494a0e1fb9282a8730fb4a1c4eab87e23aaa36fc47f0dbd50be080942ea8cf3c8c34e8fb49d131884a4f410182020bec0cc8cb3077e3a249bf461788de185c3e55415878a1b7298ac47b19f9314e02086b48e930f2c160d09b0582146418a467f8bc619fa080cc530202066464d87418d1e18d480b422fa5fa1d243bc94a2820304041eb932f045d19b61e58e56845f)) (q (ReplayFast.packedGroup 6 0xa547994a118c42188c508530587ae070297ac5d50bc209ca0a1c5cf02853ece9848251048a3eca721c3e70a82390a968c36728d54aae2b283f7082110962d88424a5430cc4955519780b6482a8cac059011d460e010823d2439160e01285828f83014411e80788997120401684cb0f8107f601981fca2670d8c1b28a5ca23f017c0495081989e188c6854805900a282c2488a10900b127c24c8cfc884b20142125045893a128c5024ff780ba08aa73ec3f71cf93b860b583eb22150ac61ec81ff05613ae618291969c870f146b488db0f8e1f3c851870f1c7f4b9435d84009c2f1fec9724dcf87e64dda69ec55509de15ba5b8d3530d2a4ea25a3c0631c852cde1f888da8097012c891491f847e385a408c541166d1e0607e9440876b0c34a4a43a3876a007c30d83a3055d1d6601992d08bf750fc48f457f8ab62042145c3ed0f010826030857e80e70f9c9b1404b80e6082402583fd0706100c094848d0256530405e80c3025203c43ac80f705164f4c1ed81a90212193c2b6866f222e47245a385fb0d2e10c47408537218e3a2c71e8d351dc201448b74b47968e16342c98608968f17648de853694ab0f6c19347599b8253d48e7853787b6485495e833e85430fb462c429d87864bd2039c56d0de6082402583d31a460e0c201812b025203c429b8073053a012c3359133233613949508dcf168e162c2c385b50ace1abc9ca9345095e4c1214ec04b025203dc9e980f10256082414e8a550862123421987590cde4e5415093a5169706b48ca4b478b724a82039c04b041204ac29b8541070604a407b93d301ae100c69183fd0c9e2d2ca809045053a19a47fb807308b62d1a039c0731daa3b2424882bd16e10a768aa8d3d053a0cac6c0cd2104ae37da29bc537009604ac09480d70152348c6c0843129ce540a6c0cb6d1ada1d1c39d883726e514de02581290256035c0548d23230615043e395010e76447ca788eb884130824891422581ea04a2104c2250096082433486450c9242046918e3f0456096429b913314a914de71f822b04b2150409480d7169508260258225298215b4379804b044a4df407b80f10a6e08242fb91112721082611285370cd608246c092a1226710c47404d81844a14dc335804b26fa150406b8d232a023ae42ab856f1b021f1a822d3eb147914de025937d01ee035c691822507b219bc71f854129da0a9420394b127a60e9c12c83370a6e2d2c272846914a908262da82089b170f8c6c54f098aae44cc2b7448b89ba4112112c22522ea012a00bc01701a50896891804b07a64df407880eb044a19ac0958407074e4524a298277287a53d490a94f886173bfc2218f08844b012c33785d926fa03ac07883d3091618042fd830b02560894a7c94d12429540e2778507148d539e27785071fbe2a5a245c04b0cde17649be848b01d603c469183d307fa0ca4327843d0256101c1d39149251a53e4a29833b0d0a1a5c33d85411fee2db427185031006539c9f3c3cf0db5005e00b8158844b0f4c0958225080d2d2e2ab8b4b07e64f9aa78c3cd037153b6095804aa9bf4a4489c54dba2722bc2a27cd7917094df6094804aa5130f149445327802200240694c239b26308a97ad0bd0371460e2ab90998a8215ba775c6dd101a1eb46b44e2787ca35226c0c73b106e02a41ec82af075e3602571cd81106e0ebc84c404b80960ca62b691c884535394304404b80960ca47759123289e389c33486451c7e08a47118ae29c4f3bac1949123230638fc1fe804b0c9e389a8c1c32907b23bac891840707520ff4025864f0cd60aac0ff8e269e9b14b429a848e9dd7460c32492f50096388c891838321f62b8e4bd8f4d1f923bac57152f58cd2460e025864f0ada1bcc1fe83831c4d4116034843ca06b260c4dd9327132d40c62f3859a928f156439c909f0c3304540e9430b83de0c2a194c04b065218647118bc88c330ca430c8669009615047118ecf1fe6114481843298c3219243348667128e193c188924704ee0ca230cc61900963a044bd84390862043c06883db2482071c8c192f5203b38ec21e4619928e193c89183fd07a6101c8a48ff686170ebc18586189c4f43ec7fb897b1c47045481a49479c4e192433486670096193c188912307fa0e0c9be8329128e3fcc7a68fc9022a388a194c431086a537c74083289c4f012c327912307fa0e0ca2390fb1c4e10c47408ff694b7407421442858b360a1452d4eeba08a3c2411f8eeaa98f161c21e54bd8aae4e8aa58c3a7073a0ce2a0cc017001a033a974c13502b148ce4cd83e9133d466e0f494bca27f0f641559233055d012e246804a96974fac5a54b478a822d1ca6393eb170d447e9f58b5ca0bf4fac4cf5031a7d627ba72ed3eb1385389e7fb894794aa389c28194b105aa2762194d031223d095612a825304ae3972025d41900ca0ca4891804b21920fd4870838321f50c9e90a81c480970ca489f912307b2012c2b692e920be466c30d866b27a6535c00182a912f6251c12c8403064e14448228d34a833448c1fe804b020a0fdc84b93d3283215b4288864f1fed45be15e916ea9930f0c0dc54bd83da0aaaa5bc73b0f0e50c61f38400a83346945e45413a7d632d29f9c53f0a7a31d25a3d3eb18b516562ca8b4705ea53c25a3cb47132d4f8e2df8632a23f3b3c7f98451223d4edea1886b4a73b) (ReplayFast.packedGroup 6 0x45ca808e93041e02741db83ad0c6e195c1dc8e451a9a095433782d1023a03dc4de43b9822e39cca808e930b46083c10f85ea822f045ca80820f043e027436981e91b8216fc7539031274a1d5c2ef83b908fa35ac6b98d5d0b4617aa1dcc1e90b7e54047328e6e822f02741db83ad03d2045c73986510b7e18dc3ab8255059a38e415e8bcc822f0ee4a80820f043e1b4c0f480270ca63a4c2df8ea720624e942fa87570b92177c7208e97057a045a329c20f004e01b4a8083b908d2087c2d191470f2243f43c687db04aa194c75386770c9e5362329c255041e194c72285cf00a2087435391f08ca707a43ab85c3258d0ee610f809d17da0956a80820f0da607a412b823d1d26390475390310bce4e92107d501013a07a41078255077234ec6988dc10b7e3a9c33b8d190eae193c2e586531a5119de04e86d50da607a46e085bf1d4e1d5c2cd864f0b92177c6b98e490ca708fc70f46518daa1b4c0f48e731cee16fc20ec5df0b350ee60f490d3083a1b4c0f486fd07721b0c35e8e9f1d523a9c81885e327490ee636a8535077214b429281e91d0e3a342df86b70cfe3a3a20ec039043e027422e91a3083a471487d847d1b8a33046f28437869a381220ec09d1bf637046aa4255841e087c04e86d5076e1b4c1d681e91d2639bc69c8dc10b7e35ac3ab859b08fa39042ef8e97059a0af4637845d086e3a1463b8a7709da31d2107c20f04aa37dc6f7809d21f611ec32e861b043e027436a86d303d219442ef859b0b86107472686530d8638f2329ce4d00be117490592591b5d107611f85cf08f619742cf8bed0be611743ed87d90fba43f43c6879f091a364420e84a5022a367a328ce490cde08fc5fc4255841e1b5436981e91a7234fc2ef859b0b8611b2107c20f1a6211ec69c86530c6e186c04e83b7075a4b643378c7b17f21e5c166825500ca444c6c18dbd1a8d083e32986370c36087c04e803900be394c2cf866f0ca211ec2658cfd08ba1e5c33b820f1ace170c3618d768f2f2fe431b83b7075a0b446a68c7b057e361a328c59f00be194c31b83b7075a194433b82d11b1a35340a18e388cef047c04646518c360edc1d282af1ac611fc14b8c48841f07a47328039013a083c146852d03d2149436a8535077219fc2cf805f08f619443f48797225649b46bd80310d7a19dc6a7845d2415394e329861b1cde11ec7378637043e19bc67e845d1d0a394c2e18e99096e342a729c21f19fa18dc04e83ad03d21d5c7298e4121c20af463d472d857a1cb296cc2b5057a353469452bb8f261f0208bc23d022e014495d52c79d3e1adc8f8c5a12019479611f8de4a1a739cc2df8e659cca539a818c6d527c5365608f93fe9b0f365411f8d869d4f1b54a4b45f5813a1b5436981e91b8216fc6b5859b0bea18aa016c02d29293a8e36985e49cd74fdc0ae4e5f80864b1a33bc6b729823a32198c2bd1795087e21f83311cbe027410f43318662540433b8e6d1cdd0cc633b843f08a644743698e6b1cca0cc473f4e658d7e1adc72c8d831cf5194630786510c49397e33b8e6d1a6136f635b8d428cef110ca81421f8072447a0f1c1e30cee0d342c28761043d027604e825b04be07a43ab85c31bee38043628de89aeb009c93647578daa1b4c8184737a752397a37ec6d323e10cd619a82128df7010c96c416782ce38f46c18e4d0b421adc72845a18da60cc20b3c6d50a6a0ee4296852503d21af4728867f0b861b0c726409d9bca399404e950502ce11b66a186c31a6a1b4c35b8d470663178c3ab41679b0653b204ec09d0f1a1f64a8285cf29da08c4369833102ce541c2e286d50a6a0ee4296852503d211b42d08e8d0cfe1af475441679b06059a344c5a308964792198c09d0f1a1f643af87192a0a173ca7682311b060cc423680510b3e168474f8451230611542158d7688db114497d4331a9da360c04e878d0fb254141188167a72211446ba409daa0a1144a7686d32a0e3804a7695050662014475187df0e32460c3ed90fd0fb24e4439682b70462474c6d485cf043a0fa40f183590d6e1b0c6de8413004e26dc8f28dbb25ba1a2437d846d013a2064372409d8e6e02740cd81670df93a8e9c882311ae936f63698e7f21a639da6c1c6d32a0d0cc602895050b9e53b411891d31b06198c08e8ea706620cbc7518dbd0b42008c90cc5f324321f02753c05123a6171436a8535077214b429281e9295619fc75354ab80a2474c36986b72955360e2ef8d82a95752ac7515507866252aaa82d4ed04d237da32ac655083d53b6a769503aa0237da8acd15915220d9c54e550183d216e4727c6d50da6393aa76ce650bd209daa73c6d50a6a0ee429685250cfe39faa60c6d30d2d4876010921ca92b120421052dd88964b72a29c6a518c150f61d283ad2687101c3784e658da64d0ca1e4e639cc639943628ea89cc71afc731515d8b8a4572a20c6bf1cb150f6a1e82671bd21afc702543d84d637da9e9c6850c361b5a3f9c45d09ba1fca6c1c6d50da607a42e2859a883b169c25b847b08391f4e3e98e351b0639623e9c6d50a6a1b4c1dc852d0a4a07a43e9867f0b36177c9e986bf1cfd4f4e90f86bf1d4d1f4e2df85c30fa6173c3628e4c8fa71f4c9d4c6c51d3d398e35b8e629b2338f46d48d90a723168c2d08e7aa6fb01741308090a6c70a548a8414380aa08fc15d81429e67))) (q (q (ReplayFast.packedGroup 6 0x439c01893511b5510de32f85a900660a5494c421d813a38847498663006616c41258443043a10dc8b987db223611d40fd44378b9a173c8068ea31c890876749809d0daa1b4c2e38e9f043a17242e7859b03d6391210ec09d1c4216c401991730fb6078687e911b08461a440fd41179c12027436a83b70da60e9408b81eb0bb6098c2cd860b0fda46f42db82ab03c22d1c10e8def1bf602746f0829508f630ea10ec063013a10dc70a8e73052a12dc8df821d08fe358a25bc09d1c2a14d42968d31049204749d789ac886f111421b92031a7510de031847b1a42087604e83a50a4a482c8df81c9043a0a54198c2971ab1087604e83b3074a0cfc57a8c4322ce30620f0ce09022e098c30586691e99045e70486d5076e0eb408b85d9091a19a46e941178bb2078408b87ed237a0edc1d682cd0bb218242ce809d074a0aac305864f0a6a47ac0f1805f203a46fc10e809d066238947248e9d292a39dc119847b17810cc604e8437057a0cc425b8e211c2a11ec63a44379c8a38e46ae844109950cc611982bd179613f45e7421d813a3a2c70c8e3d1d1a359c11982bd0236177a0f1c3b7075a0b3404e83a5055652ac0f1821d0882111469a421d843a10dc14a94970662391221bc09d1c1a12dc15e8c70843b2efc61e9497096d078e04e83b7074a0aac71292dd1a7e3a2ca4a844f177d045e0f0809d076e0e9429683ad0a4a09b473382cd0556045c69f8e8b1d3a5254227866111ce10dc6204117813a078c70c8e3d1a6a045c74341e3813a196c0f18d291a4a34ec15e82951822237421b41e384620274227811d03c6391471082bd0ba2014495c858283c7196c0f18e4f0b6e17f498a94aa83c702744738901052a0af470641e1876e0eb42d081e3059a46e45db8de5043a0784702421da37237120f0c1e11bfe174c02b8231069a08743b082bd11f623e472786a10b3a17f42c2863918c92ede04e8e251c1a38b46e482bd0cb60d3447c8c65086f17f472741e38b420eb48dc85d9013a0edc1d291eb0fda46f4304914b0556167421b8e251c1a38847168dc91c2a38a415e85d10c1e015c20981e2886f10dc7288e451c720a5423d86a7184d10de1198bbb086e08cc6ea8bb71ba12eee5e38bbb057a5252a55c09d1c7239cc6988e151cee045e14a8116a92f08cc1248d28a92b027471282951d39399e3358e66976f0af414a8bb6a90f04343f0543b8da616d434b53e38c6a327c70053bb87ca0f0c2a1894703714ea61e880b727754e9e1d783a1066d4a3e0238d99254e4a3a3f0c24b05261f8285bc0c3216d46d67c98ecb030a3da2527c79114a60dcc527479186f20dfc5ea47378f221cda79fc00d23693cf679f847f08f63cf279fcf3f08fa41ba764cec91da208f47e54ec984ae08fc764539183c216c401993a6a6ff1c3c9b1c3c325a115fe34685470afd44de2a18d69226e4bea99fc3bf06e2100298dc5691a8d4bee1e19430a5db1a342bf52dd849234fa96cc5571c254b1e1fa90e0a117422c15e904aa57713e49f552ad818e0aa292cc55722d548661bc86d0a3e31bbc686503f87e635226c8cd911f85204e4098247049608cc81f5183815a3cc28b5c5070add433e06994d6896f027470c8e15096e38a2866c3b72199406e86791389ddb0924119824b1dd93b7e80d823d1dbd451e1f3913186fe0a72889c3d5267e5172102c2950409351e0798d46a1af52b49e750d388fa11ec79550cd813a0aaa850cd83247243221e6c3cd052e06e2822c09d076e0e94155503187ae101a811c3c51cb5389e71390a1281d2016402849720893b96951814725953aa689b84009d4f14347fe4e998d4e403274bc0c7024d3a3ea5b81b69d0b0dcc34783c521c64db440783951ce139be86793ce9ccb0e0c04b4e5387ce0efc98d937e9c9b1a948668d849b7b408c11e8ee49b5f285c6fa4d9f878a4bca6cbc3e711b5364676d82371fa936361fb92ec9b0f0ea41544d8387ea45aa6bdc5ab26c535d61498f8e9acb52c484b4d5585263cfa212c0330849353ea1d83149a8f0fe48524c7b8d1a38025fcc5710ae614e23f4c7e91ead12d625a876e97b304fc7ab4bcd8e7a1ea425f4ae787a6103256fc47f1fd526f61e8873b21464be441b480188fa11ec38e47e9a1ae35823e9c685027e47523cbc0a90e3b4ab46b04625806a44c230ac6110c2a0b422c0c71d0b0218923c8c149028a2b9a39bcbd915be051c527410b80ba482a03ac10b00e91bf6026811308a201e232ac04f0ca919de2d285f28cab00940c5824d00f5194ea7288d68ca301448c18793005917d61eb932e82bf11f40af45eb8cde0ab4620402d8b5200b22efc5af05261cac95743b98b560ee22e1c24b1bed167e30894870c55108e019842287730a54123915084ab0f4485f8d60843f15b4377411780a2047408b420f80a2045e11e8654813b4b7c08b809d21f5059e2838e42822f045ca80820f043e095432e859f02ce38e40a180511b1a1f542468e7682cf045c10f820f2a02095432e8d7521fa1f6c6b2825702ce1f4a12ace6f1c82009c2d4847b023a4aec2104117aa02083c10f81171ce63a4c01385a304aa3914122c2450b9e0474331921884ab045c0f486d30daa0ee474e85df0b36170c1078e73004e5404749821f013a353440082b504aa365c08e8663009a01e438b876b05fe0ff41c587368773) (ReplayFast.packedGroup 6 0x2eec84f87c522d52eee5db8b9107ae4cbc63283ef1a9210c466d4bb9a9961f1a5dbc92b23e22dc61eb8551261e2d3c0e24b638d2213025adc4f11aa52d3e95585851b451c262ab853d0e124d4a5a3c281018203f49e64af587863a3a4d6c19f233e10024a1c5650f7123ee378857691cf106c664460787ce0efca3145c3813a43346f086070b851e4e2b2908f214e10423b0d10518c91d5e1f28707a83a0742369c37f078a389a31cc3c306fe173685e92a282c305b40b042a3888a173214fc29f05460eea2d0c23d23a50016013844500a200122c2c09f0b0914b68528475873a071a211c2811a96438220ec05523a50ede2d884b908450eb60268706863736a48be930a80eb184420e4021809a008403a42919ea6044c76c424f8a7a15ba0a8cf5702a220da11cc3c5267a42ac6cf4229888a4f2a0f1cdb125ed045e08b81e3047208a42d0829108ea093c221847528810a462d08e6284eb15042ab88db0ade0e3c94242298522078c2f48117013a09c413a811703c60a44114852d075a37946f490a506362d3c40c83f30abe1d2c5f081d08637045c0f18291045209d429683ad1bca37a485291531b0a2d3a13ac11703c60a4411485e9013a0c6c13a80d7047214b41d68de51bd2454c3918e05169e481c20843318a823baa18dc11703c60a4411485e9013a0edc36983a507660164138920b066e2f5c18d86990b760aac5df91bf06610a46704811703c60a4411c45dfa45e00ec93c45358a8e2dc2148c5350ffa0ecc26d85e90c7207ac3ab85df0b7a02741d2833905224f8a31cc1eb0eae16ec29a85df8cde50f229ad2470c9250f2148c24f0d7e110c72c424f888639fa121c11501c108a604e824304523842121c09d049e090c706423983c6045c6f986c91bd108a612782391c69087610e8c190c3e308210ec6230c4232aa0f1cdf7022e382404e86d5076e1b4c1d285350bbe51640f1943d0cd60aac1488229043a18e418d91d70ec21e4c2228e59063239ea3c9cbbf0d1e0a5474f4761813a3854710844508f62fb231cc09d076e0e941558bd71772111431c829523d6385231cd1eb1ce50a46a7293f4843b08a404e8d2d1a4a08741488d42845302741148d2d048e3492114c09d0492094c70841e39c12045c1d283ad0452078c2fe934283c71b4c2ef9459045216dc2d9860b0cd243ec0f145df874a0ecc94682299c9e164c11445359bee045c04e83a5076614d4a1d83388a6b382408b8df70a6a46e42ef46078daa16cc31545359c12045c30383ad074a101c2968411013a0edc1d28e090de219ac15591ad0cd214d42ec805f203a46fc1988a61182630545ad863386ca5152303c3ad074a101c369831128b21bc402f8311063600dc36a86d3012617dc2fe859b003605722f5c0372339177e1d683a5080e14b429285750de50c6e04e85df1c2238a418d8daa8bbf45a418c831d1b6517762d985d38cd618b22e6cde30f2648722c1c0510b05167604780370391132e1c1863488eb1b4ca6e446da9961e1a1aac54f0539078612582331c81045e0f0924f022d0b2645488af05aa22aa10ec09d1a4a0a5469d4117822e078497382c9043a0cc41aa8e931a7235ac330847f023a31244e48dd70cdd0d561648331043a027423a824b06aa34ec68c847f08da2f0447585c10eae09ca1aac66308a204741aa446d8cc60cc404e811b06aa11442364475813a38846928d5908fe114461d4331813a11d41988e2088eb0a541498d6e86ab17ac6eb89c68593087436a85bd0c65087604e83b7074a0aa421590cc83c3045c6fb821d1c1202741db83a51bde0b240f086670c0e017c1db83ad0b3e0d5416585e704c247b21aac035256107866ff84cb0b96110c33186d50496057c33b87db2236037c14686330b7607849408f4c83c3168c01981e08593382410e8def0886168c331809d0daa0edc1d282c9055218cc31885bb0cce0d54013825708ea172c90f8e1f0fb635640f0c1e11aed11d604e8e2502be35ca1aac59d1a7d0b267048117043a37bc22186d308ea0b242ce8d3f06aa11b22cec09d1a4a092c01985a30daa487c3ed90fd2236108c06f81fb051a18cc2dd86911a850b2610e8def0592132e04e8de085930474704811708ea110c33186d50996282c2ce905d059204a22cec1eb0a6a14b4247875701ae03d42dd8ba31c021adc39144cb823a095c01384430b461b543338dff243e1f6c3ef90fd22361c6421180df03f601f403c828d0292013c31985bb03d614d4296848f013e132c6df8dd90b0b00f485344cba1fa1a442114475813a09cc6f284430b46198c04e83b7075a08fc5f88667059a2f2c15e8e251a7e00cc122443784c20b2a10ecdef022e027410e84750b8e132c2c2865f013a1b54369847b088633f421b89430cde38a42cd85dd0d6e38b22c2c09d076e0e9415586d50da6387414a847b0cc23124475841d0cdd132e04e83b7074a0aac36a86d30b92166c2658e1d052a11ec47544cb888611ec4a14475822e087404e83b7074a0aac26584750b9a173c221847b18760a547168ea31c19132e342809d076e0e94155811706b214b41d68e1d052a11ec3308c3b1892110433786d10c6e12343fb90a521364f3c5b14475813a0edc1d282ab0886197c2d4809d086e11ec61d82971ab211d41188257047e3494706805d096f00d40494475813a)) (q (ReplayFast.packedGroup 6 0x42a433482cd10ee222c45088950d1e140c2a093e710121c2c90c884890ef153c43b8915121e140c2ab82970ade43e441b4877801e006c0ab8d351a7621dc1bc81451ef934d60f48d590aae068c42c827d0516217260ac297052a3cd2609c5dd1826355c1eb83d3182a358c69a4d6b8036003c0ab81e91106234c4288d59828a356269ac58d03d616640f486991a6a233c6b3c2952071358e0f581e91842304414a8ee7047a409260ac58d001e006c2cc81e923121a6460a8c21052a3f0a60ac1e9207230547c64d59852a3d926abcc130819305614a8c14982717740f681ef18260eec0f481eb281606a42c6800f003616646ef8295119e425c8c48c210d32354e60a8f7298270f5c609840507a607ac2cc81e91aa6204ca2c81e903d62f2c69a4d53880a53941eb83d3077a220c46988270a9e04ac86081b98152203438681b89a9708fc7714d359a6a36f2508c0f30595177600f90c7142217722fdc44321cd17761e985dd0462164c2c681eb03da07a48aa86051a96237c2fd8fbd0cca0b5416688f68bf7237c0f481eb22aa003c0f6801b04660a4c16a8fcd1e4223dc33285fa9a9716342cc86990d1e2ede0f581e91fa208cc7df45dd87ae0f4c2c6859903d2352c2ee888311a6233c34c868f1ab10c667bd8f8b06323de22eec3d707a61634007801b0b32177420291891aa61a646ab45dd8b2e07ac00781ed0b3207a400c9475012e2edca2c85dd0196047c7ee8fbd1f9a402c1658f4f06320aec47b4d5387ae0f4c007801b080a09b48c48d53105a237c38e85970b1a07a40548be10c5a049c6aec48d0ce535666ba8fbe9aa716342cc869903d246a26a5c3d707a60ff42c681eb001e006c2cc81e91a9609bc139840523121a646ab871d23c620b46a9881e9aaf07a48d4888a9aa7165c2c681eb03d2469c0a28f671ede014431686650c9e45bc7b84d4b87ae0f4c1de88271106234c2a78d4b0e86203c34794109a97153c8f181b89423007c8638a1107ae304e0078019219d28466a98a10976f165c6a54a1187ae0f4c5db800f003204240658a111825354e1eb800f003204240658d5328ea101408d8f309aa70f5c00780190212032c1e9859704da352e04b85dd0b3207a47958fdd1f7a2f84a2c88df0632402a6a4c00f002a00640d480cb000534fe0f681ef07aa466c8e883ba92331a3c48c4d3b8d1e245269ac24904663bba42dc85b029e2122698c145113534b67d993091f9608dc7dd4cfd86b633f2694c62b2335349617782fb11e53466310888499fb0e64a364cab87ce4d4c855933e9923051c0a4888a8eaf15740b6875698e30f24a394c4998920d7c1ad88629893216c1b2890c8dd70af43754c41822a3d22616c62112312f2e3478bca98431a3c46f4c1591be21540a288849827234c2c685990d321a3c7964c118d1e234a5f8c18f1d9d21ee310887a97c30a5c1498fbc97af1804a3a491192221a544a84bcb8d1a244a5dbc2eb03d607b417a82df05f2238c46e88f307ea4de2508c8cf015a220a4e8c6a713ed272650889c90c3e27423dcc199141103fe168943f01fd0336008800901991e2ea0d8f568ec3355c0e846f58a9a02bc14e43278a8e1c7a0e4cfe31fb21af47ed419f87f2423a092c19f197e0c9c66e8a9b19ae13ec0e48b910ab2093c3e2909b024a31941f1853d1b124fea0e4c32719ba1ee44fc8a9b19ae13ec29e819f197e049463283e301ea1bd478482bf1ea904960cf8cbf220a2e441f28125073a0e841ed8c91222a1e145db4125824a0c9c66e87b913f244145c8819f197e0f9407b8a9b19ae14f427d8f090c6e511a092c19f197e0c9c66e910517220f943b08781125604940068013039232449ce8a9b19ae058c29e84fb221507263dc89f901ee067c65f910517220f945e58761064e33740cf8cbf17ae01b40458cc9153614141b8933f135a1e2c09f87ad039214ec6b44bd78ec204825e5c761033e32fc1e083bf185a43a464841258f7227e43b0878101ee24ac092801d010a0482092c7b913f203dc3b0808102492f1e0b684f122152efe07a924a97770fe407981d68ec32eec5c88761033e32fc17182d713f2031c6164bbb864e33745e3819f197e031c61682d718ca1ee44fc832719ba334429f8559092233245dd856f064e33742188cdb09ce335a5ddc0f7064e33742ac819f197e0f943e2909b0dd218dca749446976f4cfc54d47b9864e2efa3c9c3f90f250e5627e841b0a8a131a193ccd71536067c65f8867101e1c3c1e28bb713f21544495837f299a503c17183df072a2e441778c65211e42b42b28c2d0f7203e464883dd064d2ede0cf8cbf07ce46649ba8c2d19a244e4401909b17762edc6644bbb8a164ddc66d4bb7a33215440cf843f0de24eb2473c3e723b91f269c6876e87df13e4127419f833e15443778bba833f2a6c5db8b9107ae071409f88e719ba2f2c668853f033e31941f7850727f63c24161924723923f220cfd18706b2141c29f89f90ab215bc3e287c9213e1cd40cf806d1ada035c0944bcb91ce2efe5df8cdc91cf2a6c5db8b9111ce27e49da8cdb0ac215d42858cc9092a3342473cbb717220fcc1eb81c5027e4dd46688c2d0a9644e4401880921361ea49bb8cdb19ae451434685010a16239c2634bbb95362eec9df8cdc978f27e45dfc49919a12eee5db8b910ab2334429f84911992) (q (ReplayFast.packedGroup 6 0x54431883111220f748cd89310c5608ec12388d707fe09b4047923b0cce0b341fc891b117205cc218893887ff07ac0f482730c02125449642478b2607ac0078015046201bc046824704663bb43f68ef0848f07ac0f48ee71dba19ac6a5423b8476003c00a83ff04620234454423b83d6003c00a81e906b20ffc118823b048e094c0468edc87ff003c00a865311ae2f5c0474289903e165c2c681eb05120d641ff88c10bba0f748cd861b0c561b64401909f21360dfc41488d910992306144835910de220a144c289036208ba144c5970b2616340f581ed0b3207bc2ee81a907ba466c31588c1059a0a243338e08918317741ee919b0c360fe446083c511c1230642688c1116a367c2a588de90bb07b40f488d30bba21741e181e907ce10041cc878691c70f0c67e48e183d6216a46fd2890f0d23660f6910c8db307bc0f486d9282a1a142a583391221234e1ee92ac90b7216ca07481f91a6236440f88e091bb36246b6481f81960e1c46f80cb11c653ec46e859303d6166440f86af0d4e3f4c15d80f51ea5237e06588e30b26003c0f680150b32006440f86af0d4e0fe47029185045d23662c985990d5e50a447048d38196238c1b388e0919f114412240bb8b2e1634694402b805602ec8a8489b9f9e226a462c91b150a218a458c11f055122ae2a6829c915307ac0f48edf0466092477448a59a7e032a450c3f51a7d226e7a482bd1ea1225617d82e711f9222e2859144910b1a9c48d482f921a08be417887b045d21761bf836710b921ee2c6800f003616640f48159241d08be11785dc905f17741f383590786100441787870d0a1cec8518f57027e08bc43d933b11da1f2c4a8488386e60d9c485487f83da07bc6fe8dff077521be1ec886e845f2f2c11791d490f707bc0f4920090ef03d4403486f83de07a419c87d3066d216e3c2909f213620a22eec88d06ce0f842ee48558a1615e2428cbe11e560a5c14a8f1e90930c14856482fa80610022e6c3c30b9920a66b69449279d207e42a88e1150a22aa375c84910fe2a1444646b391de0b5c483469984722312316c5590a0e4262302d4cd12411776a66889a8ba713d43ab439b83d607b41fc8a10859313ec127422f845e216c437422f992234c448941f383e6349441482f1108907ce418894105e6238a0eacc491216246c1b8885c82af055c46e88fd05e224220abc15711c60b94479415785ae0b6c4a040cb8b32032c2c986af03e6055c1fa83f707be07ac00a801b045e0e0c0bd82c90abe0e6c46888510d4e05ac7d082bb057a07521cdc1eb03d21a9c1cd885902d63e7c1198fa0873707ac16a821710aa05ac7d0422f83d2032c1ce94cf02ad07ce0ab80cb073a07bc0f488e103e623541c1922883e70fd416a88f882af032c1fa822f02ae238447c82d511a9055e2c685990d32032c2c986af045e2f2c1fa83f703d2055c46e88f711a207cc353903682af16342cc8699073622a446788d3034a157c1e78156873707ac10b86a7209508be06583f50ba623e448588e107362f2c2c9858d0b321a642ee840328ea53943028603011608ba302d4750bba07a4335860506f22172302d02d052a419a2eec3cf03d607a48268d67057a39bc36c45d39796032c1fa85930b1a166435786990ba623dc1b086a720d2100c84645d38b1a16642e986991796032c2cc85930d5e07ac353908d2116100c33494748ba72f2c06583f50b2e164c2c685990c9a1abc34c85970b1a18b42e988dd1212188474c45d383d61a9c84544058a824f9a1cdcbcb01960fd41fb83df115622c445a88af060a09f41e7884d06be1014353839a880b200c6dc88c08737426c3ba877b06a21464375422f81960f7c11788e105b220ba117c39b05b208bc46f439b834a20b4414881f0d4e0e6a117c22f10a90a2e14a86dc83c30afc15e8f5a83731a9c485415784fa0a2a065c58d0b32032c0ab869903722f2c0f48e29052a53d474f41b982ae16342cc80cb0d32165c6108ead03721bb431688f30cc23a7a0dcc15711be23bc2a0855721c6200c84d831511c1055e84b81b90196055c06585990b261abc2c6860503d607a40f08e55046638c20f0c5970b1a07ac0f681e90cd2174c16681e11c4a383471682bd0d4e23e20f0c1eb0466394472286a7052a23820dcc1e10372032a0f0c38328e906e60dc8157874a53441ac8156837307ac0f491e503c238720abc8d9119e214446a83cf2841032e2c685990bba304c06581b90d660f4c1eb84050d32055c5e5887704da2edc6b548778c3619d443d8f8d185a051468c88a48d6706e42ee81ed03de0eec0f482951bbd06e60f68015003607bc0dc83d310aa23841dd81ab115605ec35941b9982616340f5800f03da00542cc81ef03720eec0018d490d32047c16593fd1842392c15d8d9c837316342cc83d70d3230846a98157801e006c0ab40cb8bba101c06581b911e6187c47541b987a6237c1eb8885215223bc860880321364e6447040cb880e0f4c0f581ed0b3207a40658813012e51640dc8669059a21dc16a88f690ef07cc0f483770d1e40b20dcc1e903d6204c11885930b1a1812065cc130bba16342cc81e9077a0f4c1eb80970196220c469854f0d32304486081b91829032e310859928ea516443b85930b1a003c0f480191232180c60a808b019521de2cc947528b217a40f581ed0c02) (ReplayFast.packedGroup 6 0x1f0205cc25706363f4c048d11d21f6115412d802b904e3fea010cf7501223d4c0108fd3000a0af2010d2971db20444011804d259a04340208fc11e5e0924149809b0042038415a8d4d04c63f8c0158ded0ea24c2a010c09b00461c9c394872122361c5c05c81f5028a0082048c06501220af67e0810d88ae4472048c5b701223fec230842681233dd40028fd3021a115c15e8ed904ca00ec04842bd823a113c0c9897484371c6c806410d88ca04ac02092cc8057065c0c88ffb23ae3dd2012c6c5202900160028ed9004a3fbc94b90050cc600ac7a9848d20220af40868109023e1f84797410d804a3fbc0028ed900eb00ec41c402b800a3b640128fef252e4014331845904660aec6d49487022a1d74797876b08560bf414a900c804b00947a98055004a3d4c0028ed90466174432d802b02be3cbc01a811f2502401422f885c8057196c01580251ea6001476c8233087e110c22090051ff617642458f9b00ae107c1468293237e3cba015c0251ea6001476c82330212046c79780350eb200947a9874f0f1a00ac02ac48d202100ae0128f53000a3b64119884523a6110402b8ffb0fe63e6a012c115000a3b640128f2f006a015415d805f0466247c80285d908be00ac08680df0e9e1d4c392876b04860bf404c864f0cc2403405d85b3258a01d41da801c821b001476c845f0bb20a544e6900c8057001476c845f00be176402a80d70466404480e865b08de107c1468295201a16cc317866b203100962d882330526043404d847d0055001610d8fef088a0094802821b1fde16c40288233023a160c00286f9202211ec14691ff2019009610d8fef0b620094225824484370144119821b200a173c3ad91d31b5221fe808886f891a3d4a3adc0250eb61e3488d886f0fd635ec21f8f2f0856403210dc02500a208cc22b887f110e3d4c15d83ad0e2a1c4c88d878d1af6086c806857d08564abc7974887891a160c808487f88ae16dc2ec8051046621fc7a9848d2022047422791d31ff61d7c6da848b0e323dd40fc8f9a90ff21fc2278ffa90ff044422b85b70bb200941198db509163dd47cd81f9030a1c54474911b2022479c6bd8665201921be01285a50e261d3c3ec807922a20bcc2f9485d80be023a422c2330b063b6402f865b0ba2042408a811b1ea63cbc01a88391fde4a04802845f011d20e602f8459011d160e08e8583105f45f42d0482d8cb2172c0f5811d08a20a642f9804f0fbe3e6c38c858500fa3dd40c9927b09ba3fea32bc23104ba0a947e991bf083a3d4a2fdc5cb0cae08c422191730fb643f42d185fb1b9a00040138fc11db209743ea8fd290571b147f148278d923f8a23ac3790d1e4c7c14441d783b2075c28f8474903f00343f7c00903011bae01c92b28db306b49ca83a2853f027414f46538a9a4ea2321c35f1d71168602885a08bbb00dc943459787aa102a085c261021507f62d881fc839f157c0e743ff824a2c7a195c36128d10c5e71b8d5a8627159c9b042b99a82296a142c64305090a261e38e88849b09343f74247813a0caa11dc3eb260107be754856e8177207c11d81ef017507860f08f61057641220f7c3d5233607b40f482a9048e031c0f78288856f141c19842898b2e1634315861b03d60a2447b890311f20f2c2a586dd1006427c84d82b71faa3434457935f24190ade3769399120d0a260f5828907ee51e415b8667113507be2cb858d07aa466c0f681e90552091c31580c703d607bc14483f729a251e420182b79faa0aec7aa41ef91f2164c2cc88590d5e2a1435381ef115d091e1ea919b0c3607b40f482a901521c742c98599111a1bac35786a703df0fdc70288a4820f1bb480b40bb903e07b40f480bb23360ab484a83dd015220bc0f78107112107be41780a90bba041e2a79477106d02ee11d881f020e02ec1ce83df03da07a415480a90c3607bc1238903078a152c36e880f0e1e10041ac837329a223da123c2e310720f142a586dd101e1c3c200835906e6534441641ef83da07a4469871d0bb902ee42e861b017607bc14483dd056d07be0f781ed003e240c12383ff07760f7444340bb81760ae4484889510550ae617182e5108902ee0f481ed11a602ec2ee83d9105e0ae417288e312550ae60f481ed11a6177447188f8856f0f8c2ee83c30346186c0f581e91ac20954401880d06b21c344378f57105e0c4c18b877b056e0ae4812866720410ffe41582a7815e1c72123c11707ce091c41583c50a960bd436e88d1101e180438794bf28e9091e17182dd104e0f142a586010dba51d440783591ce1041e30d823b103e165c2c688fd048e02a4153871d112224c431580c7020e0a2630d801f218e07ac6f28e09057a199c43f4107801e005441888fd05be235c1ff808f0a9600641ef8289020e194c24c893c8ca715448c881c50a1624d409f92ed12710a260f58c4105760af47aa86671ea1091e40f81ed03d20aa440f83dd11220f64486948b126908ee144881f03d608ec12392c7091a360a123c1e903da234c1cd8891117207ac0f48399102a1d1c414423b8512207c0f681e9047606c412388630ca61d0c4078d610c364254a19890c8ca7153c0f681e9106e381c05490b91219091e0f5800f03da07a41ea8d83231e0aa211dc81f03d608ec96388a1208a165c2c686490c5508ee144881f0b2e16340f5800f03da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c80a8023004a401422e802a804740640118ed900423fbc0129005004e00bc87e89b708fa3cbc936900d0086011434485a300ee40442e585f30fb21f7c3c687190dfa3d4c032809f005a3f040f48213007e0a9406992150e5a3dd40238fd2805b446c0108fef004a40142d181fb0d2200b480a4043804a4014118804280ef00847f780231db2009c01790fd004a4014936900d008a123433382910252282a022c0250cc64012021c2511b823f02017c7db0e2a00847f780231db2009c012900504ae487c1d6887e805b446c06f828d239d008e0168fd300ba0094802802f0496008c01c8fc0805f00b47e990fb005e13940168fd30ffa009480280211fde380c702825d04c23f047f180431e5e198c0229011091a12147a984d9022a01dc3ce84a508f61b1480c8091201901de0108fef0066009480285a3223645040fd8f75062206fc0ad4045804a401433180211fde172c90f85fb25021f7423c8f530ed61e7c08a82bf05fe365c25340438042057c7f7402f9ff600bc0168fd304c23f8c01286c9200900be01690fb1fa500b60129005047e00147e08025200a173c0108fef008a3d4c246802d2022010c32c802e808b00847f78025123e4012016c0051f8200b48068025200a173c0108fef091a404432c921f0fb21e3432b802f9c3e3cba016c0051f8200e401290050b9e00847f785a3005e17cc3ed87d921fa1e340168f2f0086099c7f18da923f23d4c7cd811f229d010e012900500423fbc78b811f123e3d4a017c0250cbe4012012c0451fa601f40178025254a3b62017c0251db201140178fd2804b01147e980211fde010c7f1802508923fec0028fc10b722792012c0451fa608f40218fe300423fbc0228fd300ee02647ba80e11f8209a4012805103c616a403d40e180a216c411b81e28133010c7f180451fa64b2403e407ba4de4032012c0451fa608f4808807700863f8c0228fd300a200947e092c91eea20bc9124077808a3f4c03e80771f36010c7f180451fa601440108fef004e4b241348f75030a08f403d87150e2643f43c68dbb0b42405480892a124de3cbc328900c80ef46e47fd4043808a3f4c02880211fde009c120807700861d7c38c8e2f00f63fec0c591b91f3501de01084451fdd013e0108fef0842376c23d847d1eea403419a8f2e808701147e980211fde009c0278f53008608647cd4043808a3f4c028824100423fbc013804f00da0a4403c87130e4a3d4c0128fc1237201a47fd80431eea078c2be87be808707a40228fd3008604c400e80990576090a027c0451fa612342d09010804b0094022c0211fde013c1328ed9088a00847f7804f04ca3b6401382631fc6097c7e0823100ee1c5488d83b901be4b04806828d008a405203bc0771eea00847f7804f04ca3b6401382631fc6097c7e0823103d60eb432a8f531f3616140af8f2e80ef00847f7804f04ca3b641318fe304be3f0403b84450499013e94f8ed900423fbc0708f75088a01dc0278fe3049a3f040868063224d043694f8077009e3f8c76c8253021a04a44b44077823a3b62027d29f1db244b47cd804f00423fbc222810d01c23dd401885db00ee1c5487e8dbb202a46f40888f2f25423f041db845b1ff504460108fef1bc647347e0410da53e3b640708f75032206147f1912d1f3503862ed80e126ae3b62070c0211fde01b40138445021a3e6c02780e11f824b2489392eb1fc6018c80a818b052216b403b871521fa108423d847d201a0a3c79740e1849204347cd804f0bb603840108fef088a009c2ed811300f21c5487e8229201a1fb480c410d8bb607ac0108fef026244b403392211fc6449c15a82531f8246e47fd8197021a3d4c2c281a11e5d04360108fef088a009c0268113054601ec7978713007a1c94904801c81c3443c7a9404598164062017c26b00f90086010802f200a0114966407d800a3f02017c02f08aa3fec01086c90d863f8c9a89014805f1bfc010402b8d863fea012c0051fa5008e1188092804300bc7e085c50046457c010900500463fec0178fc10056103c012402b80564012012c6c32029008e0178fc1004a3d4c0108f751db2008c03e8e6d1db23f4c028900504ae047403c87130f1a1cb402a40b9a03202463e6901480fb0084802802f01223f02023c25708a2047403e819125ae3f8a017c0251ea600848028f75008e00bc80680b90fb6446c3f5871b1e5d02e676c90050496114424680b8805f3b640028fd3200a092c017865f1af6446c3ed84510cee172c9819010808f00ec22c8428804b009402384591db1011e012843f008e3f040109005009a0444715810d04363cba05cd0110b96196433b4025808e3f040028fd3004240147ba802f01720ad415f901101c240340128ed902220432012c021200a45ec7f1923f004904360109005008e3f041258f75005e35ec3aa8719000a3f4c1d681f908a63e6c6d68ffa81c3011c7e080051fa600848028f75005e02e415f90110bc20ad42de842d0012444205cc0b91db20444070900d08563cbc331948681c3092c32f8d7b052a1caa05cc0051fa6092c01d80b91e5e10ac806865f1af60a543a9923f0ed6405417e810926fa20aa05cd4870cbe436c80640479eea011c01180b8808f011c05cd15d1db1011e2e28047004240147ba8111017206447f192d71fa636a43af87191d36) (ReplayFast.packedGroup 6 0x97e2ad854709d6097a193c3271276156c12288bb082e10541bb88930346153c3b78803267624da1bbc6a50ab6105c92484e5220a133447f90f3102e3a92193c2451176142c9248893126e4d2c4324317882e1a94269426986fe4bea12ec1a5082e105428e874d03a109162af826904ba466412283ad034a0ddc44e4245834a105c20a839b048a48343a38327126e0f141f2837f0ec109161cd813f075a4cb40d2920d0e8e0c5c122439b84ba0e6a1d6c25d034a105c20a854f0ede1c7c39c87471eae48341cdc413031206147f384591d9d0cee2a88574857b0dfca66426984d209740d282bd067615e4376855f126e105c20a854709d61dbc49d880311164cec2a8889286ef104c20b84150a8e1a34262433b8ac6157c12e81a5082e10542ba853b0aa21dbc19d880306ee0f444254377866a396c4b0433b92a622641e88335882e10542a3876f28450ca61e281a5082e10543b787851006503c36392e4857b09a415e825d228a14ec21881a5082e10544ae88670abe4e2a15ec25d228a14ec1f283c5034a105c20a855d0ede1e1440192e50d8e1002134c269057a0a8c218895c863710c444f43178a96226215ec2bd05d6069420b841505fe24dc376888b12c214ec2a8855f0ec6254c44e880d0627187c6b042ff834a0b22175c1a512ba0b262af828e857b09742bc42a5a6621cf2151c413082e1a342a3916310cd0a461e283e51c7d0976272850b04ba09a4439428f8a8e097a134c55d082e1a9414884cc84bb142c13487a7051e13942ae825d052343cc40b8dce851f1394209841712ba0a2e3468547097909a628584e50f6609a4289825d0a8e2572142c71b1fe109a6285855f0f6613940d2825d12ba097e2098417082a1a34998877c84bb105c0b684ce849b130c28a84c68497427c84d88dc848b105420b871e836742f40d9424389f64d4c29a880d0a2e1eb4164424187ba031c862422f86ce0db41b08a8284530f1473a92e4817301943fa407d80fa02e210dc3110d1e18d47f0421987ce0f14721854108021b043639339297908269f08d6c840b1ee465041fb87ba071a0fcc25d0dd507d62dd86130035003e00786d883e7003c2c241ed801e1e4a0f5c00f169d07a60078b7083c7003c2ef41d5801e42da0dfc00f214d06e60078e7c8343003c52a418f801e14da0afc00f0509055e007939c8223003c90a40ff801e19fa07dc00f24b9038600783128197003c07d40bb801e0c5a03cc00f2749015600793f0809f003c9ca401d801e082200dc00f0b350066007801c802b11742bc400f8196003c05d82e905d60b5441888fd079e0e6c45c88851b0a2054851815e801f013c0c780150032003c06581ed03d2234c1cd8157034202ec00d82d7120200be2818e42803715b437980bb079e15042c9859903d21abc48d93990d4e205481d90a30515003e00c8015019607ac05d828d03e6003c41882d90f8623f2007c0cb01760a3400781ed00360384a7d811107f2155c07f86370dd22054851802f0809006600a818f0196006449e805501c2210202ac1ed03d2234c1cd805480330054027818f0032032c0f681e911a615442b280790aed06860f581e902271804a02407981760e6c0ab80790cd251d41ac811305ae0f1442c8905284223e2089c3cf022500660c7855101760a34007801b0032033c3eb40558d6624f200ac0cb0b26166400a86af0002015445c884d0d3222d202ac05506b20fcc35386051189005606585990b2607ac357800103720f2c00a891b116a220c42d80bb05ae23e200ac5930b321abc00081eb002a006c0ea817b070e529a0c7c18f0197032c14680ba831f08bc4318891269624d20afd33d1269050e35480008227218c48d836d0d4e49ac49a411187ce20c41f983f111720e6c47e410d8d5e0002070c2ef0175013e2c98599009d02e68698f248123396c04888028133187c12a4091a1364f4203ed0d315bd01ee1bb869a80f32efc00a801b10ee13740c0407786f21a3c83340558b1a003c00a859900321a5c19d887a809f2354357804d8d4e0002023c6ad008b1a94000404390ce239c4014033a672373a017c68d107500b60c7818b1d9d00ae110949a804b1a949bb84f523dd008e89480218d760002002c05301361c02000c025200a00847f78443005a000476c80211fde009c01187df0e320eb47a987db21fa00147e98025200a168c895848d1e5e20b48084023804a401433180231ff600b4012900500423fbc90f901100023b64013811d005601e438b879f0652129a015c04d10dd008e01280210002008c2728468800b00847f780011db2009c01290050b460912000c001201a00ac7e980051f82009480285cf005a00847f786631c3e247c7978f53054a46fa000c025200a00ac7e985cf005a00847f785a30cbe17cc0a187db1ea643f493680010faa0152015c02d00423fbc02e802b0b9200bc806847b040a3f0412e91ec805f00948028023005611747fd85cb2022009480286c3017100ae01290050cc6008c22e80211fde00b401290050056168c2f98e1f1e5e1f6c87e911b00463fec3618ddb202a3dd40278fc101be0a3401a92372832022c87d402b804a40140108fef006200cc7ba8fc104ba4bac80a802b105500b6017802d1db100be0128257200900b60168fd300ba08c42f391ec805b009411f90048057)) (q (ReplayFast.packedGroup 6 0x21e41278245033614044af431b834a0c6a17fc8df267d0a962958e3a854715641f28618851f0d6c114424f8336141c0cd84f910e1066e15182a5049e066a12ec3dd26b9093e12785410aae104c20b841505fe0974294856f07261f1c85186db1bd637c422a8553223a377437f83291b4a0c74459425d851e15042ab825c851f390c49b424f8aae093c4ae425d84ba15ba0cdc2a50546066a11dc23b0ef20dda0cdc24512c6066c122887906da24a20cdc2450336232c2af81a5048a0a3c4af419b848a15a419a813f072e24fc1fb88790822257c0b184c50e66066a1cbc3e7066a04fc12283c508021e1c3d384c512bd0cd61228329127e257c49483c50a8e1454a3589170f0e0f6c0cc90a30382210c36e80c712ae188c47843298ad2104c6c683f7260a027c20881b9008213747f34327877e1a442668400862f0de410d42ff882e10540d285590a510bae257817702a640aa152c24511460a9412288a327d6223a152c53d11390a8e15282450a82152c4ab41d783ae03b607680e700310a2e352839a849f093c12ec28b0f8d091617f854705460bfc12e8245062e252c27e842b05d60ca218bc2ff09d60a96152839707710a8e17f825d0546091420b892f127613a42ad891d07da1aac19342ff84ba257417f82451292231c1f9842085ff0bfc252833504ba4aac0f48163113e0c5c8798817220a3a9444444a5854624da1cdc3790d990dde40b8d84866b09742ad855f0653227c0f488c885ff0a8c49b824505fe0ca42ad81a3082e10542a782a50e3e13cc40a833486530bfc0d192ab02c6153c19443359b9e22fa194c417082a156c3da831685ff09744ae42a5882e10542ad86a524450976261825d1a460a92164c68d0ca50976164833509ca0ddc16482ff0a9a21c4463855f07e609740b589228637105c20a84a4854b0b2417f854d03460a9419a84e50826105c20a883d10420c6c0a38825097e12943d2431b866a130c26e92aa85ff254c164839b06690b26164889909860b2419a84e503d2230c17f895285930a942618561048a0b24411831b0aa2133a164c4c3066a13942b0824505921544988925b26ea15dc054813f0dda0ca44a4849312c10ca62098417082a151425f87ab0f521e6c40484830c3e44e447a42c989860a9419a84e5054622741948d2305922202267cd33108d131620984170a8e12fa152c109048a0a94262894506362532262c49509422562152c245066a131426184e5099e21a4152934d112d133e1228335098a130c272849510da0a949a68898898b13144a9428b8f4e104c20b828a89870a8c122892f098620cc24a893289870a8c19a89370a8e139420b84130d1a12f43d488090f5e1d0c43289331b7223949ba8893028e0f4436f81ba880b137c0004335866a15842ba82a3048a24bc2a884d311250cd619a855123610cd620282450986133c2498d23112e068c4a488bf07a2157c19a44c3880a091418d84c3092a4f644a644c3880a091418d93d9108d10162bc86ed12b21bb412289450bda101412284c3128910162098404899f09142bc86ed12c2229c267837689a724dc215c4fd06ed0ca60d181a51046224c6918880854710ac19482a2899b1e0c12642a392a613f415144c389fa254a215c24506522512210c4f307710ca612284cd09860ca4266842b09a6125441e842112ba248c3538bbf09c23fea0f6c3dd212203040e280c903d91456209841726a61a548b144d38546133628a824509a50ca626683290a2b09144a4850910e1134e27e850110d10ca6122832909fa22fa194c5450abe0ca2267c4fd1299133621582a3118e13348cc889c899b157c0d28417082a15341e1876f0e72200c97c94c8898b12544a444c385462522252c55f0edd11e6358800088cb10a42138009298d115e03889ac885713941518527009a248a202cfe723ce3fca18dc493093620d212fc50b271d091618d825f048a101218dc43104be0f9c18d8bbf02c610ac4ae89250546219c35384e510064f9443b442b8ab64ddc3db831688430f9c1dc440f8826105c2a48147179a4ada0a1c6b102850ee620b83b8864f509c9bb431b84be105c18d84e50a160f9c193895d07731a949bb855b284d0c9e12f84e505450c6e18d832704be0f9c1dc440587ce231ca668367116d0ee612f887110be0ede1b394cc864f097c1f383b7064e4d2c8a380af12a50c9e12f824506fe533419343b7848a153c2a38327913a4924463431b907a097c1db82a284bf097c193831b107a0ddc1dbc50110410c9e1db8d23064d0ede18d8245118e0ddc280884e86370914193825f0826105418d8825110215449ba90f1115a02a4461854b2272188c405879b09050c6e193825f03d20fdc6958822854b153c20984170549097e193825f03460f4418d839b0af21bb419a855b076e126c2188954876f0ddc280887c873713941bb42a58d1a0a946bf43778a9e104c20b933b0d1a458a18dc31b07ee06c40848953015e126c4b086ed28ba514218dc54f048a104c20b88c726761a3440487a9097a13942bc88c30dda126c466425f84be0e5c28c839306ee200c84d839b03d20c54447425f848a0c6c44085511116232412f88c6863707a444e83b7051e156c18d43b78a02212a1d6c6ed28b90e6e12288810aa2222c9bb88c886ef09141bb933d118d0dde0f4933d1139) (ReplayFast.packedGroup 6 0x10c427193731c851a2e2dc86028cff17f433742a3870e08bc7f241ef8c6a448c80b917909c607bc21882a283df15040f7868b0f0e1f1c2ab867f0add07be89186350e021b648fa81ee8e031aa480b42a3893e0a8c38045cf82b61b247bb41ef851a07ba151c7050546522c2e78b7c85472c241518ace8e0b2cbc2628b9e8e033384590948b192513ee5cf84fb1481121624284d88dfb447415646f9873a4a2a375c1ad28491b7e52584fb17611b662b686cd870e08bc96d46c98f76264c4bc814513cd1a2e851868b22f24b92362d1791fc11b0ea0f89728d770dfca5a46b387ba0712186c30d27a918be17182fb14fd08be11786b286e70bec171862e845f08bc1bf837315011ae63468ca48d6708bc5478379190d1aa6347868d192d1a661b68bde8d2f367c1ad896e8d27269c9a9899c8d1727fc9a989e08cff13e410c89fe89c7138c33f46898a424aa233fc54112f6197e2ab856f0f9e1c3c9f5821913d9195e2b686f312f63ff2329c68d098118be27c8c8085430f9c1f882a08a9303042a442438292090a2a4c0c900a9128e29180a6851f0a042a441ef851e128c0f7428f82ce0a3a152d1c9054915261ee930685474d4c401909f054514f61df90ae82eb03040ba44e38a92138c2a094010ab215b4329856f0f8a472431744e389c614f429f8ab3150a332a271c5670ab215b40fd86530ade138c3e2465388624692271d1c909c518be2b384e30a4212bc21d865283f70f7429084af03f60714064815c8a9315243178b6d1c8518be24c8b948a9315243178515070e155c2b683c50de639e41f78a888c5f15b418886f30e81152628a856d0de60e1c31a862e851f126454341ef877e0f9c2ab854103de12644a78ccb18ea2acc1ad828f05fe510c349868b0a9107be1df83e70aae12640f78657152507be1b884fb03dd19661d48bf72315195e1ad8695045119569cc8b788ca7006406081fa8ca30aa415685b3262d18fe1af88488a2b0baca0080fb019605e402a918b0a2918be3178499196d18be3178499192918be34794a08c4b1234337461987ea40c2004c01300120572302c0371cd517ee740942d1581179e34886d0864f0dc42808149064d05d60648018800f05d43988006882f140420b45e1a81a4d8a2efc6a719b5176e1828361270d173e1f98947023620da2e4c6a717c517162af83cc8b531ac42c980008a9318fc31e854923ed14ae37791008a1b1434295459b8e762b8a2ccc6a71851165e1fb90308b271a9ca29457d8d4e3332215c6490afa19ca1d6c3ad066b0cd454b43fb83fe42521d6c3ad07f60f9c21583c50c660dfca668cd28b1b0f9489843fba20a0fea0f6c55103d915263f3854883371bc48d74005833600120a8c19b02a116160cd9390800f066c003454983361e82295c19b0f4514360cd870487f70fec1d644e9a59e133e39d878704d110ae1bf94cd17590fee1fd86b1009a31821fdc2e306ed0eb61d6842b1546133c55a83fb073628bc8828a47189a1f2c53643fb88562b0c2748376875b10ac55184cf0a560ddc53d850d145e2ad41fd8a4707ee0eb416c8a6c87f70fec8f9452b88560ddc2678aa314f62b0c2868a2f15764cec401909b19062a5a286c4e9269a2b0a274c49b156910ae29585490a1a133c27486ed08561614a1993c5194d161627484cf0a1a10ac1bb91f30e86203c376864926d219c22bec5970af64b1c1319470885710ac63b857d174e160e5428ccc8afb1bb41bb83f728ba0b64622442b8dda0ddc8f98739213e15f421591f30e72426c0578b7507e21c7430d8671084a4c322bec377015e1bb41fb945d0abb03443768f3089d31434274934b1a0d13a61bb932309d114361bb84cf0aba15f437683f728ba2be416c850c8afb2b545428b1a8abb2d0c1bb849b166915262958b27269633b2295c4cf0a5615249a6855d06ee15f454281248afb2a1424d8ccc8abb0ddc5d9849b174d154e61a83cf267a33b22a4c52b17322a1465d45378c4a033c35a91ba8a57133c0f4852b186a0f3c0f4853719da49ac2a2c6a7197514de0f4836d197514ae0f4855107ba0714673813f1976152c92484e50d4e33b41b6868d22ee353c96a87f88a3b153c703451588e248c2286d105160513ce0a48f82899f133c56083771a1e1434280868d033218d47fc44e9a6963442267c3770932150474084ce89a7141c267d3eb199913361b28ea0898b046c9dd44c394da3a049f444bfa1aa1f1a252d3eb171910ae75592fd18c110963538b8c88431a3c3468424882f05245b144158f0e4d8a209c37f03dd0fbe99e90f707dd103e3c287c51006100484c86c729650d2e1f981a5213e426c1a5877a879b0f1418a909325a1052e906814b1ad90ee62a7873910060f346b0439b8dda17d21cbc281072744549b8437793ea0cd6358804c865315341f988ab1ae253220a5c19b0d1e014ca1990c123aa2034096814b0e1a05d441b92510e5d0c6e1e192f2848b1394152419b8636066c1228417082a4fbc40a939910bd0c6e12285570336150c20b84150346141c29442458336091418d893f10f2257c280840e863709144af82450336104c20b854910f2051c18d88430332245ca37873d0f520ca218dc19b048a21e40a385490826105c18d87a50653140425f431b848a0c6c69188ca863b1ae436d424f814600620cdc24f048a))) (q (q (ReplayFast.packedGroup 6 0x4402085c02f07ea1e8481880f70c9249042188129059e042c92d415785020c1c0ab83f5206244041eb82410c8e199c9634307818e091a13fc0f70c92511a131c0f70c92069c16782630ce5069e32487208283141c29f862d1dc21f1c851913915dd02aea19934b07a21f2c0d185070a7e15643168ee10f8a1f1c39d90a3106e06dc3e88d61015611dc0a086870c3a14a425681a704fe0c1c1f9877a8f4300bc2b687a10dde4d9499783d30c62403c30f8623043a50cc57e47a1805e1d8c3cac3f501ee19249f68783824e04a43b2c03501a51d8e1fa828127bd1d3652b9097150d1cfe6918a388e030fdc2b4841102ee2fdc9b383d703ae03b40ea868b010a04aa198cd2314950a6e1e786231b2602dc39c873f1f1e1dec3b2829a83730214139415787ae031c469936f260900be2a08157005e012c0dc8701066229a20dcc157005e06e42838331879e155c9f583ef199506e6025850727d6309a017c157005e06e453b402f805e055c19844fb95664d4c54343318a820cc454992bb15650cc62a08d23066213e628393eb17110cc62a083f10e9906e62a0850727d631720abc1b902ae12641e78623180e0cc20dcc02f02ae348c29f83cf2272188c8518331048a13ea0abc4990a7e055c025896b0096141c72e4157805e06e4691853f02ae1d8c9f58b6a82af348c248853f07e609144de878302ae13e23c1c431160106e60dc802e82af031c0ab41b98372124429f84f98f064fac2188c248373124429f83f109f2031c9828127025600dc0ab80e70371055e0ab84f78862104a0abd305025600dc093805901ae4fec21880eb09ee06fc0ab44f98f2a348c28384f90f4213ee21884fa8f4328b429f89bd04891e562ab84910a7e15bc3e389bd0a7e155c2b787c521364e643c9c43116291e0e28384f914d51df64c587cb138513ee28184fa8edf44e453847638a0e28e23b0c0d1227913161f88a388827141c28193c6805f10c4262841302ce00bc554467f87de2aca1e4c6290cfd07be1e481ee88571bb4215475f87b24e6a0a1c4c902851d7602583ac8eb701646ca420d821208321d1c26b2549091e864828107ea0e8c1ea824683bf077ca75475987ca1d823a3caa9093a2ae2209c747098a14fc1f383c50aae104a3a3c491098a155c21883cd15211c5e1e084128a0b0f14209c507082509162ac88150e8e1f1c6c293cf241a35b42b7869f0c6e058c06b8244898b10c42628a9f19be14142a08716898b10c42a0849109890ade24c89c5079e188c15b4755953e12644b9475196464d2c672474d8ada141c3a693fb22162cdc31b80d702c61a7c152474d8a0e3c223a0c61f28291cce09680048e630d9ca668a448e4f455c3468cb884870f641cc872704851cb65668e0716f51c9e0ff838a8e2f4fac65b46e1a732128e6118b1285d7013c09341d78ad20bac0eb80c3017a03b402a81d883af15a4175869303ae015407684a28d270f6c0aa81c08cef1a9c547465f85b229d22cdc36714e5128e85283a9094614b2180c2670b8d0afe1e591ac83b7388c9fc913c8097076c02593650cbe076c10f8541009619248fa84310af6155c5e480d70ade1f14a3f905e84eb007c38b83a28487428c2cd404b8cbe25ec025856d23923ff2025c7270602090c02584310129090e32f897b0a82155c8bc856f04ea1f143e3909b214619dc39886e10d264fec15f896d13ba090c4e9467783b60c041ea868a8603076c39383d506020e0c0ff9097075252c415594d30cd6505a180c65f0e4e076c4bd85410e5a155c2b787c5213608c432783fd051a15b431a873122f23fe413a83010a221a8c3b5843f0c021f74801921f0cee3fb496f8fbe8e633c249e792328e5f368483e472d8ada47240ed83f70cbe25ec84b863522f23fe22cdd3690b351cae88e8d8f05551ca612b823d208d191e323828104b608846cd8e3302ea2d2c03c472788622012390c6730ce216cc21884390c1117562fe801a876318442ea83b08b7716ec19f40cb87ee032a204d04507aa3a0c204471f80c204da38cc57b2142388a106c01f041a1c5e30d8d7c8e2b1a345bf4247848e0aa2389c3af027a462a384cbf326962b92345c3f70712101a157c58b21b90806100939684ef0abc25f862a84df09dc345826e8e0b1a9c64546d984e64bd4888417ba36e03340bd40cb8ace10440bb80ca8cbf10c42a08499093e46949f58cc0847f520415741df9fe608fc7e4417b83be05ea0cacabf151a522c519418383063b0476581951d9d195e2c39276826706b409945c1a6320ab22dfc1ff23b242ea2d2c06f261113de5be8709173d138ea5194ef02b912fe15785bf055107be18281452665076e0f784bf03b513163ca9412897f15040f7849919ca4aec65b41db93fe13e40f784e303b64fac4f643738c9e0c44146823103fe180417e8fc3200e1da42d28e94850b0dcc7f841fd851a3f0c15481fd05090dce88d81fc83df0dcc27284e303de076c32f40df86220a3411881ff1f8607dc06f85a51fe21184803437383de195a15cc4270b820ae20f7c70503de0f641b986d9097e131424c8543174a35a427b843117390dce1b991f50e0b1b6438283c305c612649688c5c8e0b1b642a187870e76046ca644373a20a1b641e183e706e61f3c387840105f60b8c1b38c6486e71b642a183731ad11c0627c8ab28db3) (ReplayFast.packedGroup 6 0x28cc0578328800b06d4002831c836b292c51f8a1b0c3e0f9c3e5871d04aa28dc17282f70152468451c90e9146900160028a9b144a2a3c30f83130f961c746c58a6305ee02a453990e914a10016084855f036a187c1628861144e0c4c1e8871d100652bc05a909f241a35b40b88004836b157c2a581a5154e28cc1e287cb06524a4436d8a71015206d430d847725a644cc97d8af50f0a12d455f431d863a2894540948b15290c760ca82c515422a0ca458a26858b152c1e292910e810a1654f8a930b8a290a122c141161605245994141828a051c65240ab8a82050402580ab09a5005e01e8016848305bc35590b283b30f740638693038236dc0a9851f01da038a0dfc9931b26272a0b3c16f02da267a055c167015503ce02283ac815702ac079814180960112079c04b075902ae07980ab0096155c0a08497024a33d46bc86ab02de205c87990b319e1050607980ab1a46012c24b853f024a0fb40a084f10d56236a0a0c53f176649c477040f3828203cc0558d2309e2155429f856f0f8a426c6bc8cbf25b2441462c41418156012c0df8d2301e7012c2ab80ab028214fc12284f10ade1f143e3909b214635e407941bf892e33d20a0c5070a7e129429f8ee1092e336a079c40f06262e42071c1d90a5e0482055c0e3220a14fc02580ab01c603cc2ab85070ade05040df853f0a0e15bc3e390a3048a44e45af41bf8f8a426c120861b050a513a0a0c53f092103ce0a080f31a8e2eec28f925b21e204c40ea805b025105060ab853f0aae0504278856f0f8a1f1c84d90a30a7e35e4122913916b905062ab82c50f8e428c0ab814081c715b402580e30a0e1bcc75340e38096348c07140e787ee031c6db93050a3e4d9c20880e7037e00dc09540e381c60116358804481c714fc07142c58a7e15b42fd856e843303c416241418d62000489c859881c7155c2b685fb0ade1f1435880010b26092c21240ab843214fc02580ab01c6155c2838b27063a15bc1fc80f30f8a1f1c84d90a30dc618dc88394da81c7348c2ab853f0ec6038c27882450ade2ee456340e382822b52055c219009602ac071853f0aae141c2b787c70e761f1484d80f307f212443709483220d038e69180ab843214fc02585570156141c2b787c70e76141c29f8491048a038ca7b4491a7d632ea055c0ab16b61f1c39d8d930f8a426c29f82451af21d8c5ae40ab8096155c15a853f0ec6141c2b787c70e76364c0558b66881f09146bc8aca863b2c9c566824587e62f1a10cc53f009608642ab85070ade1f1484d93eb15fe3a9458d42198aae14fc283856f137a1f1a0fec6a5166d012e02581fd0a8200bc54f812f878a0f9c2ab8e430432103c3c3909b21460c74a5e40b387ca1332017c02f0166012c2188746805f00bc882802f01660fd42b6852b009604bc059804b150a334424e8431198104be568854309f102ce025802f03fa02cc521931b025d02ce02581fd016604be4bb849f08622aa2059c04b005e07f42ab80b31456055c53483cf0cfd02ce025802f03fa04241f9886b07ea0ad42a180f70ace19249d78431048a441c2358aa90e7629a49f7850329e24fec88580b3025e00120a5d0c11006427c0a541fd805e44142ab804b0ada150428384f903fa15ba025c02f220a012a085c08b0255012e085804b092210c4520440ba1920f541408247097e43b42e083890c56096c30892c6858b020c09442b78d1a29aa0dad415154d042e2ac853f0ada069c3e284f70add037e1c1840a8097037c0da810b0f8e428c06f804b093219f2085c7c5213e037c025853f0ab244ec085849907e6270c38b89ec8217042c06f83d7005e0fd43e2909f2136012c2b6920d1b0a44540b1869f050e472434491208217037c08581b58aae14fc2b7849912f5042e06f804b0f8e1cec085849929f9042e2ac810b07ca14fc282410b81be042c02582b68217037c025802f07ea1f1488a909b213e20a4162855922761d843be40df81be14fc92c40df821606d406f853f092e049436f93ea89470a04469410b821606d406f802f0f9e1c3c3e2909b07ce4cfc32a80f70ace19249d7924106e710ec152c4710341042e08581b5092210c45c942a386fe50c2074c0e901de0062142c5590f8a427c89d87c721461c9a0dac5590a7e06d48b541fd834e1f120dac7c50ada069e84d8d850d3e4f3c31b909f241a058c6b680d70549038e39d8acd16ae1cb206fc1a70216037c071828506e5038e071855703f9038e3e3873b29ee0dfc25640df8216069c01781b50ada1bdc3668b6d1ffa144406f838b29723f9206fc109056a037c3a7872501c603dc7aa41fd8a7e0a8a0dac2810ada042429f82b50dee1b341b981fd071606d47f241fd87b20c44146823103fe0aac0fe87530ed6125c17e41b58f8a427c6b693e103690dce2ac853f22d50a8e24b86df0add069e0d3802f01ee159c9d78127025211c43b242858f8e1cec2838a8509460dfc1b941a78216069a0dac7c50f8e427c88c873b241a061c0da837f1625069e01781090ada1bcc15181a70de60a121b9c5590a7e3b842b787c70f9e1cec38784a325f650c41e08aee850b0c44118864f056a0a3414081ff07b20dcc17e83fb1f86363c1428768895b141c2ab853f0ade1f1c3e7873b0e1e53dc1f38401226e0f04563421f949e0dd434d410b821600bc1fa87a1043e)) (q (ReplayFast.packedGroup 6 0xcc691897d03322a2c1fb854b07e2438c4018809101a426c3b9870d0ad64ddc8f98ac11462104454c8549020100ce55b854b14fa2924019897d03322a2c06ec7451d5500ce53e8ab705ce00cc5248a9910ea4e14353881510321c8c39d90a30e96035c06e920d02e23a5c518933b02a100ce524868f0796152c01990e31582069c40142e786622adc5378323092e2a2c0cc897d15321294524931b05cd12961e783f5093f511489c449786620c8c8828a4914de0f1c1fa8e5715310c8e198849714920c8c54581991a4625f2191c497149229bc1988ab714fa1a3c6dc8803101a426c38682d91b2625f451887010645125e5378ab7266a2a62248c3c129bd07660eb81d8881751eca484331956e0014205849123ea2a9452483e5066112465528a6f078244e4407870f25a22a6223bd2c32745102e5528a7d07c60cc6552918d299a2af2191cea515810b9e0a18ac0856f03441238f30825b1534a644007a41a35b46c2812d01ba1a9c003428981ea049a104c37d06ce29420cac6a70bc101ee03d8a4e8143166c53a4005800a02843774101860a0f2c1ea81c1027e2af434a938106460d640f88d87206102d631a900a800b028455b8ac50c3e51340508ab7158a187c00280b50bea29f431d84d2816b0284080800528c2292455b8ac51462313423b40a1800a08240508ab914d202d41798976816b2ae416d8a7707ea02d440182ed05121d3205ad09b15724ca41988a428143001410480a114e21dbc3e588031466426c0f484a5149502861048631016a06542a8931107ae07a489080a105ce0adc16d849b12d90b9e15b82e705e6259a173d13910060fd488a42b7893625aa0cac61f05cd02d605a81e9032a0adc89c880321360b6c51c938514e50ade30f854b146e297c9e8881521460adc36b4195816a4cb409f81e907ae187c2a583f5230e0d640ca913905da200c84d8331146a425c25a43318cb64f3a0cac3d7230e07a49888a37032a29342f78fff222e3ef411982491f9a3b4c32d9239201106561fa909714c619b453040b5816a287c1e791391006426c0ca8a2127a2127a0cac3f52652286ca1a8a24816b187c18987cb0e3a02d4401880d213e1c347ab81950816348c51b419590a6042415a9329032a28da173c0d11e56091e12380b1015e287a123c965016e25aa104c209048e2ae44bb833105ce29da198c331220a290a198c97715724c7453b83f50502313488a8a2b10064cb45a387190206044427d424784120cc44bf854b092207a4525824714fe036439186a71535091e0f48a4b265a06a41fa8281222a432440190e3151a091c1998c7b065912464bf8a3323e61d0c407849686630824248833103d2126c4b3433184120cc4266849b12ca0c4c401909b190625c2269d00f0b3e404a266c96d26462882248c3310412126c24844ad862a29ca248c61f0a9625b49e8881521461b5c346897888174c8c23b43318a96082413a833121920d64205849103da4cb409f84ad096b28ec3479381147912b6864828107ea0f5494d832d0b8628d2248d1051435102e30f871d0152102a198c20904ea0a041fa861f0a964454401948d0dae1244996868d048f2a241fa903105020f5494d832d0b862962104d375048e2ae4515833114ee082424ecd23148508269e8881510321cec3a58209106d0cc69ba8a2b265231345214247848e0cc4252909b093912969c28a9a893b4dd45198803092f4cec55f4247a6ea091c24b849d093f348c50d449d8626200c84d873f1a46320c51e4497848e187c2a593750212157c23b8a211c26205485186d70d1a28b223bc55f0c3e0f44189871d295e200c40680b510ae427c386920d1ada1ccc7ab42478c3e007c9ba83d507ea0a0499490c906b2124450d83d106261c7440480a90ee643b412382a908ee28ea248c28107ea187c00f83d522e244546268803291a288c7588a250bca013223bc1f1053e1a3c86c4329a14215ea18ec5c1075e16ea0dac12d02a100160da831d000a2a7c24d8972858b19dc6c24005863a06d4002832905f60bc44b8897d12d60b94162896d03da259a18ec1b5000a0c745528a9f26ea187c318840e863b06d4002831d156e4dd453486310c42103e378900e863b0f1472d82f110060b9484d840f08ee4c6c18e447785e211dc9ba8a63058a28da23bca49058a2a62207ca7d26ea297a0dac00515722a9c5628125036a25fc1778a71081e292c0f6862e881f171455341b5824a0f149ba8a710ede4a4452582d7265229fa0cad20d0e6635b2002c005032a2adc55c8a9f036a0ca617d8976836b4ca41728a76832b06540da83290c3e152c1f382fb0e820bc44b28971101e25ac17282f70e3a0954387896d12d202a48748696836b2a9c4bf8a3315360f9c17182ef015e1bd453f8a710e3a44cc1ad82810c360fec5464195832a00140da840e863b11dc6bc831d153111de560932914f5103e5188a2726520b9451041b5836a2a3c54c82e5063b4ca453941b58626200c84d81b5154a4ca46418a74836b0c4c9bf880e832b00145538ac514662a6c1f393290f9629fc5388195158635e440a881b05ba2a341cc81ff14b9065651987cb14e206545df84dd177e05e40bb804f265221dc218859f057201f2002c285036a001418e8a9b12e24c8c512431d863a0b14194c9732646289a18ecaa712fe) (q (ReplayFast.packedGroup 6 0x1ac400083998d4a177a1c9cd3d23ba1f12097c541025d0c2e1858391888211342278f0082fb3dac7b1818d1d8101a6034817c8107021c041801886e7517c835436f82624602120c2410f6e50e2198c52f177d08261988209190a0b74602433198da33dc1708bea86571adc00042eb8c021892120c55b048105861f986a502c10b9ea0692fa85a70ba416b8bd285a314042f342c781ee53a2162c32b0dcd0ade1c8871085230dfc2e942858d4a4cdc75242478d623364000424381e20062111c04f0241082617b82e517a5079e141939283cb07940f3877a834f0d843a441738ab61a9426887b1267905c61f984c482bf0fcc2bf414d8956194a080d01b26ed036e5df80f500d2456c920400b977e03d4112805b0015030e2a885651a562efc07a839d0a5a071406180bd0262015490b822481430f442ad94ae806707fc1c190971aa24f4ca5840158152120a005c17705d5001e07882d2800b001401980a1001610ac0038a7701ca290c00a89771d561d2c40c9385152500560728007148629dc9ba80db1455001e00a934d000d03963769460800f1bb400394611436259c1e891f30fc62912003c0e50abe001c8f98739213e426c75584ac800f001c4b640e59442259494a8a24800f20740038978802b42a41ac86ed0af21394a30934d002a286c51e8a450d4e530a00ac3d50dda15e4a3090a928ba0e9c1d491af0a42053406280a9269a0d641ef84e50abe03947328101106e1ce484f81d301ae04a400a911e82032894516868d1a9d039631a8101106e039439c93bd1501040631a8100829b0aa40958127097e4e4c01c80592642099c72f80190a1653ca005c0a100660014005839b029a0344376815f14d225dc8c18a2a82bf0284019800500160e6c0a682470ab90536005839b0f29002e376800b14d229dc0a68977269a28ac0689182829b4d3451583b904961272005c6ed00164d3415b400b8dda42a4005815f029a05c4921840d07ee1f2c51b414d80161bb40af90a9070605320afc55103d215dc51e85610286291a005c15f269a0fcc2af86ed0af2041c31b800b01ae42740e9400b824e1e0c0949327001600540494171943e288416a8a1c82bf42a41c1934d029b18d408080e50f962982083c6711b8e19ca080ca2301cb1a3c08340a18066001408080a101ca2a7c0a691f5147d05360a689730a962a3c33b938502e61c8c40a83ad01ae1cec851856123e6438c3249241091e289c1b98a82829b4ca49ba8a3f144e2a3c9c29347102a090c54140e581ca05348fa8a42829b157c173412d825a0d8c87a412d94a20dbc54040e5a3ea039451e83e70e61039632482810a9603941e2812d0412511c163885a825b445416887851006035c148872281cb157c1e2864905020f24096822f29fe216c3c287870446426c88a90a302be4e8c1d382c725ca1a7c07281a6825b1924015855f05020fec85d861b0152505438e880f02e21c3c5a3817529fe04441ac875e814300cc08080a114ee04b44bb82e3153d04b69ba8a2b153e0f8c8658a871526090c20a40db90d6001c55940a18066040405080db12e629d41f8812d12e6152c0a6849515390536513855107ba0714445813f15424bb41d6412da3e61d0c407933b1541036e09680db147e294c53a82251d222a3c1c5934881b729d49ba8a2710c22a84003c3d127424cf40a68803213e426c6b680db000d04b62a58a75050a28fc1f89375144e04b440a9377154603d41128bbf024e021405f8054850b4dd4513854b025a2054162412da1460e6487181ff150502860198101025a0f9c14280a105c60cc2142c3e7072602842a582e3078a0f9c4b383cd12ca432c4b781ff07321e1c14243cd8aa20f740e28971027e050c74283ad0a2a25ba1c9c55f07260f34539439385c6362c433897886630b744b440a18142533453c412d806604b4080432387ce09520d3c6850d0504b60969375034e08241f3825508fe22aa0d3ca2105ba2872096c3c50a960f9c0d38323015204b438e88ab0e86186c1ac880f0db61a146d7822e86470f9c0d38331045e0c8c4554331a5a60a1c30d835904a90c8e117847f04a90a1e0ff90bb0b7e1f4c9d341a787ce4dd45128367299a28b20b8c3cd1449001e7528006820300cc0028101034e29a40b8897705de2a7a0d3c1a714ca05c43e59139144e200c2a8909b06460e841439120864744341628a3e834f0c8c0d39105146d0c8e1e0817105de44e4407870f050b4b444b8417182e24ca414242e7879a2a4a0b8c17114ca4ca451f855f2272200c84d8315151d05c60b89329146e069e2af83cd14c505c699481710f96286c2488a2482e30f04994855107ce44e4401880f05d2427c84d870f080205c40a8822e82e303bc7078129146a0174414415187b6391c0a981d5038d0406080815114ea297c177896c82a30544532865f12e5054616b82e312d504060808a9f14d20b5c53b4101806605442a5810114ea297c1e286230dba203c38792d114e504060b88a6507c60404531417185ae0fc489c87cb1006289c84d924926ee2a8c5df8677080905460a88a7514be28e42488a7282a305445328a371b16219c535415185ae28fc89c824b100504061b394cd14d500ce00282e7006647d4002833105ce00cc55b854b0ec625f40cc8a8b05020fd41c98a4880670cc41738ab714fa) (ReplayFast.packedGroup 6 0xf7c588815b028e18d43468f8c87bf0f7c5c184ab0cfa07a431a822f070e1a3483544ab8cfa0f7c5c184ab162207a43784209828e3dda025c04b04110b4e02582d2800b012c0024205809608123c9c04b13a11e0e025945e8efb012c623476f809646323b5c04b124d1d960258a488ec7012c41f4761809627da3afc04b181d1d760258b768eab012c53e4753809628623a7c04b14011d360258a0e8953012c25444a78096129a3a4c04b18c51d1e0258b1c8e8b012c64747418096333a39fc04b198d1cc60258cbc8e5f012c680472d80963422394c04b175d1c9e0258cd48e4b012c63f471980962d0238bc04b19e51c560258d148e23012c5d046f780962b5a374c04b17511b9e0258b8e8dc7012c5c046e180962e6a36fc04b17691b3602589a88d8f012c552469f809633a234dc04b19c51a5e0258cf68d27012c60f4689809632a2341c04b13d11a060258a8a8cff012c64d467d809632ca33dc04b158919de0258a308cdb012c557465f8096273a32ac04b1855194e0258b688c8f012c61b462f80962f72316c04b178518960258be48c3b012c5f5461180962bea2fdc04b165117e60258b308beb012c58745ef80962cf22f3c04b132917960258bfc8bc3012c5f745df809625f22e9c04b18f117160258b048b87012c64245c1809631b22dfc04b168916ee0258d128b37012c66e457b809634122b7c04b19f515b60258a088ad7012c65044c3809631ca256c04b187d0f7e1ef84ab16210f7e0258cb30aa246bc54683df276a32c21efc6f100960f7c659855126224cb401e804b13d62a34659888b195e002431a8ca3011e1a340388ed687bf012c65985511b6e0f7c318821d016912ae657934b15190f7e3468cae872b0abc86f435786ae2c4c1ca8b1b00862c621abc04b072a2c7437693d900961ac458d86a51d5e156c1ab87a9163a13948d7853b162e2c641ef84ab09861f24401439580962c741ef8b19162e0d5c3d4856b16261bb49ec850b202e2c54512841b072a12b40c88ff1238e3b6a2b5c79307be2c6458b84fd0ad60d5c38586d106fe28922b5cb1910ce200c84d854709fa0f7c1f383570f52106c25e851727461afca6644ad80962c741ab870b0f521bb458c83df09fa151c36885e90ce619d431b86490c362bfc36b83f11006426c3748517097a106c58b435790120d5c2b58b1286af012c2568acb1012205c58e856d07fe1bb49e7863716320f7c2a383570dad15b64048b1907be151c36b861f162d12b62b68b131a4612b44c5456d901215ae4338b18895b12b41ff849b162d12b60258b1d220a2bfc07282d915dd0e4625683908acf0e3452787371ed11576378932d0ddd156604f811f29110d561f383548aaf0a04a4c90c48aab1a9c2f692928a8b13745df40db8aca036c47d4543a9760da44f645418a822b6c0588ae48a8302b40578bc08a7f463c85d45358ffa14b624384d88a57009c2d188ce8a5315447234507809e04aa282c68f0e29140e281872f1b42418436090868a071a143de8da120fe1b1c83143919ff2400c35e800086170c2c1c88451088a41b21b9c04b0c6a0dca27dc04b285d13e602589e913ee126450944f7809647820afc99d02be279a015c649020600aca2344f18de24efa277c0431761091e025824689af135c909447787ce11da0ccc04b0331139e0258a1289a7012c67744cd809632b2160c36105810fee31083fa899312ac2758534898f13ac0a644c58cf612ca261c4bd08f61b5a25fc28b0fee1fe484d877127621b9a25ac3dd02ea43120aec13502b912b68618000894b1a9475f449da2860ed2121c1e7048510562a3841485a30de4168414d8a8e053224cc5472711104e20993b2805f00bc62b430f82760c3a0f3c0bf03cd052e9a3814a852f126414b8f328933355481944978dde422214cc44b04a20a6220ac69526a6458426344059ca60eb20a7cce5029e32521fdc61f18610a6e0d1829a87df1a340d2c7fb27cd014e84f81a503a6079402943e380a648321efc68d163106fe0df8a0c81572d7c1e7933d172d012e055804b066b0d2c19a422d845a04a205dc28107f6189c05d425784a6095c7ed43938e523d021a5c4c9008906de02e808c803717e42ff801a836b019c13940df87a6037a0b8c111038104be1a588028203534c962405380a606d40db402f805e02ac0b8804b27e60e4c53d402f8202348c017812f015629d2080c02f015629dc24c896c805f00bc6918101025e02ac541430f8d020c3a0f1c0af015a3062017c02f03c61d721e6c68d161900be0978101079a00bc1d681e389de078a1e6d1ad0aae0fbc64b41fd86d64e0a09cc6a50a890406097810103fa348c0558a27153e075c55181d914ca44e4401909b027107f6080812f03f90f261b6926083fb07f4055875483fb02ac01783f7075a07f474083c912f21a34142835920610f261fb85571d4a205c8798499156615ac97f93da83fb0eb41f8855726ee205c879856b0822058c9ed8a2c83c71a942a08b36820307f40978100827335e4547410181560fc402585430ada348c3798a9f154603d408083d126ee1a942778a65102a428c11281270dba34ac5df9217017e186c23d83a707521ac402d852f02720fec83b81e3210507f6055804b0a860f241bb897909ce07f21e4c55700960f243ae84c2879313bc2a181fc8773))))) (q (q (q (ReplayFast.packedGroup 6 0x45e47c640b18c6a056c36491791ef9029e33f84d30c7e1cc2050c68f0ad5012e05380a50ede012c1c380a0814f029c05885ee814f001405380ed0a3a1cf43b9868f03dd03b600280a728661d1a058c0a7291619dc31f8746815f1d542d28724814f012c2fa86812696133202ac0af01620cda025c0ed014e03b4691876f01da348c084805507ce075c02581bb0b7e1df412a41bb837603b4691810900aa078413f82d30ebd078607680f5024e03b40dd8d23021201540eb80f5015207841fc93df0c924fb41d783a129f242d413141e186aa17120ddc00501da348c084805501ea06ec3c2909b056a0f9c0f28637248e1bcc0f041e58dca0b5c353865483770b5c1f140ed833203b42ef80a50bce0fdc1e883d3080e0d643c9926b09cd05e61e0846d080103b60cc80ed0bbe140427340ed8332139c3c9874f0ede13e2073ccc1093627ba071c5e70ec21a0c2ed84e681431bcc1b940558e9e1cc436380a103ae0152050c76f0d8e17ec1e887310d4e49ac26940558cfe18fc269404b8096348c88280e68097441469180e30096028418d80048097012c07188111a464414002831b0d3e19fc2fd831307960514406870d037634ac5df80a901ea079c1ce83a900aa048415486f9010a51f2025c04b014f079c07a8d2b177e0ea40bb817900aa081c111404b9a46441407180a10c9e012c05481e505ca1c72050c5c10d3e1c5c05085fa8097348c3279105177e029c07681ff009503b61ec82ad063a0aa2053c3d902621fbc07680a70242016c00c40e381c6031c12e80f503ce2efc218812100aa02148cb40e39b6e147c063825d01ea038a18dc64f0b620c6c172c2e50b8516c617285c48637153c1e286dd101e1c3c172831b0e91068e1e88091034516be57082e515b9068e2af81a28b5b3eac78981851f0d065e7628f95032e3e4a2b4c38d0ad1165e1bf86988ad3087c8da4567825a0d74541455582b6159a291cf970a463b4a2a2c43b086a143a292cdcb038d148e0c28f6e89ff3e640c28f708487090c7df85ad1f6d090e2d885af1fd90446a0083d9018e07040a98243022113ee570934b17d113ce35884f1800213be35285c889db414c23e8f3a82471364a6a41118222048a239cd070d56332a088c3d903ce070402f81108507065c7ca417d82fa0a0c0c281931f290a0e76781891d8909de0769252817f148c92b40a7850602fc053847304ed134628081d0899f133c675800519a213445d580a516720f441b686a724d6342a268ccd1150a0012267c00507ce0dfca668d0a87df133c95b42d185a24ed4277432787be052459f42d185a2010c59f829926524dd464082d7189d0b4602185ba853328544bf82991406219c404870b0d1a0dfc280926113f10a6650a83ef135625fc3a992ab02c614040e889f880e714040a4869106e20f941df855f292201cc38387870f120c9c4d686a302d21dc43858027064a0b442d8829887df27e4542897e81cf039c32382e50ebd0fa63778ae681cf0b6c17885c081b7039c691864f0de20fbc06d40e781ce441426140e787d217e407382e50d350fa6691873f0d360fa433683650b9a1cba264cae70eed115e6a086fc8593051c16443ef8a8a15e215bc64f09e107461b682b68347068c30f81d0876713b41d94337866e13443478a1f06222bdc0ad86350a0213ca19bca1f15ee0fbc268861102920cdc57e86ed15e20dc424c8aee866f134457b814907de139419b8ac70c2213242858aef15e60fb41b0855509f62bac5789329077e115c4c244c989a22bdc0a48af9099213421f7ca1f09a20c441f78af689f31a342a38e1689a3134457883c515ee2bbc1b386a709f113465778611066e2b1c57684ff15f21a942ad92ab02c635e440b90f309a22bda27fcaf708622bcc19b8ac715de287c1fb84fb15cd0ade35383ed0d1a0f2493582b70fed13ee27f8337158e18443768afd06da15548828aea89f349ac50f43ef82b6523a1d9c37102921d5a19bca1f150a2bba145c4f5051505be0b6816f172107a60d681ab01d203bc1d58003007a001497081c79b4e347c0c28dc281e71bb499740cb8766027419b40a583d2001406580a501ce1d34273865f0a961d843c9836d07dd039e38080f2814b039c1eb83f701e615a42088549038e14940e08bf71b1a165c052868a81cf0f5c1fb80f30ad210442a481c1027e032c0f490970b2e0d6407384f8819703cc6c684fb0f42032a2d2c7490c7e00ba052c1a90222029419644fb81e61e8c08483f70ad210442cb85a509ba13ea2d2c3f701e615a42088d8d0df649fc98244fb8f2a165c0f484fb0b4a0e0c26586010f06104c7fc45a587ae1d2c34544fb8f460f5c07981091b1a43bc2cb83590a7600140f487a521f613ec2d285e489f743ec2d284fb0c5a0fbe28083ee8f4b09cc88292468f2b1e5468647a381e60fdc2b484110a92535a3d0c037006a4c123cac1e90ddd1d2e0f4819881e7348c07941919fba3b4c0c88f6e8e670424079431f8e7e0c7c2b547138b6e16f433a43e38c8e367c32a41e58b8a0b942df41d3902a2064391873b21461d2c99d83e283a30f4418987e90e3a200c014909f03ca074439981d28cfb534c8de45d38cc2196c33190848b87170c30f85d28c8312bc9ea8713073e0aaa2bdc4c30af60b842f044ab888a19020dbc261036d0f7e65784ab151a) (ReplayFast.packedGroup 6 0x14c005869b0ade031405287110136130c1fa80a102ae12b407383cf093d0286005869b0136130c1fa80a50e2215bc102854b01420e5c25640a18ada066405080f91b71026e04d856f00161a6c05287110ada08142a580dc8137002c34d80a50e2215bc2a5809b018e1444209872f08ae3f9c793868d0496120440186d6813712b413e84ad079e188c2a5800b0d36029438880e7025e0b9a029c05300161a6c05a84c301360c4410283d70c9e05e406381e702e203c409080810af505e616d84ac816b014c005869b01360c441028307253612b417685e08137014c2b5856f0c9e187c8a6880310121dcc05083cb013615b40bc831f03e2128c05a417980161a6c84d80a50e224f44261409b80a6126c2b7405380a6072c196809b02f244e4a4689e326ea305a05ac63104b5026e401832d03960adc05280530c9e026c4d18b7d26ea1a3c31880b4865b0adc00281cb014a0cb49ba82c113450cb615b8005014a4cb4029864f0c620b045cf8b610d1a402c16d83330c322dba173d1390dae1a3461e425b8c6a327c80541cb8936014c15b80a5173a03e40bcc25b0dae1a3467c40f99006026e84d809a80a7186c08b81a900a64dd41ee80f9014a4cb430f8a05173a4c7463783f5050243240999171096a0cb49e440f98016187c66f40538c3e188461d400b82f2072c029820d05ce002c07c8b6085cf0b9c005c2ef00150b9e005817905c63022029c053001705e400589c705ce268c1a88a0485cf002c0bc89c7220a0b5c4ec40f982f20dcc2a88a671286067c07c81a1182e32ac61e427f870a3b2a0bcc17901cd096e2a3854b19f105e612d8179041a00140058d9f0f0a426c6bc83ad0a2a0b9a12dc00504b632742a580e706ca327c114417982f2014e073854f26c61e1c39d805284b70f9c12d8005267e1e1c851827f293a2e7213fc3bf0abe02cc073425b8016101408b81ab06220f9c1b9825b041a154484881fb0a92484c929425b8a9e31c4a458aaa82f3002c0bc89751956281a0bcc00b13c625d40bc82e700160f9c1fe851504fd05e600583c504b60eb2005c1cb06ea00141f3837f299a2e7c67c8179001630f20e5c1cb05cd0dd61f38375155a0af467f4375878a096c0218aaa86e7039c1b383e1299a1cba173c3e705ce5334555836981ce2a145cf42e787fa4562056c36d0d4e0f249e087f90a264b5204dd38501cd014e08481b1299202a405692cf00a61e1c851886719f1014e1f383c308020bd41ac8bed050e039c29e8c9c80530f141f384010f0a426c9e7855f213e39a43ac878721461ceca668f570a9e35843e890cb106e169c343802905ce014c0b4816501361a8c307850c86a3124407340559312015458541e383c627021a6c1931e350ca60be8004861f150c4da42e5932e26ec4d883b313690b360b6816b17c50b2e1b48c86858f0b1c1bd83750cfd0b1e30e83710c5d02b605684ba85832a14073420d841a2b3c0738a85145108360738a29165e083459085f9255609ee0b184d0841b0f9c10680e684b7156c352837f08ed08361db8b2e81cf039c12d8cb481cf1cfc07386ed01b24eac2a88cc315224d2c58a40e79982039c39f81091992036c5c38d450a96187c0d18b1526ea30941e7865b21ad039e13d8cb50e7e083458a80e7269a3322106c3d104f632d44f7873f19821e6439c8743213e203c1898cc90dda0b0462d83f5041a430489c82a71912309430d828108110b0613d8cb513de1cfc16c8c2501ca3aac5c3427b87fa096e1f39159299a330a10aca9d196a2a145c941e98a0227fa0e9c3e702f106565208d7f173d038e2808a0c81b311e43528cc4805f04dc0718199005e1bdc3a385f503d20fcc205830506c2361439185fb102e03643bc85c506a20fd472b8215078e45c419b414b8d4e0fb41b0830521361dd4160877b0dca0d443ae827b27ad00be071802f0dce066437185db0e5100be01780e30ed606640a58744805f3f7c07180d9033249f4860802f032a13dc62682e481c71d8c2f3825b0d9a1d8407183110a9e0f443c99385150a074a0a5ce4d0295096e07785df0ec24d5427342399116045a116c68f07bd07a6353874682770d347a240ef8ab603ba09bc04b048d03be0258376818b166c33d80c5150a1b7a074c54b273d03162cd80c50cf6190c0258714818b0f7c06280e90dbe0fdc1f440e98cf62a142cd40c58d2e19ec2cd82390b75004e18d86ed07ea0f5414090c9045a004c154825b0aae0b32009c22d00260b1c08b401387ea0c6c37683d5045a4a6c864937502b60314187858b0c36007c14083bb2952004c8ef808b06510316864822d000a03149ba929b02b60a041ea831b26520fd4155904504ce096c16682cb091207a407780e9077604dc09d8372861f0014994861b0c56007c36a86150c26476c38f811f061e0dce5fc817c845b0a041164329a1920a041ea8329264222c2193ccc9150a2e8a18ec6a50b310c6e1fa84c907ea10341d0809701ee10dc8ef422d87ea03dc11642e58d2644e434442b59e7e024a111c2230c42187c5e04223899e188c5e240ad851a088c69380ad1659064e15a819303123ad215acf19031a3aca13fc98f140e18e44fd426387be0514193422380aa349a0f7ca07165e33e49918d0283cb1a9c58c41d1932607444c541e18d7627f427c8a0c837717dc2ea40ed8d92)) (q (ReplayFast.packedGroup 6 0xf1c8d64217842e1a7a16fc3e729990b2e1c580e70596524c08a875b1e950b6659280b516450b2e08e8eca825b04b41658bdf06be2f52165c35d05950b361668b5485930eec76642c39b360e748834233846645920e4c00103921b0435f8ff2847f51741ea83a9047d0a6e084840905c60bd45e741398d6216a400082e302710a1614282fb05ea2ffa142ccf105f22fa2134c60f083a174416187f083c33fa418f8ff281c7038c35381e0842f1d041b383e1299a1cb20fec005188606ce1f382bc834f49048d7418f878606ca0c6cecb1fb206347c940f393ba261c4ed82c9137d037e20987830c6a14447fc40a1828e131a04cc02b172e037c5b2872901320f545c586a7031e03cc8548b73070629145bf8505079602840d3418f842e2ec206fc033134e0b640158b9701322dcc01989a70e52063c5d886ed0736037c569850524d1063e01982f3134d00ae01989a7087e2e941f38a4506fe026401989a70dea2b4c17782e316ca2dcc1478b8b0a9608a4342850500562d1c0ff818e8133026401989a716a60bd45cb4099842e2ec404c8b6503fa188c5d241fd96ca00cc4d3872903fa4c448bf8ad283fb2d9401989a70e52034416c839b16e5026601989a703fa02645d84217806602644d341fd8e520f545a98033134e03cc16f8b728133126c5d2403380662dfc5c5830507da085c5d8809916ca18841e3850527720d8435387730ef21c2c1a9832124c2062452240998e524dd4569821701322e5c0098b730a9e00cc5bf81a7171500ce10b8bb10e5207f41348b9725362e2c5b98c83102a428c16d8b6526ea00cc2a78ad284d30ff410b86f1042e1ca404c93bf15a507f61428ad304d22d945a98217176242c4401880921361c2c5228b8b0d4e35e40fe8bad08620e82142c729042e2ec42a88151174a08641024269842e1ca49ba8ad304d22dcc0098099172d09a65a9821705c22ec210bc72904d22d949ba8ad305ee2e5c00986ed16e62e2c1428e6516a6085c3539247209e1ac415788550bae0d0c823428584d22d94394937515a60bdc5cb8b8b00262dcc2a781a716fd09a6394826921520a6a134c28505d209a45cb831b1cca2dcc16a8b5285d30ba439442858e520a14174c6ed05350a16142829b972e09a61348ba4850b0d64394831b16e615e42728b7f04fa0fc4394868f050a2eb49d58ba50aa20a6c56942698e5244e4404880f0e161c3c1748b53000e09a456991990aa213940a88a450a0a0f245c5426984d2291217bc3e705ee432c5bf42f797160bdc40787d11ac21a1430d835b06aa02a496992a716a60b745b9435b86b20d8c6d78b5285ef1c3c3a192fb106e0d641b180a9050e2d4a04ccbb107ce0bc45b282f716a62e9430f809917161c741ac835b01520a1c5bf443f85f62ec21e7c3d1079e0cda21ec235264a46aa21bc3a9290a1be220dc37506a23f9a205c98305ba261a204cc6b13fe0b7c5f444058ab61a9423b402f821200ba1f4c43f0be50f8e21f84a8878310fc253400b8892002a1dfc44b00150eee223800a8767125400543af89fa002a1d0c50900150e5e250800a871f111400543758886002a1b9c44f00150dae229800a86d311440054351889a002a1a1c5f100150cce2f6800a829b13ac0a64331888649d2196d2e708ad05c61ed8170864f009c25540cb874a032a096c12d0ace294a01bc551038600dc3eb431f8882002a053c0a70d8d0b4e169875f05ba18b209dc31f02763d1c1a18f5e82770d1409d431f9e863d620a5c5b92395026e04d85130a321b6c0a5880286170a542d582bb05fa1da43b387e50f1a160211dc28107aa0fd41dd41bd837a050e0a183ac837b4efc2a88db70d6202940bf932d0dda18c40b586a706da08ec6c2900d1f4a205c10e877907060cbc0de822304663e7a038c071001505362bf814d0d1a151c1c787a926d5060e0f98182860f047468b42e78bb2078e296843c80ab078c02a42c586fe27f2160c0850102006215ac05b0569096e27f8ed484970c2c234800a842b484c29684c4841b14b4a6a42058926002a0f8c26b0c15072e03e84cf0396198c7ff41cb8cba072a0f7c52d0a1d072e7f4866108f6133a0dac5d90c050656198822482f306d436c4145828a051c60d415787ca26b2097c6ed06350486352837681f3381c0a292ca81df26ec02189b481cf039c1c0837d06d62a3a073c59729c1037635d86c281b713b423d8f3681b3066405640b58836002a056c4e7015a1d849aa85de815b157c07786cc8143144c04dc3ed0589014e1bc84f50d4a156c25f404d87da02b2005c04d00163384029820d26962a72026c09b01420134029820d000a35fc67c91f31b26281c61e80db01ca340a050c0a100a6083405a8aab01f24cea05ac2c10143013402981950419013602680a100a608349a58368809b026c05a804d0af102d604d80a12556058c39e873500a6083437680e706da02d406d81ef028e512a05ac053041a4d2c681404d81364aac28784df009a039a050c743101e014c9ac820c8137014c106866d26961cba029c00b00a6026c05a89fb000a028463390e500160b6461783dd0aa245140e284e519c204fc34680ad01cd02d6029800b0142319c66f809b26ea30bc89c88030186092c5c940a1a20a014c005821480a7014c05080a5064e2ac2050c09b0aa21bb49d580d88137) (q (ReplayFast.packedGroup 6 0x29a02cc0b30a5202f4059852902aa054c1ed930f000a01dc061817501f607b402c80a503e6019c16580c71e963f1415d89af047a3b2a063d4bb061d030e059852902aa0f6c98780a5025d02f60eb81948167030c0858005014a02f406380ad0aa204b44dc89b513620dc405989b3025e0f740e2813f01d104be5de86b5033d02ce05280c702160324059412d815202941248253025a0324204412d84a609241c2825704223ed2063c0bd00da089205ec10b000a04b40639105017a0b4c05340bd818e1a7488280a50aa202f41c28ecb087a1e42096c005014a02b402c827f297604b2085c0c3051200140528635071a087c36240c3814a0b2a05ec75b03ba494c2f581c4816744145de405b871a0fea02cc05900b617749ff81c280b31594929841100b20e7457440afa20a0b4a053c0a50c8e187488282d50b810276052825d027e00140ec82c7013a18bc31284990bc902760ec9105014a029c16e80ae80ef02941c54051823e123433781ca805f08f402892f10b41008e1cb83b3099d00867ec8ecb00163f5a003c5b30b6a17f42ff8587022e00bc06284cf07660a64010831f08f60e3c6fc802304da3c2c78a85730252001c1734023818a0ecc14c831f08f602d403b80050046419c1b68cd680ef37e41c7831f022e3c2c78a826f0ae614d4094402381023fd40118fdc804300bc2fe85ff099e0ecc14c80c5022e16e42db85b30b6a08c403b8085010209b4132800500920e847f6924d1fce46e426d802120a6416481e90271f4615cc14a8057090a107c82a4077800a17fc2fe802f099e0ecc14c81290bfe17f42d985b70b7200bc267807706e60ecc14c80f7091a02741aa902f06c60a541079247208502762ff802f0bfa133c1d98299025646e42fe802f018a16dc2ff80b9099e0ecc14c80f1022e027429685731fe10276024803d038d01de1d98299018a045c6978f07025202e400283a11dfe15cc2964073871e3b4a012c3f3004900be2ff8205005e085c01780730bfe08143308077008e001410285e9074211d41788c95000e0d7416d8b2318d21e5c8e140778cc217fc10285b90b6e16cc2da828d1f7a402c2108fea808f07f4618402f80e617fc10281170b7216cc2da85fd1a46011c017809d0cc215846fc80b30aa20cec1ca8005201a01dc136852d025101de6b280770e0902ce0598d65000a056c1228f8b06321ae2059c26d070604ac094815b000a027c29191b701a5027603985ff040a16e42d985fd0b12161c6a8801326ea425c326815b000a0914330865b1f1100be374809d005e02cc3be83d505560014a19868907064762059cd611006426c9c28740813b0f5c179877d0e5a1a3424b404780e6348c2ff8205008e2e9c2c18004808f161c2c5804680e717fc10283970bd201cc04e8991141a0ebc346933b10121c2c36586a713e102760528091934a157c506800526aa27c2039c205072e27f450683af0d1a219c404870b0da20b14002401b81660d9405e80731a4615446db801b188a30745b394651819006e05980bd0aa236dc039864f0c6246642b190f11a46496c0d486350186047c07881d50a1e04d417680910d620ed404e810b0c2e006a085c6d90ba5027604e921281232d545fa8bdb17a20f1c04840c3a33204a422e850e817b466430c80f70a1e0864a74835d071102ce15b807380e6074c00285511b6e02cc05e86b101861bb40978d371cca05fc7d885990b260b5427740c399da134465d40bd8aa202cc723901f017a054c1ae815500e6074c002816304ee030c85486ed0af23994197850f010604a40318d910599030e5cc816b197502ce03981d30aa236dc059934d186a326413e8317071a0d6c401909f2136030c8cc8b99279e18f408581cf01ae53a4287410b80e615446db8c35078e1a3c1ad88032136030c5cc8d850d461a848cc84e510121ea43b9880b000a0de40b2816919da143c0a48547082a105ca74810b064a146c06b80a90e0616121adc5511b6e154a18bc073000a074c9a68317193106969e08513034902ce00281d300e602cc280835b18aa0524348804d18c10d6e002850100e6074c1cd835b193205240268cba816733b40978c7c80e700141e2807305ae31f488280330abe02cc66942d783660012039c3650aa236dc002810905ae3074625807301862d9a1b2c35d082646620e9c41b1766029467a85511b6e31440028cdb06ca074a20dcd11000a106c67a81bd0249106e084807307be0d742a2919883a7074c26744138432143a204c38d28cd0eee1dd8efd06d247ac832436186c23b341ba8ed086c30da41b043fb87f60e3c1ba8ef687e30fc476543fb9de60da482843f1871e3f5a1ddcefd071e41621b1cf0d06d20e3c83d91e720e10d861c78fe886bb15440a8404381322d340218b5486b732643488cec86ab0e3c1b9906e86a71ac40008d2d09dd036e276847f01b50cde1fd8c390c42188c2674145828a0cda164ced105923b3a1a1c38f1db50c867f8912f249e401c182c3691db50be67f88375200d0bde973924f0255060e08f818285b30b641268b2483c3106c0f0404b805e17ec1e286770e8e0d94a3582f70f0a012c84d8d790e3100be01780ad1a460bde3a38677150a1bda04dc6a70d1e0f2c04d42f58a020132179c0c70ca10a1e3cb828685d3056c31a8f7285c7019417342e1851a) (ReplayFast.packedGroup 6 0x11c17081390d52094c0ed413987ce04e415e8ca482734cfc3c390a3293d02d62a58139016a00cc12986a9078a0f9431982ff1919094e1ba900283b7339464a8149082904e62a584830f36202c15f86dc811f350405386670cd6066411d81a50316094c28781170c36007c09c843b03b60d848fe93f9011e00e404a81c104ae0b0c16791cf0d76098419e80b084af10ec0ed92471136266c4eb89dd07ca0af2129c1170476062c30d801f0a5a0926287823a8273104411e83f9027203ea11ed24b0872078a0fac77f0821029e32b80a70c61078e03281e2814f1bc4056823b034a062c30d81172626008c009823d0396007c2cf82490252123c8d1824703ea0014053815b049a3db41ba8f810d6e3dfa126c263040a0912124c0f103c5091e02f91c1012614b4932423b9a8208ec0f0400b85923fcc0058fe884830e7421b423d8076436a11dc66b0cae02b205cd24d017204a2090c2ad024108de7668fc7046e3eda11cc3e324aa0d22117c3e1076d053e59187e9050e053a00dc26d03c1005600d801484430d7400a40b3816600520d3c1a7002900de01b80148027004c00a4217a7560052108c33b0029083e42a8014817f02fc00a41fd8a5200520cdc19b00290396072801483f710ac00a41f3a7b200520f6c25f002907ae445801483bb4d3400a41d9a77e00520ebc1eb0029074e9968014839f42a400a41cda62200520e5d3750029070e40380148383070c00a41bda49200520dbc561002906962b880148347142c00a419f8ac600520ccc6ed002906562bc8014831f15dc00a418d8aea00520c5c573002905a62a8801482cf0dcc83c40ff81fe12720aec15d071e0dd4788415da0e60da478240d5802a00f409892171116154406a40319ffe198c7f580311fea062425c86bd1f2e000427084f51a2100c600a8feb006204fc7ff86630b460dd4285815d0a463b4c08e88cf05323f3493d812882bb11741ba413382ba14e2074d1450029014e002801500a603a4099822f070e03240f6934f031904de9bd8014826700541ee8551038a00549ba8053070e08bc0f6813f0266142c1d68635000a3f8428282910d5104ce0298387045e03a41ee82810e560fc2088d1af002903a600a937507ba15440748605038903a606f845d002a0a3c9ba885c81bf466400a40c9802a0f749bd40c58d4a059c7d24023804605a404840c38316067a033d0910029014e00a83f52622032406090c9265a4dd41ee828103da0e2403381950186014c0db818f0266132c2828d4280a700540f6932d027e030c9ba80051b064b1c24480c5075a037c0298b7881bf00540f68d83258e12240629375075a18dc061800504820262062c0150aa206a42b081fb047214e2061c01500ce0654864838907ea45c400a93110192030486483f5265a4dd41ee8281036e063c690813280cf00540f69375265a04fc86483590122030c1cd8299000a031403389de818b00549ba80910a9607b4996813f21920d64061839b053215440d4948d1006426c3478dcf26da0eb4181888b022e08ea061c99f01d22672056c60b000e180a04dc65724cd012e409947d04b100560618015026e1d94373809b0dc60fb4353836d013204dc0cc80ad0d1a4d2c280804b034a04443294015800a068c0258a850e4e030c0cc80ad150a1d042a5824707ae1a3428080df0222195406286231012202c21887a90f3602d400a40df81be091a0d1ca8526961c9a0b2cd5d0251030e37980c2818b195489c874081870594062876f000a04dc10b854b03460f1406186e70d4e49ac04c40c383460f143b780c308021e143c3909b21461b7430d94370ce1068e09b81a282cb001409b821702ca068e39886e102d6134426941658ede030c1e290bf2045030e09b80c2807700ec0b24199848e066406fc43101bd067e7628bf103190656002855100e2222c399405387961a3c029418b80da06340c58282831f0a3c110801882eb3cb423e8fec82d30814011829882430a5c79e804681c7027414c80ad0dda0f440d8800501c605a4353836d24d6048404c4169815a1bb40d8899f02430fdc57385ce81c72a149a589f2813b0274048854d07a2187c86b8e5b10121ea4401909b01c652bc28b8c83000a27cc3468501028e1302071c0e307da4bba071c9d5220a267a04ec09107a2396c401909b0c9e18dc31d80e302d20ddc09086b11af202744ea9457133d05a604884310409038e04883f30345024604880e313fa02b44f880052556058c2688a0c81c700141fe80e313e10596020812a82ab4b4c05488370e86203c0ff83d91c66285c99d87d10d0a0cfc19c813f06b20a840c789fe82a7272c09789c507ce0edc4e1412f9396054c4cc89c30abe04ba0a9c0ad2556270c13d896a825f4d544b5412d87d60732085c1851e3903ee358812100010366927830081870fcc1f386e0817b4fe42ce40b38a160cd200ac24d097a04fc28d8015038102be1c78ece813b2724318900c80ef02b4052932d027e001403b809d0d1a0bd44cf409d815a001403b934d05324cb40a993110aa205841bb888b0666027421d8174814f0f4c1c1909703fe52c41599340813b02b42a8888b0c6227247ff860b000e10e43014077815a00149a68299014a269c4f980678abe15441b686a7037a0c54445881707420ccc36740598166016406c809d015e)))) (q (q (ReplayFast.packedGroup 6 0x256c1bd8028809708c41c6804a813f025c01993b519d9025e9a58b2702c22b3203fc6f10725018e05e838a809f1a9477d4031812e00c41cf83a7081900c6031811102d2065404f804f07a60f5403f80d1264e034c006803f246a3ddc0888169032a00140a282450c4600c424681070226149c05a404f80c604440b48559032a001404f804f01a2034c00b8041007e1034056848d0c62163c913810702261abc05ac0b5000102b68db819501e20e0c05681b881e30014291810907125314a1594d301e2193c33a867d086200042778237064e055a078c223224a3b22027c063022205a42ac9365257e03c4027840d0752048c38d92df0555048e206811102d214840ca8233071212340838123027a0cbc6a8809b06a6083c1b04233832a0e0c0ad81230279018e088816900c64524a2e80d10636440a08dc7090706046c5858b170c7e2cca08dd43326963292085c11b021508b62328360842f0d1c1a28f908427001c1b0420d8d4a10920eac3d50482101a0e2c0e31305064e34783cc8323064c4c940538342014a0b2c4af0a1d02ce28780ae80d701ac0cc816480d704ac017838704f100be109801525be092a013c005004e092ca2d80df02b643ec0c88f6c804f04ac00a871b091a009c0ad802f1fd1009e09580150e363fa4095801500d612346e08109005e06440138ec2805f1064125812b016601ac00a861b003e0194084816903960754017813f03a607141c6807b074a489c26b91b4805f009c69c94e31d85009e0138fcb005e4002104c58f244e1ab2102cf231fb60cc47eb419393fe181c4f3410b83260d340858eba84070df420241f98122188c0a941ab833219ca066c5411a3902ee0d583f9050202ec953913f019a192a0f1c3d11dc907861c783751e25076e783836920e905be0b78cdb02d62eca0ebc47b207a41541348f5c836b04fc09b400982d2002205ec3f702fd00260e983d7001202f20d8c47b1f4d06961ea808b04d609b49a08047012d057626e815d103e10a20aec1a509ba0574112817e834b05748e280350512137415a415da26a05720c8cd2d0e6d057626e83ad24221a940ae414f871a053a012c025132d0626094812700be12da0c2cbe717ea1b4c5a84167a04e415c119903c8277456c09d80470cdd04ee926915b0ce504ce0b4818e815b04cc00a85d9015a45d43384133802a062c08b81290bb246e40f180050352056c0e3401d80be12148ad401588ba04a4095813b0266068c0b3803d003a1984116801482cf04cc09d81670cc200140d1818904c63b020b3c167025204ac09d81330346061401e801d0cc200560ad81cb034600540d88005026604241688635066e075c0b783990d623eba0c2c13b000a04cc0c28661021218d419384551efd062608481b1002a074c0e582d1066d061633083df04c605240e5908082cf04ec0998661045904ee22a813b0c9e04cc0848167064e0e240e7807b1fad059e1758128827704ec0cc81cf21d60e220abc2371d8e11ec11c414f80f63b2a09dc387016618d476b94070d5104ce09d815b02d2044409d814f08ba04cc378414f82b6117409481d9033212343378601071a053a09dc0b308ba04ac0ab813b02ce103a09dc45d0346348c09d416788ba059c0cc81d321d619d4094823f013e034a0b3c45d070e06420abc45d0346089479f8522829f01ec7ee41338c6a00140d18d23201608b42828133027705fc2914133825204ac6fc818b034a00f40ad919d002a05b46e881330cb612247d6413581c62602039c0731fd6119409d81350872053c24586ff000a44bc7c281851f51053e8978166827704d4781912f1e1d04d61b48f03026a0d44785413588ca137437f8523000900c6318800502b6148c7b78f97031209347fa846708c600c2064c035231e03248df40af85ee07840578006824b017492f40e188f60c2a057c1e1000a0e840ca866b01c202bc7f340e1817e06540cc866900be17641d1901d01be156409040d9808e0ab2005c2c900160efc1b58fe6816b0654287821702d21a9c05a82091996200419040b58d4e2c5c1ab820507fd028e03683690b59016e03d805a80a301440948127006a4b8c05180078c16001c0da40a380a204a40d2848f024e028c01a8047016a034c094805f034a123c09380a3006a006404980d9024a080c28784dd061a0382092c1a51aa2023c852812389ba05fa06cc129024e00d402f809301b23544378909702b503660ff815a816b011c2e980510252017c0d2848f024e028c01a8019234608842ae863507be482c09883b5000a143c11680e10b8e03640fc812506be04ec82b9041123e4182028c0b50316045c02892130756029e292800480a302d405380eb0316011c08b853305c6078c2c38123001a10b42ae80d300a204aa091c18b022e14cc078820c816b03c40c58117016a14c42998135024502d60c58117016a04e61d59212816b03ac078812b007a00640d69212814f03c4007818b022e07ba047c6410a1d011e11d922d000a023c05381990476062c3358d410492186c00f84e5022e136c26c846b08e210ec2968439177e049c0948247015201b41608047039601e41da830d0d0a04fc9a880b502721c742a586d710121ea41bf82d882733f6c1ba8fd6816b1c740a78ad1078a0dfc0ab40478252049c01a80a90c36473c06981a1016a) (ReplayFast.packedGroup 6 0xba014c0030052009c00281a3075a00b4017c0ef1692058414d402d802a00b46a68ec8805b116c0134029804e06ac22d81f2804f000c0148027003e005c0cf81950c12011c2dc82ad017e1db2014c003004e353400f8005002e005432791bd0a1e18248f485b90c5201cc8dc84d50052045c078818b04ea484c1c580ad117a087c71181d7012100a60cc8720804f005c00a802706c205740d580050dfe0ae42b44027802a092c214800329de070a00fc0150866176421c822c802f000c00b8bbd003b19140cc858f0ce1005e00b81f30006005c0ee80d1000a066400a801d1aba043c09780f305aa071200ec003002e00140ee80151c3600740d183ad003e04bc81a82d501e5007e00181dd01a20054a6b401d800603440cc8ebd00060244097862300e5006606f80d0802f000c5de40158006025422e8003012a10d49ff93dd227a000c04a8075086a4ffc0ca93dd0386000c048866700f9004e0348328801f000ca0c8041049d0036001819112f1000e009800300ae065403281288007007c009800d02d200c40018005003a06640c58033001e092c045809f000a0dfc9da809700a1003e00180130332003400e818b00660fcc00f8169000a19a400780d708be027c00a8d6d213e1e141e28400802b04ac0028359005a060c0cb400d833e0634001845b033e06340138013000607ac0188005043200540068087103e141c09591750032005c01f803d0cde12cc0e391cf0a7236046fb82430075009e00180eb08ba04a200ac19f031a000c00a845d0033121c09440158006086400c8013033e063c0cc818d006200149d78015001e19bc22e8433025600a406991cf02a200bc024822b043e0e34013804b02ce459477c852b208101260cf818d0006117403580128077004c32780050006042412d85cb07d21f743cf83c0805306b403c86290c4e03fa00ac19f0026000c10c8019031e06640c681eb0062001400e8667002a088495e9175011600ec06983cf00fa06143a8838104060b7c014403b8cce06b40cc819f208a0f6429c92e909620e2c90d40318026000c0cf821900764b7c8c9842f0b6e01242de866f006206342318015025204ac11080eb09120064069904524564d12018c0030862004c01d842f0b16161c3568713031616dc8c983908027004c00fc4310005004e009801f0062067c02b8133025604a40758d1b000609cc01f8063005d00c6009819508b6000a00fc01300ae0654088812901ee00740958031003e02a429d819f0266001404080430b5e163427d401f800608c46a6845b00fd004e378801d02fe004c042801f07721ac4041808f094a024c05480b7055a0c7200fc085000a007496f801f25be1ac4041808f015201f4049c6a50af9020e330900c803f1ac4267816f073206c480640138006029c045861b0c620acc32b93130136007c00981e71fee1ab42cf8083001e047c057830901260a7c201845d0a0502be001808b07120752053c085077204ac05486b10002023e25280050e3a187c9a58472810b000c10c819f02d2072c10881510c620052040cb5917fe0584601401d9a460072032c00308b63572031d0d101a500768828003021208945df80f51a5610c402b808b08be1164748852f00c6007422e86f11ed2193c1e0879d21fa077c7ed878f1fad01460148bfa803b039c3ff817e802f489c337400f8252000c22e81c2800702bc001800f00ae02040c58117002e0b040d6801d00ca02e409d805080cb003c02b81170006005c16081ad015e011c002818b03de049c00e91a3010a137403280d300a219bc13283a30846069404782a10002226c10b8c5918be18e457f408f815e01940078057022e000c00b82c1035a011c04084dd010a062c0f7812701a60074028866f0746023c0ad831104da099432782310212226c7ee81131f6901960078057022e000c00b82c1035a02bc0b28047031602cc29c846f003a468c04081510c6a01441da81bb0cdd005e0078057022e02bc0c580b3035e03ac238801d091d003e057800f035205a408b81ef0251003e0708129022e02bc00782e303160492007c12900ca02bc095800f002e029a092c0af006b46e401a412383c2076a089c5ab052a0bf490281f68007045c05781130c16143c05985d903124ad4032848d0b6603ac243867103161bac171801900060eac01e80a6822702bc07080570316045c287818909aa04e2070c2f706c102ce0db80b281271ac48aa84f080bf3fa423e8f2880af065422e803509ba02ca01ac005006a03c40898f9d032a0be402f91b323fa3f940c38f76806b03c47ce8109015e00d4246811f0126193c33986710bb20e8c2d992b5046209948098fd51e623f0c02b8293083d024e08980e0806b03c40898127006a024c070c00705f1024e17c81a70c9e017c049823102120e8c09286651fe23f548078f5501c23f0a089d24f01e30c140518f13225e0d0c78340a3814644bc1c78ff081470e3c0ed80050dfe028a05ec00d006a00da05ac4dd047902c61138e0a8143038c4c5403383e600cc05083ed170902ae3528173029a061c93540a183e600cc0508b99086202ba050c1f300664ddc40a87a7147e02ac56680a1172d02ae0f9803326ee205485181cb015500ce16b8032815b08d411890fa80f708c403d814f00de02c204bc2df012d00a60198ced1676)) (q (ReplayFast.packedGroup 6 0x4c0b4818d09ca00040d1807107ce0f141bf83fd299a26b409f81fd070e086c6464013800600044b880130d7627b41f394cd13e5004e0cf8003000206640c781690141003620283ac8003067c00180010332003c0e7818f099605a41c1815b01da067c0008199031e001400781cf099605a41c1815b032a139429d8359001a004c00b8141028e47cc39c873d213e1cd400c8b7f022a04b200cc19f000606640c78005032a13940b481cf06b24a0c072816301a2067403694d6802f1e2c7b9816302d64a0c2824013823a03e2006c19f000600040cc818f000a003c0e784cb02d20e0c0ad81931ee645b400680d1029203945428ad2801b067c00180010332063c00781cf070600140b484cb032645b406880e5150a2b22000c00302861a9c009800d000a00041b3800f055e005c21883a100e2109c7ec801b1d9d005e2938000801b001400180fb00260d9c1f08017001a140427c85cd0039003600183c506ce003c4c9800d25a20c8c3c3861b0e7605540df401780260f1400b86330056067c0b481eb031a06a408b80b4802f08bc009c003002625cc06e81e913fe1a34353804d24d64f0c09f83bd026e2632009c0050d4e000c007801900021ac415790ff150a026400f81a3002606f43068ce5164a0e1c3e582a71866186c0ff801725a6398405d866f01aa05e200fc3b319c90066280800128561a342938ff8802f000c0cf841107520e741d3924b001e07fc29f8df50402535c01e81f4802b50cc00a8b3f1666187c18881930c6a402c32b931303ca043200ac69502920c4417440138c02003e0098649288e000c009800f050207ec002801701fa040c00a801f00320094335913f0041009600980170c92041a00cc01302d2014a00ac0130206003c0fd91f5000a005c3248673247a011c0d18015003100861c6802c8033000c1d6802f09e500560018013050200149fb91fb011a081c0648037071a0092007c0130c9200640d5838b0006004c00781050c9200640d5802101a2001400b8027002a03340148f291d6e068c1b440158c9e46ac6cc94d7002a0812014c003075a4ed402140278006005c00280130c9200640d5800f0042009408194a523f60cf48e7866e804b000c012802c8043000c009800f020603f40828649003206ac00b8027004205c40e091fb041607643378003000a087c02381a3060e46ac17283ac8043000c01381690352004c00780fd020a192400c81ab000a005c3ad86b518a6442401080032832032c10a93b6804f05a4009800f020603f43248019035606841c6400f8026192400b819f2482009c007818e804f000c012c45d0129003e0018013002e44143248545033e123c238801903560014012910901a2033c00781fd0043016c0108568804b005c00c8003021e02440fc80250346115402f807d239e08241958174804b011c039401980261924a2380190596000c00b80130032040c07e801f02a60244012838d004e3b6c22d91b90145009e0018013031619ac0d080d110a24a3c03e4025800600640028017002a024400981051bce009c0c580290cd60092014c11705c500960018017002a007c2f481a308c20eb406d8025222e02b2013c017003e116c1dd402183463cfa00fc0030681007600192448033066400986490ce2005c00e8e1a802f004c8828003032a066400b80130c920064140801f1abe529404693ff040e0ab41c6866b00f2183433c81c8803f065400f80210862011a010c01f0026006491e81950332004c073801723d610c430480211c6e0e3200fc005032a06641c5817f018500660018019003e092c0098649033e001401480270a6e4b9a014c003074213d421883ac804f004c3c08005003e00640ca8199004e10c421d802902e200c2014c38d043e416c1b48ef4804f004c3c080050032007c1258d99032a06640138103006205c410f80288063000c1258d991d9e3c9c7f98fb904a20332014c003075a0e3482d8ef520523ce4128811905c9009e00986490385007e0098649003e035c0e1401f800602540028195033210c41d684f500da1654165801501610066001801908be025200cc003032a19ac8f580050332005c00c8609074201cc2dc82cb02a6024414a847b205d006600181950cd647ac002819908620eb427a80190006001479e812101224a740a58f3f0215005e0ca85d90bc6000c0cc85910866025412594dd0716140a009c013002e06641fb84c8802f0b2c00180050026016400b8003002601642058003078600141f3801508021e1c4de8090802f26344ff81470d1a0bd44f640158006031a009c017003e004c0138029002a0ec40cc92b50b72444a00ac017004e066400a8031065a048a018c0030026123401481a3075a009c0cc84e503ba0054a048003000a04d40b680e303a100a60f98027804e004c00f8545006208ac014402d800601ec2aa4029800600a40138005002e0054764802d0aaa0eb40d182b906c100c6334845b006900a6013801702d2019c060802900620e32014c01700ce03040b486b3004e001401480318a8a0682014c003002a18d410f84e31c461b12013c013002a0654334801704960cb40018013002a06543348d4d000a10c41d68ec90059004e0018015004e00a421880e9038605a4a7794a302b2004a017c0030716039c358817f009e01bc062402d8006) (q (ReplayFast.packedGroup 5 0x1ffc03081810862002494181310ffe0184052800106de060400384dd00150006000800d0862000a006c479002a0832001c035001200340e981cd0f42000c84b80550706004402e800f04e207fc018400f80b60144a58400d802a000404c8057002a00049a580208003003400480a50001003600487ff014a1564006801300b200e400b800f07aa03649394017a6560022009c00d00120fdc0449097001a08c400487ff014a15641fb8025001e0f54203811b00762c34583826700120f5494182a9009205dc9ad8046801f00240528033007e014c795400d80121ffc01a9283009e10c440f40098012004c006800f003a009a007c22f003a00ba006c00d0012004c011800f00ad0036006801382d2004a006c009094a11e2004c009003a0032004c009001b005c00683ef008600aa00bd34b0059003600694330049003600b83ef0019005e1bf83ef07a2153c01483e1003651aa00ac01f000a10c49da804680134d2c01d8ce48003000400a40078002001a001c00300110036006801680b700040f840598006465202bc397002d015600191fc80a7000c02a405180020402027c00324c50136001817a8097000c1a74049833e1962023c0030759010e1778016807f000410e403da9ae005a01dd323002d00de001918e806b000c04a4033800218c2018c003019d00be00083fe805b0004678402b8002313a014c00119ad009e0008b3e804b00041ef402380022caa010c00115b1007617d80178006007c002801709ea10c41bb40178002000c00b800501220a642a5861f013a00744c9868d0dae202438583c901410076000800301220a6430f80170a96007c0028169014a074c03b813f22f21b5c404870b01d2068c1bb828b02bd005e0018017075a003c00f4017800600740028021131a005c4ff40218002000c2ad8005003a024414c831307a2200ca57909f13ae40fc88289a0803f00040018022803b000400182990122408c407870f078a0a8c002401b8452095414e87870d0a186c054873b17b20ac200cc0010425004e000819a801f00040f6400d801e0a12000c003000a006c0b4800d0032000465c8017075a07ac00980bd10b9004e0cf80030032006c0b48005001a00040098cb9002e0eb40f58071022e1a340c681a91dae13642a282a50c69005e05580170299006e006801900360004547401b801a00640008b13269632e200cc19f0006004c0cc818f000a0d2c1d6820f00e2003c0e7819509ca05a429d838306b2000400c80f906ad006658381e31919005e1de81b4801b00040068005002e06cc58c40178026001400083ef09d2332a006c00500060dfc1e2800d033e) (ReplayFast.packedGroup 2 0x1400080030346011402340038002143c0048003250613740004003800200340d1801e8003002400181d3000e00040be804d0079001e00483f718021ffc000800302fa074c01e804b006e01040c0824b0862001a001c00300021bfc00c40038862003400492830262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32954 : (runProg 6 (evenMask 217) (s32954,get4 s32954 0) p32954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h40 h60 h62 h63 h64 h76 h80 h88 h91 h99 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R (R Z7475 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z921,Z4854,Z921,Z921⟩,⟨(R (R Z1629 u16 16) u64 64),Z5403,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2673,(R (R Z6340 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z173,Z4123,Z7830,Z173⟩,⟨(R u93 Z1070 93),(R (R Z4979 u76 76) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R Z5568 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2939 113),(R Z6566 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4382,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1227 24),Z5105,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u60 Z2258 60),(R Z5769 u106 106),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3321,Z6842,Z3321,Z3321⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4751,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u60 Z1433 60),Z5242,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u49 Z2495 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3596,Z7255,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3975 u76 76),Z7497,(R u1 Z36 1)⟩,⟨Z968,(R Z4907 u76 76),Z968,Z968⟩,⟨Z1735,Z5439,Z1735,Z1735⟩,⟨(R u62 Z2749 62),Z6384,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4170,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5005 u76 76) u106 106),Z1131,Z1131⟩,⟨(R u40 Z2049 40),Z5612,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6690,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4486 u91 91) u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,Z5138,Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R (R Z6933 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z618,Z4773,Z618,Z618⟩,⟨(R u93 Z1486 93),Z5272,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2524 49),Z6162,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3701,Z7330,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,Z7585,(R u65 Z68 65)⟩,⟨Z997,(R Z4927 u76 76),Z997,Z997⟩,⟨(R u40 Z1829 40),Z5469,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2810 u39 39),Z6428,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z281,(R Z4218 u102 102),Z281,Z281⟩,⟨Z1161,(R Z5042 u76 76),Z1161,Z1161⟩,⟨Z2159,(R (R Z5663 u91 91) u102 102),Z2159,Z2159⟩,⟨(R u60 Z3062 60),(R (R Z6749 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z460,Z4538,Z460,Z460⟩,⟨Z1359,Z5178,Z1359,Z1359⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6018,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3456,(R (R Z7053 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z718 u80 80),Z4800,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5318 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2556 113),(R Z6230 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3741,(R (R Z7409 u16 16) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4077 u76 76),Z7720,(R u65 Z125 65)⟩,⟨Z1023,(R Z4953 u76 76),Z1023,Z1023⟩,⟨Z1858,(R Z5526 u91 91),Z1858,Z1858⟩,⟨(R u40 (R u24 Z2856 24) 40),Z6518,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4322 u91 91),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1208 24),Z5077,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u99 Z2235 99),(R Z5710 u106 106),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u63 Z3229 63),Z6799,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4659 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u60 Z1417 60),Z5212,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2409 109),Z6062,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,(R Z7169 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4827,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5353 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2614 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3800,(R (R Z7441 u16 16) u80 80),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R (R Z7479 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z927,Z4863,Z927,Z927⟩,⟨(R Z1654 u88 88),Z5421,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2678 u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z183,Z4135,(R Z7847 u64 64),Z183⟩,⟨(R u93 Z1083 93),(R (R Z4984 u76 76) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2019 103),(R Z5588 u91 91),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2949 60),Z6638,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z353,Z4406,Z353,Z353⟩,⟨(R u93 Z1286 93),Z5117,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2262 60),(R (R Z5797 u102 102) u106 106),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3331,Z6863,Z3331,Z3331⟩⟩,⟨⟨Z569,Z4755,Z569,Z569⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R Z5249 u91 91) u102 102),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2507 113),Z6126,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,Z7283,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3990,Z7515,(R u1 Z40 1)⟩,⟨(R Z984 u91 91),(R Z4911 u76 76),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R Z5448 u91 91),(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨Z2773,Z6392,Z2773,Z2773⟩⟩,⟨⟨Z247,Z4190,Z247,Z247⟩,⟨(R Z1142 u88 88),(R (R Z5012 u76 76) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2056 40),(R Z5620 u102 102),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u60 Z3009 60),Z6704,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4495 u91 91),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1336,Z5143,Z1336,Z1336⟩,⟨(R u109 Z2318 109),Z5980,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,(R (R Z6940 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4779,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5280 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),Z6178,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3710,Z7383,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,(R Z4050 u76 76),(R Z7629 u64 64),Z87⟩,⟨(R u24 Z1001 24),(R Z4932 u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1833,(R Z5477 u102 102),Z1833,Z1833⟩,⟨(R u103 Z2823 103),Z6436,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z290,Z4231,Z290,Z290⟩,⟨Z1193,Z5060,Z1193,Z1193⟩,⟨Z2189,(R Z5668 u91 91),Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R (R Z6780 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z475,(R Z4563 u106 106),Z475,Z475⟩,⟨Z1375,Z5194,Z1375,Z1375⟩,⟨(R u45 Z2336 45),(R Z6026 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,(R (R Z7069 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z722,(R Z4804 u102 102),Z722,Z722⟩,⟨(R u29 Z1506 29),Z5329,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2575,Z6240,Z2575,Z2575⟩,⟨Z3760,(R (R Z7416 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4083 u76 76),Z7730,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1030,(R (R Z4957 u76 76) u102 102),Z1030,Z1030⟩,⟨(R Z1870 u104 104),(R Z5533 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2871,Z6542,Z2871,Z2871⟩⟩,⟨⟨Z329,Z4331,Z329,Z329⟩,⟨(R u24 Z1212 24),Z5083,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2244,(R Z5720 u102 102),Z2244,Z2244⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6807,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z517,(R Z4735 u76 76),Z517,Z517⟩,⟨Z1421,Z5217,Z1421,Z1421⟩,⟨(R u109 Z2421 109),Z6078,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3546,(R (R Z7191 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4833,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5366 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2628,(R (R Z6308 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3816,(R (R Z7447 u16 16) u80 80),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R (R Z7484 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z933,(R Z4872 u102 102),Z933,Z933⟩,⟨(R (R Z1658 u80 80) u88 88),Z5427,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),Z6360,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z190,Z4146,Z190,Z190⟩,⟨(R u24 Z1098 24),(R (R Z4992 u76 76) u91 91),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u40 Z2041 40),(R Z5594 u91 91),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u60 Z2962 60),(R Z6650 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4434 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1307,Z5123,Z1307,Z1307⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5839 u106 106),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3341,Z6872,Z3341,Z3341⟩⟩,⟨⟨Z579,(R Z4759 u102 102),Z579,Z579⟩,⟨(R u29 Z1469 29),(R Z5254 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2512 113),Z6144,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,(R (R Z7294 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,Z7546,(R u1 Z44 1)⟩,⟨Z989,(R Z4916 u76 76),Z989,Z989⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5455 u102 102),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6400 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z263,Z4202,Z263,Z263⟩,⟨Z1146,(R Z5017 u76 76),Z1146,Z1146⟩,⟨(R u109 Z2128 109),Z5639,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z6710 u64 64),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4518 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5152,Z1348,Z1348⟩,⟨(R u109 Z2322 109),Z5992,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z671,Z4786,Z671,Z671⟩,⟨(R u93 Z1494 93),(R Z5294 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z6190,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3716,(R Z7397 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4058 u76 76),Z7691,(R u1 Z91 1)⟩,⟨Z1005,(R (R Z4940 u76 76) u91 91),Z1005,Z1005⟩,⟨(R u40 Z1837 40),Z5495,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2841,Z6444,Z2841,Z2841⟩⟩,⟨⟨(R Z297 u102 102),Z4258,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1198 u88 88),(R Z5064 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2212,(R (R Z5676 u91 91) u102 102),Z2212,Z2212⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6787 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4594 u102 102) u106 106),Z483,Z483⟩,⟨Z1382,(R Z5199 u102 102),Z1382,Z1382⟩,⟨(R u109 Z2359 109),Z6038,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,(R (R Z7078 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z747 u16 16),Z4809,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5334,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2588 49),Z6276,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3765,(R (R Z7420 u16 16) u80 80),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4095 u76 76) u106 106),Z7750,Z159⟩,⟨(R Z1037 u88 88),(R Z4962 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5544 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6550,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z333 103),Z4351,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1216 24),Z5091,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2249,(R Z5734 u106 106),Z2249,Z2249⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z6817 u64 64),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z524,(R (R Z4739 u76 76) u91 91),Z524,Z524⟩,⟨Z1425,(R Z5226 u102 102),Z1425,Z1425⟩,⟨Z2467,Z6086,Z2467,Z2467⟩,⟨Z3564,(R (R Z7198 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z883,(R (R Z4840 u91 91) u102 102),Z883,Z883⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5378,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u60 Z2648 60),(R (R Z6321 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3825,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z957,Z4894,Z957,Z957⟩,⟨Z1712,(R Z5434 u102 102),Z1712,Z1712⟩,⟨Z2731,Z6376,Z2731,Z2731⟩⟩,⟨⟨Z194,(R Z4155 u102 102),Z194,Z194⟩,⟨Z1114,(R (R Z4997 u76 76) u91 91),Z1114,Z1114⟩,⟨(R u40 Z2045 40),Z5602,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6664,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u40 Z366 40),Z4454,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1322,(R (R Z5131 u91 91) u106 106),Z1322,Z1322⟩,⟨(R u45 Z2305 45),Z5956,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨(R Z586 u16 16),Z4769,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1477 29),Z5262,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2519 113),Z6154,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3641,(R (R Z7303 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4014 u102 102),(R Z7565 u64 64),(R u65 Z64 65)⟩,⟨Z993,(R Z4923 u76 76),Z993,Z993⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5460,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u63 Z2789 63),Z6412,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z268,Z4210,Z268,Z268⟩,⟨(R u24 Z1152 24),(R (R Z5025 u76 76) u102 102),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2151,(R (R Z5656 u91 91) u106 106),Z2151,Z2151⟩,⟨(R u60 Z3055 60),Z6720,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4530,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5161 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2328 109),Z6008,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3451,Z6985,Z3451,Z3451⟩⟩,⟨⟨(R Z695 u16 16),(R Z4790 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z5314,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3733,(R (R Z7404 u16 16) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4066 u76 76),(R Z7696 u64 64),(R u65 Z115 65)⟩,⟨Z1009,(R (R Z4945 u76 76) u106 106),Z1009,Z1009⟩,⟨(R u99 Z1848 99),(R Z5521 u91 91),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u24 Z2847 24),Z6496,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z308,(R Z4286 u106 106),Z308,Z308⟩,⟨(R u24 Z1204 24),Z5069,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u99 Z2220 99),(R Z5693 u91 91),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6791 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4607 u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,Z5204,Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z6048,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,Z7105,Z3498,Z3498⟩⟩,⟨⟨(R Z772 u80 80),Z4816,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5345 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6284,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3793,(R (R Z7437 u16 16) u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z164,(R Z4103 u76 76),Z7818,Z164⟩,⟨(R Z1041 u88 88),(R (R Z4972 u76 76) u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1935 40),(R Z5554 u102 102),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2921 113),Z6558,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z340,(R Z4374 u91 91),Z340,Z340⟩,⟨(R u24 Z1220 24),Z5096,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u60 Z2254 60),(R (R Z5754 u102 102) u106 106),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3317,Z6836,Z3317,Z3317⟩⟩,⟨⟨Z556,(R (R Z4744 u76 76) u106 106),Z556,Z556⟩,⟨(R u60 Z1429 60),(R Z5235 u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6094,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3575,Z7210,Z3575,Z3575⟩⟩,⟨⟨Z906,(R Z4845 u91 91),Z906,Z906⟩,⟨(R u93 Z1593 93),(R Z5386 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2664,(R (R Z6330 u16 16) u80 80),Z2664,Z2664⟩,⟨Z3859,(R (R Z7471 u16 16) u80 80),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R (R Z7476 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z922,Z4855,Z922,Z922⟩,⟨Z1639,Z5404,Z1639,Z1639⟩,⟨(R Z2675 u124 124),(R (R Z6342 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z174,Z4126,(R Z7832 u64 64),Z174⟩,⟨(R u93 Z1076 93),(R Z4980 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z5572,Z1949,Z1949⟩,⟨Z2942,Z6630,Z2942,Z2942⟩⟩,⟨⟨(R u103 Z345 103),(R Z4386 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨(R u60 Z2259 60),(R Z5770 u106 106),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3323,Z6843,Z3323,Z3323⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4752,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1450,Z5243,Z1450,Z1450⟩,⟨(R u49 Z2497 49),Z6114,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3613,Z7275,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3979,Z7498,(R u1 Z37 1)⟩,⟨Z969,(R Z4908 u76 76),Z969,Z969⟩,⟨Z1736,(R Z5443 u91 91),Z1736,Z1736⟩,⟨(R u62 Z2754 62),Z6386,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4171,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R Z5006 u76 76),Z1139,Z1139⟩,⟨(R u40 Z2050 40),Z5613,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6692,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4487 u91 91) u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1332,(R Z5139 u102 102),Z1332,Z1332⟩,⟨(R u109 Z2315 109),Z5974,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R (R Z6935 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4774,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z5273,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2525 49),Z6170,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3706,Z7343,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,Z7590,(R u65 Z69 65)⟩,⟨Z998,(R (R Z4928 u76 76) u102 102),Z998,Z998⟩,⟨(R u40 Z1830 40),(R (R Z5474 u102 102) u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u103 Z2816 103),Z6430,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z284,(R Z4219 u102 102),Z284,Z284⟩,⟨Z1167,(R Z5043 u76 76),Z1167,Z1167⟩,⟨Z2160,(R (R Z5665 u91 91) u106 106),Z2160,Z2160⟩,⟨(R u60 Z3066 60),Z6758,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z465,(R Z4554 u102 102),Z465,Z465⟩,⟨Z1368,Z5179,Z1368,Z1368⟩,⟨(R u45 Z2333 45),Z6020,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,Z7055,Z3458,Z3458⟩⟩,⟨⟨(R Z719 u80 80),(R Z4801 u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),Z5322,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2557 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3756,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4078 u76 76),Z7721,(R u65 Z126 65)⟩,⟨Z1024,(R (R Z4954 u76 76) u91 91),Z1024,Z1024⟩,⟨Z1859,(R Z5527 u91 91),Z1859,Z1859⟩,⟨(R u40 (R u24 Z2859 24) 40),Z6524,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨(R Z324 u39 39),Z4326,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u24 Z1209 24),Z5078,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2238,Z5712,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6800,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,Z4675,Z512,Z512⟩,⟨Z1418,(R Z5213 u102 102),Z1418,Z1418⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6064,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3521,(R (R Z7173 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4828,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5357 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3810,(R (R Z7442 u16 16) u80 80),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R (R Z7480 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z930,Z4864,Z930,Z930⟩,⟨(R Z1655 u80 80),(R Z5422 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2679 u124 124),Z6350,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z186,Z4138,Z7849,Z186⟩,⟨Z1091,(R Z4986 u76 76),Z1091,Z1091⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5589 u91 91) u102 102),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u62 Z2953 62),Z6640,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z354,(R Z4422 u91 91),Z354,Z354⟩,⟨(R u93 Z1287 93),(R Z5118 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2273,(R (R Z5798 u102 102) u106 106),Z2273,Z2273⟩,⟨Z3333,Z6864,Z3333,Z3333⟩⟩,⟨⟨Z573,(R Z4756 u91 91),Z573,Z573⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R Z5251 u91 91) u106 106),(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2508 113),Z6130,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,Z7284,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,Z7516,(R u1 Z41 1)⟩,⟨Z985,(R (R Z4912 u76 76) u102 102),Z985,Z985⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z5449 u91 91),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6394,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z256,Z4194,Z256,Z256⟩,⟨(R Z1143 u88 88),(R (R Z5014 u76 76) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5621 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3018 63),(R Z6706 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4498 u91 91),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1344,Z5144,Z1344,Z1344⟩,⟨(R u109 Z2319 109),Z5986,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R (R Z6941 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4780,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5281 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2529 49),Z6180,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3712,(R Z7387 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R Z4051 u76 76),Z7630,Z88⟩,⟨(R u24 Z1002 24),(R Z4933 u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1834,(R Z5488 u106 106),Z1834,Z1834⟩,⟨(R u103 Z2832 103),Z6438,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z294,Z4235,Z294,Z294⟩,⟨(R Z1195 u88 88),(R Z5061 u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2199,(R (R (R Z5673 u91 91) u102 102) u106 106),Z2199,Z2199⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6782 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z476,Z4567,Z476,Z476⟩,⟨Z1376,(R Z5196 u91 91),Z1376,Z1376⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6030,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3465,(R (R Z7071 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z724,(R Z4806 u106 106),Z724,Z724⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5330,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2576 49),Z6242,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3762,(R (R Z7417 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4085 u76 76) u102 102),(R Z7731 u64 64),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1031,(R (R Z4959 u76 76) u106 106),Z1031,Z1031⟩,⟨Z1871,(R Z5535 u106 106),Z1871,Z1871⟩,⟨Z2877,Z6544,Z2877,Z2877⟩⟩,⟨⟨(R u103 Z330 103),(R Z4334 u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1213 24),Z5088,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u60 Z2245 60),(R Z5721 u102 102),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6811,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z518,(R Z4736 u76 76),Z518,Z518⟩,⟨(R u60 Z1422 60),(R Z5223 u91 91),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6080,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3547,(R (R Z7195 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4834,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5368,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2633 60),(R (R Z6309 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3817,(R (R Z7448 u16 16) u80 80),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z934,(R Z4884 u106 106),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5431 u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2713 113),Z6362,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4147,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1107 24),(R (R (R Z4993 u76 76) u91 91) u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u40 Z2042 40),Z5598,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u62 Z2964 62),Z6656,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4442 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1310,(R Z5127 u91 91),Z1310,Z1310⟩,⟨(R u45 Z2297 45),(R Z5843 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,(R Z6873 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z580,(R Z4761 u106 106),Z580,Z580⟩,⟨(R u29 Z1471 29),Z5258,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2514 113),Z6146,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,(R (R Z7296 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,Z7547,(R u1 Z45 1)⟩,⟨(R u24 Z990 24),(R Z4917 u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z5457 u106 106),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6406,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z264,Z4203,Z264,Z264⟩,⟨(R Z1147 u88 88),(R (R (R Z5022 u76 76) u102 102) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z5643,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R (R Z3049 u91 91) u124 124),Z6714,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4519 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z5158 u102 102) u106 106),Z1349,Z1349⟩,⟨(R u109 Z2324 109),Z6002,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,Z6952,Z3433,Z3433⟩⟩,⟨⟨(R Z692 u16 16),(R Z4787 u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),Z5299,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),Z6192,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3718,(R (R Z7398 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4061 u76 76),Z7692,(R u1 Z99 1)⟩,⟨(R u24 Z1006 24),(R Z4941 u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1838,Z5499,Z1838,Z1838⟩,⟨(R u40 Z2843 40),(R Z6446 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z298 u102 102),Z4262,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1199 u88 88),(R Z5066 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2215 u35 35),(R (R Z5687 u91 91) u106 106),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6788 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z491,(R (R Z4595 u102 102) u106 106),Z491,Z491⟩,⟨Z1383,(R Z5201 u106 106),Z1383,Z1383⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R Z6042 u16 16) u80 80),(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,⟨Z3491,(R (R Z7080 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z748 u16 16),Z4813,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5335,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2590 49),Z6278,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3769,(R (R Z7421 u16 16) u80 80),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z161,(R Z4099 u76 76),Z7757,Z161⟩,⟨(R Z1038 u88 88),(R (R Z4967 u76 76) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1917 109),Z5546,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6552,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z334,Z4354,Z334,Z334⟩,⟨(R u24 Z1217 24),Z5092,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u60 Z2250 60),Z5738,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6829,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z531,(R Z4740 u76 76),Z531,Z531⟩,⟨(R u60 Z1426 60),(R Z5228 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2473,Z6088,Z2473,Z2473⟩,⟨Z3566,(R (R Z7199 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z894,(R (R Z4842 u91 91) u106 106),Z894,Z894⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5383 u102 102) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2651,(R (R Z6324 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3830,(R (R Z7468 u16 16) u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,Z7490,(R u65 Z31 65)⟩,⟨Z959,(R Z4904 u76 76),Z959,Z959⟩,⟨Z1723,(R Z5436 u106 106),Z1723,Z1723⟩,⟨Z2734,Z6378,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R Z4162 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1120,(R (R Z4998 u76 76) u91 91),Z1120,Z1120⟩,⟨(R u40 Z2046 40),Z5603,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6674,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),(R Z4470 u91 91),(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1323,(R Z5132 u91 91),Z1323,Z1323⟩,⟨(R u45 Z2306 45),Z5962,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,Z6910,Z3359,Z3359⟩⟩,⟨⟨(R Z588 u16 16),Z4770,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5263,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6156,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3675,(R (R Z7305 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4022 u106 106),(R Z7566 u64 64),(R u65 Z65 65)⟩,⟨(R u24 Z994 24),(R Z4924 u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5464 u102 102),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u63 Z2796 63),Z6422,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z270,Z4211,Z270,Z270⟩,⟨(R u24 Z1154 24),(R (R Z5036 u76 76) u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2156,(R Z5657 u91 91),Z2156,Z2156⟩,⟨(R u60 Z3056 60),Z6724,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4531,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R Z5172 u106 106),Z1356,Z1356⟩,⟨Z2329,Z6012,Z2329,Z2329⟩,⟨Z3452,Z6987,Z3452,Z3452⟩⟩,⟨⟨Z696,(R Z4792 u106 106),Z696,Z696⟩,⟨(R u93 Z1499 93),(R Z5315 u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3735,(R (R Z7405 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4070 u76 76),Z7712,(R u65 Z116 65)⟩,⟨Z1017,(R Z4947 u76 76),Z1017,Z1017⟩,⟨(R u99 Z1852 99),(R Z5522 u91 91),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u40 (R u24 Z2850 24) 40),Z6506,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨Z314,Z4290,Z314,Z314⟩,⟨(R u24 Z1205 24),Z5073,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u99 Z2223 99),(R Z5694 u91 91),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4649 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1414,Z5209,Z1414,Z1414⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6050,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3500,(R Z7106 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z773 u80 80),(R Z4817 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z5346,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2605 113),(R Z6290 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3794,(R (R Z7438 u16 16) u80 80),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z165,(R Z4106 u76 76),Z7819,Z165⟩,⟨Z1042,(R Z4973 u76 76),Z1042,Z1042⟩,⟨(R u40 Z1936 40),(R Z5555 u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2927 113),Z6560,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4375 u91 91),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1221 24),Z5097,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2255,(R Z5756 u102 102),Z2255,Z2255⟩,⟨Z3318,Z6837,Z3318,Z3318⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4745 u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1430,Z5236,Z1430,Z1430⟩,⟨(R (R Z2487 u80 80) u104 104),Z6096,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3589,Z7243,Z3589,Z3589⟩⟩,⟨⟨Z907,Z4849,Z907,Z907⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5397 u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2666,(R (R Z6332 u16 16) u80 80),Z2666,Z2666⟩,⟨Z3860,(R (R Z7472 u16 16) u80 80),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R (R Z7477 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z923,(R Z4859 u102 102),Z923,Z923⟩,⟨Z1645,Z5408,Z1645,Z1645⟩,⟨(R Z2676 u124 124),(R (R Z6344 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z179,Z4130,Z7833,Z179⟩,⟨(R u93 Z1077 93),(R Z4981 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5577,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2946,Z6632,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z346 103),(R Z4394 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1255 29),Z5110,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2260,Z5779,Z2260,Z2260⟩,⟨Z3325,Z6846,Z3325,Z3325⟩⟩,⟨⟨Z567,Z4753,Z567,Z567⟩,⟨(R (R Z1460 u76 76) u91 91),(R Z5247 u91 91),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u49 Z2505 49),Z6118,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,Z7278,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R Z7500 u64 64),(R u1 Z38 1)⟩,⟨Z981,(R (R Z4909 u76 76) u91 91),Z981,Z981⟩,⟨Z1737,(R Z5444 u91 91),Z1737,Z1737⟩,⟨Z2757,Z6388,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z4174,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R Z5007 u76 76),Z1140,Z1140⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z5618 u102 102) u106 106),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6694,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4491 u91 91),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1333,(R Z5141 u106 106),Z1333,Z1333⟩,⟨(R u109 Z2316 109),Z5976,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R (R Z6936 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4775 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5278 u102 102) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3707,Z7351,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,Z7612,(R u65 Z70 65)⟩,⟨Z999,(R (R Z4930 u76 76) u106 106),Z999,Z999⟩,⟨(R u40 Z1831 40),(R Z5475 u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u103 Z2819 103),Z6432,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z285,(R Z4226 u106 106),Z285,Z285⟩,⟨Z1186,(R Z5047 u76 76),Z1186,Z1186⟩,⟨Z2161,(R Z5666 u91 91),Z2161,Z2161⟩,⟨(R u60 Z3067 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z471,(R Z4555 u102 102),Z471,Z471⟩,⟨Z1369,Z5183,Z1369,Z1369⟩,⟨(R u45 Z2334 45),Z6022,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,Z7057,Z3460,Z3460⟩⟩,⟨⟨(R Z720 u80 80),Z4802,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5323,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2558 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3758,(R (R Z7412 u16 16) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4079 u76 76),(R Z7722 u64 64),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1025,(R Z4955 u76 76),Z1025,Z1025⟩,⟨Z1860,(R Z5528 u91 91),Z1860,Z1860⟩,⟨Z2867,Z6528,Z2867,Z2867⟩⟩,⟨⟨(R Z325 u39 39),Z4327,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1210 24),(R Z5079 u102 102),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2242,(R (R Z5718 u102 102) u106 106),Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6803,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z513,(R Z4733 u76 76),Z513,Z513⟩,⟨Z1419,(R Z5215 u106 106),Z1419,Z1419⟩,⟨(R u109 Z2412 109),Z6074,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,(R (R Z7188 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4829 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5358 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2616 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3811,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R (R Z7481 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z931,(R (R Z4869 u102 102) u106 106),Z931,Z931⟩,⟨(R (R Z1656 u80 80) u88 88),Z5425,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2680 u124 124),Z6352,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4142 u91 91),(R Z7852 u64 64),(R Z188 u76 76)⟩,⟨Z1095,(R Z4987 u76 76),Z1095,Z1095⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5591 u91 91) u106 106),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6644,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u24 Z356 24),Z4426,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),(R Z5120 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5807 u102 102),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3337,Z6865,Z3337,Z3337⟩⟩,⟨⟨Z574,Z4757,Z574,Z574⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5252 u91 91),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2510 113),Z6132,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,(R Z7291 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,Z7519,(R u1 Z42 1)⟩,⟨(R Z986 u91 91),(R (R Z4914 u76 76) u106 106),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5450 u91 91),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R Z2782 u126 126),Z6396,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z261,Z4195,Z261,Z261⟩,⟨(R Z1144 u88 88),(R Z5015 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2107,(R Z5633 u106 106),Z2107,Z2107⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6708 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4514,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R Z5148 u102 102),Z1345,Z1345⟩,⟨(R u109 Z2320 109),Z5988,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,(R (R Z6943 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4784,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5292 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),Z6182,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3713,Z7388,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4054 u76 76),(R Z7631 u64 64),(R u1 Z89 1)⟩,⟨Z1003,(R Z4937 u76 76),Z1003,Z1003⟩,⟨(R u40 Z1835 40),(R Z5489 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2835 u127 127),Z6440,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4239,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1196 u88 88),Z5062,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2210 u35 35),(R (R Z5674 u91 91) u102 102),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6783 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z477,Z4575,Z477,Z477⟩,⟨Z1380,Z5197,Z1380,Z1380⟩,⟨(R u45 Z2338 45),Z6034,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,(R (R Z7075 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z745 u16 16),Z4807,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5331 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2577 49),Z6254,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3763,(R (R Z7418 u16 16) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4087 u76 76) u102 102),Z7748,Z141⟩,⟨Z1035,(R Z4960 u76 76),Z1035,Z1035⟩,⟨(R u45 Z1879 45),Z5537,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2888 u88 88),Z6546,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z331,(R Z4342 u106 106),Z331,Z331⟩,⟨(R u24 Z1214 24),Z5089,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2246,(R Z5732 u106 106),Z2246,Z2246⟩,⟨Z3310,Z6812,Z3310,Z3310⟩⟩,⟨⟨Z519,(R Z4737 u76 76),Z519,Z519⟩,⟨(R u60 Z1423 60),Z5224,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2435,Z6082,Z2435,Z2435⟩,⟨Z3550,(R (R Z7196 u16 16) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4838 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5373 u102 102),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u60 Z2645 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3818,(R (R Z7450 u16 16) u80 80),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R (R Z7486 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z936,(R Z4885 u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),Z6364,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z192 u76 76),Z4150,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1108 24),(R (R (R Z4995 u76 76) u91 91) u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u40 Z2043 40),(R Z5599 u102 102),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u62 Z2965 62),Z6658,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4450,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨Z1316,(R Z5128 u91 91),Z1316,Z1316⟩,⟨(R u45 Z2298 45),Z5853,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,(R Z6877 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z581,Z4763,Z581,Z581⟩,⟨(R u29 Z1473 29),(R Z5259 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),Z6148,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,(R (R Z7300 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4011,Z7553,(R u65 Z62 65)⟩,⟨Z991,(R Z4921 u76 76),Z991,Z991⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5458,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6408,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z265,(R Z4206 u91 91),Z265,Z265⟩,⟨Z1148,(R (R Z5023 u76 76) u102 102),Z1148,Z1148⟩,⟨Z2146,(R Z5653 u91 91),Z2146,Z2146⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6715,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4526 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R Z5159 u102 102),Z1353,Z1353⟩,⟨(R u109 Z2325 109),Z6004,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,Z6956,Z3434,Z3434⟩⟩,⟨⟨(R Z693 u16 16),Z4788,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),Z5303,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),Z6194,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3719,(R (R Z7400 u16 16) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4062 u76 76),Z7693,(R u1 Z100 1)⟩,⟨(R u24 Z1007 24),(R Z4942 u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1846 99),Z5515,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u24 Z2844 24),(R Z6448 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4266 u91 91),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1202 24),Z5067,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u99 Z2217 99),(R (R Z5688 u91 91) u106 106),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6789 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z502,(R Z4599 u102 102),Z502,Z502⟩,⟨Z1384,Z5202,Z1384,Z1384⟩,⟨(R u45 Z2383 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z750,(R Z4814 u91 91),Z750,Z750⟩,⟨(R u93 Z1528 93),Z5341,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2602 113),Z6280,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3773,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z162,(R Z4101 u76 76),(R Z7758 u64 64),Z162⟩,⟨Z1039,(R Z4968 u76 76),Z1039,Z1039⟩,⟨(R u40 Z1925 40),(R (R Z5552 u102 102) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6554,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z335 103),Z4355,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1218 24),(R Z5093 u102 102),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u60 Z2252 60),Z5739,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6832,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z536,(R Z4741 u76 76),Z536,Z536⟩,⟨Z1427,Z5229,Z1427,Z1427⟩,⟨(R (R Z2483 u80 80) u104 104),Z6090,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3572,(R (R Z7200 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z904,(R Z4843 u91 91),Z904,Z904⟩,⟨(R u93 Z1581 93),(R Z5384 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2660,(R (R Z6326 u16 16) u80 80),Z2660,Z2660⟩,⟨Z3854,(R (R Z7469 u16 16) u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z3973 u76 76),Z7494,(R (R u65 Z34 65) u97 97)⟩,⟨Z960,(R Z4905 u76 76),Z960,Z960⟩,⟨Z1733,Z5437,Z1733,Z1733⟩,⟨(R u62 Z2742 62),Z6380,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z218,(R Z4163 u106 106),Z218,Z218⟩,⟨Z1127,(R Z5002 u76 76),Z1127,Z1127⟩,⟨(R u40 Z2047 40),(R Z5608 u102 102),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6676,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),(R Z4471 u91 91),(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1327,(R Z5133 u91 91),Z1327,Z1327⟩,⟨(R (R u45 Z2312 45) u61 61),Z5966,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3366,Z6925,Z3366,Z3366⟩⟩,⟨⟨(R Z590 u16 16),Z4771,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5268 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2522,Z6158,Z2522,Z2522⟩,⟨Z3690,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4023 u106 106),Z7578,(R u65 Z66 65)⟩,⟨(R u24 Z995 24),(R (R Z4925 u76 76) u91 91),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5466 u106 106),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u63 Z2802 63),Z6424,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z275,Z4214,Z275,Z275⟩,⟨(R u24 Z1155 24),(R (R Z5037 u76 76) u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2157,(R Z5658 u91 91),Z2157,Z2157⟩,⟨(R u60 Z3060 60),(R Z6730 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z455,Z4534,Z455,Z455⟩,⟨Z1357,(R Z5173 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2330 45),Z6014,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,Z6994,Z3454,Z3454⟩⟩,⟨⟨Z714,Z4795,Z714,Z714⟩,⟨Z1500,Z5316,Z1500,Z1500⟩,⟨(R u113 Z2554 113),Z6220,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3737,(R (R Z7406 u16 16) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4074 u76 76) u91 91),Z7715,(R u65 Z117 65)⟩,⟨Z1018,(R Z4948 u76 76),Z1018,Z1018⟩,⟨(R u99 Z1853 99),(R (R Z5523 u91 91) u102 102),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u40 Z2852 40),Z6512,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z317,Z4314,Z317,Z317⟩,⟨(R u24 Z1206 24),Z5074,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u99 Z2224 99),(R Z5698 u91 91),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6793,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4651 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1415,(R Z5210 u91 91),Z1415,Z1415⟩,⟨(R u45 Z2395 45),Z6052,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,Z7118,Z3501,Z3501⟩⟩,⟨⟨(R Z774 u80 80),(R Z4819 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),Z5347,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2612 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3795,(R (R Z7439 u16 16) u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z166,(R Z4107 u76 76),Z7820,Z166⟩,⟨(R u29 Z1044 29),(R Z4974 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1937 40),(R Z5566 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2928 113),Z6562,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4378,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1224 24),Z5098,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u60 Z2256 60),(R Z5757 u102 102),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3319,(R Z6838 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z560 u76 76),(R Z4746 u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 Z1431 60),Z5237,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2490 49),(R Z6098 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,Z7245,Z3591,Z3591⟩⟩,⟨⟨Z908,(R Z4850 u102 102),Z908,Z908⟩,⟨Z1606,(R Z5398 u106 106),Z1606,Z1606⟩,⟨Z2667,(R (R Z6334 u16 16) u80 80),Z2667,Z2667⟩,⟨Z3861,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z926,(R Z4861 u106 106),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),Z5420,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2677,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z180,Z4134,Z7840,Z180⟩,⟨(R u93 Z1082 93),(R (R Z4982 u76 76) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5587 u91 91),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6636,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z347,Z4402,Z347,Z347⟩,⟨Z1278,(R Z5115 u91 91),Z1278,Z1278⟩,⟨(R u60 Z2261 60),(R (R Z5796 u102 102) u106 106),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3328,(R Z6847 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z568,Z4754,Z568,Z568⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R Z5248 u91 91),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2506 113),Z6120,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,(R Z7282 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3986,Z7512,(R u1 Z39 1)⟩,⟨(R Z983 u91 91),(R Z4910 u76 76),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R Z5445 u91 91) u102 102),(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,⟨Z2764,Z6390,Z2764,Z2764⟩⟩,⟨⟨Z244,Z4175,Z244,Z244⟩,⟨Z1141,(R Z5008 u76 76),Z1141,Z1141⟩,⟨(R u40 (R Z2055 u39 39) 40),(R Z5619 u102 102),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6696,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4493 u91 91),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z5142,Z1335,Z1335⟩,⟨(R u109 Z2317 109),Z5978,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,(R (R Z6939 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4777 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5279 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3708,Z7360,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R Z7622 u64 64),(R u65 Z71 65)⟩,⟨(R u24 Z1000 24),(R Z4931 u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1832,(R Z5476 u102 102),Z1832,Z1832⟩,⟨Z2820,Z6434,Z2820,Z2820⟩⟩,⟨⟨Z287,(R Z4227 u106 106),Z287,Z287⟩,⟨Z1191,Z5058,Z1191,Z1191⟩,⟨Z2162,(R Z5667 u91 91),Z2162,Z2162⟩,⟨(R u60 Z3068 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z472,(R Z4562 u106 106),Z472,Z472⟩,⟨Z1370,Z5193,Z1370,Z1370⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6024,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3462,Z7066,Z3462,Z3462⟩⟩,⟨⟨(R Z721 u80 80),Z4803,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5328 u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2574,Z6238,Z2574,Z2574⟩,⟨Z3759,(R (R Z7413 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4082 u76 76),Z7724,(R u65 Z128 65)⟩,⟨Z1029,(R Z4956 u76 76),Z1029,Z1029⟩,⟨Z1864,Z5532,Z1864,Z1864⟩,⟨Z2868,(R Z6530 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z328,Z4330,Z328,Z328⟩,⟨(R u24 Z1211 24),(R Z5081 u106 106),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2243,(R Z5719 u102 102),Z2243,Z2243⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6805 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,(R Z4734 u76 76),Z515,Z515⟩,⟨(R u60 Z1420 60),Z5216,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6076,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3545,(R (R Z7189 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4831 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5364 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z6306 u16 16) u80 80),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3813,(R (R Z7446 u16 16) u80 80),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z932,(R Z4871 u102 102),Z932,Z932⟩,⟨(R (R Z1657 u80 80) u88 88),Z5426,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),Z6358,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4143 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1096 24),(R (R Z4991 u76 76) u91 91),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5593 u91 91),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6648,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u40 Z357 40),Z4430,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1304 u91 91),Z5122,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5838 u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3339,Z6869,Z3339,Z3339⟩⟩,⟨⟨Z575,Z4758,Z575,Z575⟩,⟨(R u29 Z1468 29),(R Z5253 u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2511 113),Z6142,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R (R Z7293 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u91 91),Z7524,(R u1 Z43 1)⟩,⟨(R Z988 u91 91),(R Z4915 u76 76),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z5454,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R Z2783 u102 102),(R Z6398 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z262,Z4198,Z262,Z262⟩,⟨(R Z1145 u88 88),(R Z5016 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5634 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z6709 u64 64),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4515,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1347,(R Z5150 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2321 109),Z5990,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3424,(R (R Z6944 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4785,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5293 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),Z6184,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3715,Z7395,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4055 u76 76),(R Z7632 u64 64),(R u1 Z90 1)⟩,⟨Z1004,(R Z4939 u76 76),Z1004,Z1004⟩,⟨(R u40 Z1836 40),(R Z5490 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2840,Z6442,Z2840,Z2840⟩⟩,⟨⟨(R Z296 u102 102),Z4254,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1197 u88 88),Z5063,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2211 u35 35),(R (R Z5675 u91 91) u102 102),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6786 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4593 u102 102) u106 106),Z478,Z478⟩,⟨Z1381,Z5198,Z1381,Z1381⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6036,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3488,(R (R Z7077 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z746 u16 16),Z4808,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5333 u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2579 49),Z6270,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3764,(R (R Z7419 u16 16) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4094 u76 76) u106 106),Z7749,Z158⟩,⟨(R Z1036 u88 88),(R Z4961 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5542 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6548,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z332,Z4350,Z332,Z332⟩,⟨(R u24 Z1215 24),(R Z5090 u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u60 Z2248 60),(R Z5733 u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6815,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z522,(R Z4738 u76 76),Z522,Z522⟩,⟨Z1424,Z5225,Z1424,Z1424⟩,⟨(R (R Z2458 u16 16) u64 64),Z6084,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3561,(R (R Z7197 u16 16) u80 80),Z3561,Z3561⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4839 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z5377,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 Z2646 60),(R (R Z6312 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3823,(R (R Z7451 u16 16) u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z941,Z4890,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5433,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),Z6374,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z193 u76 76),Z4151,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1111 24),(R (R Z4996 u76 76) u91 91),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z2044 40),(R Z5601 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6660,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u24 Z365 24),Z4451,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1321,(R (R Z5129 u91 91) u102 102),Z1321,Z1321⟩,⟨(R u45 Z2302 45),Z5954,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3353,(R (R Z6886 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z585,Z4768,Z585,Z585⟩,⟨(R u29 Z1475 29),(R Z5261 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2517 113),Z6152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,(R (R Z7302 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4013 u102 102),Z7564,(R u65 Z63 65)⟩,⟨Z992,(R Z4922 u76 76),Z992,Z992⟩,⟨(R u99 Z1799 99),Z5459,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2787,Z6410,Z2787,Z2787⟩⟩,⟨⟨Z267,(R Z4207 u91 91),Z267,Z267⟩,⟨(R u24 Z1149 24),(R (R Z5024 u76 76) u102 102),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2150,(R (R Z5654 u91 91) u102 102),Z2150,Z2150⟩,⟨(R u60 Z3054 60),(R (R Z6716 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4527 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R Z5160 u102 102),Z1354,Z1354⟩,⟨(R u109 Z2326 109),Z6006,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3437,Z6982,Z3437,Z3437⟩⟩,⟨⟨(R Z694 u16 16),Z4789,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z5313,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z6206,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3722,(R (R Z7401 u16 16) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4065 u76 76),Z7694,(R u1 Z102 1)⟩,⟨(R u24 Z1008 24),(R (R Z4943 u76 76) u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u99 Z1847 99),Z5516,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u40 Z2846 40),Z6494,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z300,Z4270,Z300,Z300⟩,⟨(R u24 Z1203 24),Z5068,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2219,(R (R Z5689 u91 91) u106 106),Z2219,Z2219⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6790 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4603 u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6046,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,Z7096,Z3496,Z3496⟩⟩,⟨⟨(R Z771 u80 80),Z4815,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),Z5342,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2603 113),Z6282,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3774,(R (R Z7434 u16 16) u80 80),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z163,(R Z4102 u76 76),(R Z7768 u64 64),Z163⟩,⟨(R Z1040 u88 88),(R (R Z4970 u76 76) u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1934,(R Z5553 u102 102),Z1934,Z1934⟩,⟨(R u49 Z2895 49),Z6556,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4370,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1219 24),(R Z5095 u106 106),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2253,Z5743,Z2253,Z2253⟩,⟨(R (R Z3315 u124 124) u127 127),Z6833,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4742 u76 76) u102 102),Z551,Z551⟩,⟨(R u60 Z1428 60),Z5230,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6092,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3574,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z905,(R Z4844 u91 91),Z905,Z905⟩,⟨(R u93 Z1582 93),(R Z5385 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2661,(R (R Z6328 u16 16) u80 80),Z2661,Z2661⟩,⟨Z3858,(R (R Z7470 u16 16) u80 80),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3974 u76 76),Z7495,Z35⟩,⟨Z962,(R Z4906 u76 76),Z962,Z962⟩,⟨Z1734,Z5438,Z1734,Z1734⟩,⟨(R u62 Z2748 62),Z6382,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4167,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,(R (R Z5003 u76 76) u102 102),Z1128,Z1128⟩,⟨(R u40 Z2048 40),(R Z5610 u106 106),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2999,Z6680,Z2999,Z2999⟩⟩,⟨⟨Z380,(R Z4474 u91 91),Z380,Z380⟩,⟨Z1329,(R Z5134 u91 91),Z1329,Z1329⟩,⟨(R u109 Z2313 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3368,(R (R Z6932 u16 16) u80 80),Z3368,Z3368⟩⟩,⟨⟨(R Z591 u16 16),(R Z4772 u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5270 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2523 49),Z6160,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3691,Z7318,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,Z7582,(R u65 Z67 65)⟩,⟨(R u24 Z996 24),(R Z4926 u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1818,Z5468,Z1818,Z1818⟩,⟨(R u63 Z2805 63),Z6426,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z276,Z4215,Z276,Z276⟩,⟨(R u24 Z1158 24),(R (R Z5038 u76 76) u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2158,(R Z5659 u91 91),Z2158,Z2158⟩,⟨(R u60 Z3061 60),(R (R Z6733 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z459,Z4535,Z459,Z459⟩,⟨Z1358,(R Z5174 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2331 45),Z6016,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,Z7017,Z3455,Z3455⟩⟩,⟨⟨Z715,Z4799,Z715,Z715⟩,⟨(R u29 Z1501 29),Z5317,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2555 113),Z6224,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3739,(R (R Z7408 u16 16) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4075 u76 76) u91 91),Z7716,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1019,(R Z4952 u76 76),Z1019,Z1019⟩,⟨(R u99 Z1854 99),(R (R Z5525 u91 91) u106 106),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u24 Z2853 24),Z6516,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z321,Z4318,Z321,Z321⟩,⟨(R u24 Z1207 24),Z5075,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2225,(R Z5708 u102 102),Z2225,Z2225⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6795,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4655 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1416,Z5211,Z1416,Z1416⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6058,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,Z7126,Z3505,Z3505⟩⟩,⟨⟨Z776,(R Z4826 u91 91),Z776,Z776⟩,⟨Z1553,(R Z5352 u91 91),Z1553,Z1553⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z6294 u16 16) u80 80),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3799,(R (R Z7440 u16 16) u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z167,Z4122,Z7821,Z167⟩,⟨Z1065,(R Z4975 u76 76),Z1065,Z1065⟩,⟨(R u40 Z1940 40),(R Z5567 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2933 113),Z6564,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,Z4379,Z343,Z343⟩,⟨(R u24 Z1226 24),(R Z5103 u91 91),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2257,(R Z5768 u106 106),Z2257,Z2257⟩,⟨Z3320,Z6841,Z3320,Z3320⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4747 u76 76),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R u60 Z1432 60),(R Z5240 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2491 49),Z6106,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3595,Z7254,Z3595,Z3595⟩⟩,⟨⟨Z920,(R Z4852 u106 106),Z920,Z920⟩,⟨(R u24 Z1617 24),(R Z5399 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2670,(R (R Z6336 u16 16) u80 80),Z2670,Z2670⟩,⟨Z3866,(R (R Z7474 u16 16) u80 80),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32954 ok32954)
