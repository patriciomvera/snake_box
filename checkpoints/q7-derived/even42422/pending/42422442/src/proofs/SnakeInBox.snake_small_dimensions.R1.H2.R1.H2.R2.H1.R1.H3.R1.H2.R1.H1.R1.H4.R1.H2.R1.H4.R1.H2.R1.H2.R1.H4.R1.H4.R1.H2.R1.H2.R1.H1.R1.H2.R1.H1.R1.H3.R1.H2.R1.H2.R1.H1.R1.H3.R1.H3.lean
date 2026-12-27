import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s37737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 1153055654958497812) (lf 57349)) (node (lf 88859811120682653817520134) (lf 123151745400899) (lf 140750776565830) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 7896071253637961613364) (lf 125908377215173) (lf 125908377215173)) (node (lf 794719) (lf 1130534361642156102) (lf 794719) (lf 794719))) (node (node (lf 1122313) (lf 3539291) (lf 13288128560) (lf 1122313)) (node (lf 131403384971431) (lf 7896026197850478526480) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 8265105220901695832128) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 9127690248) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 1134996725959720976) (lf 8560036937906308562980) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 7379562407478526738462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 16845471756) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415253) (lf 1153052355618258952) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 819742003734659206) (lf 107214598160438) (lf 7248412720) (lf 819742003734659206)) (node (lf 2056363) (lf 1008918473160097832) (lf 2056363) (lf 2056363)) (node (lf 5973401685) (lf 1269868) (lf 5973401685) (lf 5973401685)) (node (lf 1720439936224313406) (lf 140747018207246) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1335435) (lf 3522875) (lf 738672805482364950) (lf 1335435)) (node (lf 57727649128487) (lf 1135030259721961539) (lf 134148204101712) (lf 57727649128487)) (node (lf 127008023060679) (lf 7896161325630509187124) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401457315920) (lf 1130537661385048152) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3228009) (lf 134152767569976) (lf 1138699)) (node (lf 1369129474381430800) (lf 7896125277042280857616) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121509793800333) (lf 954875276826361932) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781927) (lf 7969741112153366380552) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 1008893184392585246) (lf 8560172045895129923620) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 9298077834343338311710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 1130531059349127182) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 76973062094860) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1261056275651919880) (lf 107215269249088) (lf 891813886658396216) (lf 1261056275651919880)) (node (lf 1564735) (lf 7822230230848925761582) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 1130511269750145062) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 82473304375316) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 891795194960723990) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 819734300642836496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535120453641) (lf 8265042165009354391606) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 1152998479547695112) (lf 1990885) (lf 1990885))) (node (node (lf 5167489029) (lf 3408249) (lf 130855172161606) (lf 5167489029)) (node (lf 64325255864371) (lf 900806791724859422) (lf 64325255864371) (lf 64325255864371)) (node (lf 100948774286038799349235726) (lf 9298122900026426048596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590604) (lf 9076626821371245559816) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 819750794189783086) (lf 1153022670817132582) (lf 1220629)) (node (lf 3825639465) (lf 954858784151683112) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254343) (lf 1044920335634071572) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 9076473702282449567758) (lf 7986913385) (lf 7986913385))) (node (node (lf 1288081174635470862) (lf 954873077803057219) (lf 9076770962947600744504) (lf 1288081174635470862)) (node (lf 12819226783) (lf 7896071250339426730030) (lf 12819226783) (lf 12819226783)) (node (lf 1810587) (lf 138003205521456) (lf 1810587) (lf 1810587)) (node (lf 3408145) (lf 134150351650836) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 130852890460196) (lf 2617368583)) (node (lf 103365502861452) (lf 8264925050528321617936) (lf 103365502861452) (lf 103365502861452)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 82472499068936) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 3506559) (lf 17181638744) (lf 43432789794823)) (node (lf 134702591025317) (lf 7084360459103108497438) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396576851988690042896) (lf 882790748243132424) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17181819112) (lf 9076689871766028861448) (lf 17181819112) (lf 17181819112))) (node (node (lf 1237015) (lf 878307492533633076) (lf 1044936275599491120) (lf 1237015)) (node (lf 516139) (lf 1008906378532012072) (lf 516139) (lf 516139)) (node (lf 135804250415303) (lf 16845668388) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 7231862345302922264590) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 963882483530252364) (lf 1107993268392165444) (lf 1466531)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 1130538758749208632) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 9002839851673342902292) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 90119) (lf 3277107) (lf 10066722838) (lf 90119)) (node (lf 127005338427527) (lf 963886874261880899) (lf 1153040265150922822) (lf 127005338427527)) (node (lf 8412670172896167502018) (lf 7822320306140008218676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376054815) (lf 118757658394704) (lf 6376054815) (lf 6376054815))) (node (node (lf 4899086345) (lf 3440993) (lf 884784) (lf 4899086345)) (node (lf 131404458745999) (lf 7527136352371890192400) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980235) (lf 7822338331533634011208) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 17180983304) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175854089) (lf 819741998096760862) (lf 882795691481890852) (lf 26939175854089)) (node (lf 101717107957911) (lf 7896071241543333707806) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1130511268005314572) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 6789041407241773760524) (lf 7852433461) (lf 7852433461))) (node (node (lf 963870386419851398) (lf 963870381587324982) (lf 127550597431344) (lf 963870386419851398)) (node (lf 4362575925) (lf 138546787237928) (lf 4362575925) (lf 4362575925)) (node (lf 729175) (lf 16510050422) (lf 729175) (lf 729175)) (node (lf 17248821441) (lf 8781478919489890746382) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 8781388851895389683734) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 6641539514444890226704) (lf 1153049062452035672) (lf 31339370061861)) (node (lf 1035945575462789314) (lf 9298122882434240004148) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214564942040) (lf 1130537662458789992) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9814001136676590682123) (lf 3195245) (lf 13153992772) (lf 9814001136676590682123)) (node (lf 3691421747) (lf 963849490866487312) (lf 3691421747) (lf 3691421747)) (node (lf 120960038027404) (lf 8265096220299510841420) (lf 120960038027404) (lf 120960038027404)) (node (lf 7047274537) (lf 882780298319101960) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731948680) (lf 1135014319085289502) (lf 8560262117887677497380) (lf 9731948680)) (node (lf 1515577) (lf 1134993975838097438) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 1130538755930636302) (lf 119311307415701) (lf 119311307415701)) (node (lf 974935) (lf 1153029266142167052) (lf 974935) (lf 974935))) (node (node (lf 1261056277933621256) (lf 963875879145463872) (lf 8781541992974418231352) (lf 1261056277933621256)) (node (lf 532543) (lf 7084369475098456277038) (lf 532543) (lf 532543)) (node (lf 123159866687688) (lf 1044926383417786406) (lf 123159866687688) (lf 123159866687688)) (node (lf 3383707) (lf 675621313334919188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 1044917584170647574) (lf 10000375941)) (node (lf 1433771) (lf 79170072018960) (lf 1433771) (lf 1433771)) (node (lf 48933703852101) (lf 8265060179407863906358) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 6789041405042750504968) (lf 1990887) (lf 1990887))) (node (node (lf 13758472331) (lf 3219847) (lf 14496235600) (lf 13758472331)) (node (lf 64325255864341) (lf 1008893184392364062) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523156041) (lf 698139315229851656) (lf 44535523156041) (lf 44535523156041)) (node (lf 1639378441399468108) (lf 7969876220142187741192) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 696341) (lf 918841538044854318) (lf 891803991053746214) (lf 696341)) (node (lf 532537) (lf 864790088797028392) (lf 532537) (lf 532537)) (node (lf 47834326425623) (lf 1130537656821645332) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815033) (lf 101164599672846) (lf 7986815033) (lf 7986815033))) (node (node (lf 855771350710796430) (lf 963880284506996808) (lf 1153055657374416952) (lf 855771350710796430)) (node (lf 1441187619047702576) (lf 7896107279136445759534) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826971) (lf 138004682096688) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 9002749779680795328532) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 11140464678) (lf 4765048839)) (node (lf 26941189316623) (lf 7379508356586416799760) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 918839882334961728) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 675614716265152520) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 711647910458277904) (lf 17181769832) (lf 87420906365067)) (node (lf 6936804533563976614036) (lf 7822230222052832739358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 85221278613512) (lf 1728595) (lf 1728595)) (node (lf 2097384) (lf 74774039101448) (lf 2097384) (lf 2097384))) (node (node (lf 5838725143) (lf 954862082686738484) (lf 140749836845104) (lf 5838725143)) (node (lf 1548467) (lf 954868679756480552) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 2056240) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585126035516) (lf 9002749776382260445198) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10773348927598900822020) (lf 1008918479804039244) (lf 8781623064364780814404) (lf 10773348927598900822020)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 761933) (lf 138001863278660) (lf 761933) (lf 761933)) (node (lf 3195173) (lf 1153029266679037972) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 10066984982) (lf 1204357)) (node (lf 1035927981061849222) (lf 1135023662652096579) (lf 1153056757825585222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 918833285265195060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321431) (lf 16845209680) (lf 15101321431) (lf 15101321431))) (node (node (lf 110510650499207) (lf 3162467) (lf 2097200) (lf 110510650499207)) (node (lf 1071961176664260750) (lf 8265006115321614434320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162635) (lf 963880277192065096) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040927463) (lf 7969732104954111623176) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 1098968476816900132) (lf 44531361882121)) (node (lf 135802505339063) (lf 900806792127774750) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 1130485979371716622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 101164465455116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825393673) (lf 1135007172595253302) (lf 140753863868464) (lf 3825393673)) (node (lf 8389107765) (lf 1008923970718318632) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 747687708499165220) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 7969885230639977381902) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 82468741185558) (lf 2483101701)) (node (lf 57728185999397) (lf 7526983229984559317008) (lf 1153055660595642472) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 864791189248278582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140752589668568) (lf 17181925484) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 13624270987) (lf 3211631) (lf 130855037943876) (lf 13624270987)) (node (lf 12282405043) (lf 8265096187314162008080) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784583) (lf 9298167931624653324364) (lf 52232238784583) (lf 52232238784583)) (node (lf 15638241481) (lf 1044909887320358920) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570207763) (lf 112163272884264) (lf 91264834207782) (lf 5570207763)) (node (lf 35737953558569) (lf 8265105202209998159902) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 747682760227078164) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1098955282677858316) (lf 7986667575) (lf 7986667575))) (node (node (lf 156134677839884) (lf 1008913531800387648) (lf 972878680488017976) (lf 156134677839884)) (node (lf 4228243487) (lf 7822239238048180518958) (lf 4228243487) (lf 4228243487)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 91269397528596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 11006246948) (lf 13221666949)) (node (lf 15772016811) (lf 1134986279256391696) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 1008906378532208694) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315))) (node (node (lf 13758472325) (lf 3441021) (lf 16375513168) (lf 13758472325)) (node (lf 93091568025198314593337364) (lf 7084333437505344225310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523123217) (lf 16845438984) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449927759) (lf 9002893888271801679880) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283283) (lf 963865983540813870) (lf 140748629082150) (lf 117110136283283)) (node (lf 105565532897460) (lf 963869282075574312) (lf 105565532897460) (lf 105565532897460)) (node (lf 103366625961301253300994070) (lf 1130494776001740822) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852466233) (lf 118756785979406) (lf 7852466233) (lf 7852466233))) (node (node (lf 8191210140077751713934) (lf 1135017065582231619) (lf 9002902928456405270596) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 7822338317239982850094) (lf 141300197728441) (lf 141300197728441)) (node (lf 2056395) (lf 1130511270958104632) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 882786895388868628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 118758396592166) (lf 13355786375)) (node (lf 61026049810447) (lf 7896017190651223769104) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906121) (lf 9298077853035035983936) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938927759) (lf 918841536031588368) (lf 135255903092846) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 7084369466302363254814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 1044920334828765192) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 140746615816200) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546408279781031942) (lf 963869282075697204) (lf 1044942872669356080) (lf 84023517546408279781031942)) (node (lf 1564851) (lf 918844280247222312) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571222) (lf 13288824902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 828740400520232974) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 116559171977294) (lf 1098986069003436100) (lf 1368103)) (node (lf 1613893) (lf 819754093462863924) (lf 1613893) (lf 1613893)) (node (lf 16980386013) (lf 1130534361507938372) (lf 16980386013) (lf 16980386013)) (node (lf 3162407) (lf 1044916484390387732) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 130851950936086) (lf 1204359)) (node (lf 22542605918217) (lf 1135024764781297750) (lf 140751984590928) (lf 22542605918217)) (node (lf 98530627489893313900199942) (lf 954862082686828596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517712) (lf 1044953871208480856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900799099506311300) (lf 3309923) (lf 118759604551736) (lf 900799099506311300)) (node (lf 26941189333009) (lf 7896107262643771342864) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928820162573) (lf 9298113886230101524552) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 747672308155727880) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389073414974177288) (lf 107212987547678) (lf 8560118002699601379364) (lf 10035389073414974177288)) (node (lf 100617327796375) (lf 9298059819944828796958) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 1130504671069667342) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513980628) (lf 127552744914956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5972860937) (lf 900827140743299136) (lf 7969876246530466807864) (lf 5972860937)) (node (lf 16980123837) (lf 7084360467899201519662) (lf 16980123837) (lf 16980123837)) (node (lf 794713) (lf 1044925283906158628) (lf 794713) (lf 794713)) (node (lf 3293443) (lf 9076770939857856561166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 8560117995003019984918) (lf 4630618117)) (node (lf 57727649128457) (lf 8264852992934283558928) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 7527172402059630149686) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 5460866824533992112136) (lf 876647) (lf 876647))) (node (node (lf 1140957195) (lf 3342703) (lf 13288210502) (lf 1140957195)) (node (lf 16308953267) (lf 9298167898639304491024) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556295) (lf 1008923970718318670) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 7305739390291907379208) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 138551552344104) (lf 828753596270444582) (lf 14161191059)) (node (lf 3825655849) (lf 864786790262095912) (lf 3825655849) (lf 3825655849)) (node (lf 9002984002601856041108) (lf 1130504671472320532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805928259766) (lf 675618012652552206) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1279072875734794252) (lf 918844280247222339) (lf 1098979471933440056) (lf 1279072875734794252)) (node (lf 12953575599) (lf 7379562416274619760686) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 138001863180336) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 11006509092) (lf 1543577607)) (node (lf 103365502861452) (lf 7379481334988652527632) (lf 103365502861452) (lf 103365502861452)) (node (lf 57729796874249) (lf 9298122883533751631926) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 666607517010395144) (lf 1876069) (lf 1876069))) (node (node (lf 43432789811215) (lf 3383707) (lf 14496399448) (lf 43432789811215)) (node (lf 103916265447589) (lf 7895990176750040891422) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395921) (lf 1130494775062216712) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 7969885227341442498568) (lf 16040943791) (lf 16040943791))) (node (node (lf 116560313360530) (lf 1135002771931029550) (lf 1153056755678101542) (lf 116560313360530)) (node (lf 516157) (lf 900819985864507432) (lf 516157) (lf 516157)) (node (lf 119311441748167) (lf 137998776270870) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338057388088) (lf 135249460641806) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 417827) (lf 112163272900684) (lf 1044942872669454404) (lf 417827)) (node (lf 140750441922748) (lf 954858784151945262) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 1098959680723877908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 135251071254566) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 7379517363785671557136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 1135012667535769664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 108860778528776) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 963849490866397200) (lf 17181884534) (lf 711647915559436422)) (node (lf 65424767508519) (lf 7822239229252087496734) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 1153040260990173192) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 1008913530995081268) (lf 108858899480624) (lf 100615985488007)) (node (lf 1466539) (lf 1008916274136809512) (lf 1466539) (lf 1466539)) (node (lf 1777753) (lf 14496784472) (lf 1777753) (lf 1777753)) (node (lf 210014640652382) (lf 1044913185855242254) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 30239321546759) (lf 117658683621454) (lf 108858899562566) (lf 30239321546759)) (node (lf 97926681115941660810297348) (lf 7379562419573154644020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135030266232471756) (lf 138001997496390) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326247) (lf 9076770943156391444500) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 1153056754470141972) (lf 90117)) (node (lf 88859811120685952352403462) (lf 123158389325902) (lf 8560262136579375169606) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 8265006135112823734324) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338079) (lf 1130537660177088582) (lf 6510338079) (lf 6510338079))) (node (node (lf 1140924423) (lf 3318163) (lf 655408) (lf 1140924423)) (node (lf 131403384971407) (lf 8264961079325340647440) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302214667) (lf 9298122889031309770816) (lf 5302214667) (lf 5302214667)) (node (lf 7047274535) (lf 130851011411976) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 1134986279256612880) (lf 747687705345048612) (lf 1187857)) (node (lf 93696104703966975552176150) (lf 7527136360068471586846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 1130494775330652172) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 1153055654153191432) (lf 8389566565) (lf 8389566565))) (node (node (lf 963857191810515078) (lf 954863187500105782) (lf 17180524592) (lf 963857191810515078)) (node (lf 2056347) (lf 1135019264605519912) (lf 2056347) (lf 2056347)) (node (lf 6510288983) (lf 2056300) (lf 6510288983) (lf 6510288983)) (node (lf 17249050849) (lf 7305739393590442262542) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3350935) (lf 7231862349700968775702) (lf 1597579)) (node (lf 31338833174537) (lf 1135030264486920288) (lf 140753863868496) (lf 31338833174537)) (node (lf 118210990497927) (lf 8265096207105371308084) (lf 118210990497927) (lf 118210990497927)) (node (lf 1585320401323098192) (lf 1130538760896692312) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1006739467) (lf 3309929) (lf 135252279214136) (lf 1006739467)) (node (lf 11215908654132681310224) (lf 8265060158517142978576) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120960038027460) (lf 963882476215320652) (lf 120960038027460) (lf 120960038027460)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724123619464) (lf 1008913529518686238) (lf 9002893903664964468772) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 954849988058923038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007239381) (lf 137998239629326) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 828739302619283468) (lf 2023543) (lf 2023543))) (node (node (lf 1261056277933637652) (lf 954868679756505152) (lf 7969885253729721565240) (lf 1261056277933637652)) (node (lf 4362592311) (lf 7896017207143898185774) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493385) (lf 1130512369261789222) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 6124994653782087483412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 972859988790345750) (lf 10000343173)) (node (lf 1400875) (lf 864770297587630096) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 9298059833138968330294) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 78074452492296) (lf 1876163) (lf 1876163))) (node (node (lf 9887797105876965343236) (lf 3424633) (lf 134153707094086) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 86866653413406) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929465358) (lf 9298167936022699835476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441399517284) (lf 1153022668803866632) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 172051) (lf 864786790262095907) (lf 7305793449980110340134) (lf 172051)) (node (lf 466997) (lf 963865983540641832) (lf 466997) (lf 466997)) (node (lf 48934106488855) (lf 1130531059751780372) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 90169483231246) (lf 7986913369) (lf 7986913369))) (node (node (lf 10551960982613777367054) (lf 954873085252239432) (lf 1044936275868319800) (lf 10551960982613777367054)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 1827027) (lf 127553751547952) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 135249863294996) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3162451) (lf 134151425392676) (lf 4764852231)) (node (lf 12617810060) (lf 9297942718657935556624) (lf 12617810060) (lf 12617810060)) (node (lf 110514274869385) (lf 7896107289032050409536) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 6124994647185017716744) (lf 7852630117) (lf 7852630117))) (node (node (lf 43433863667727) (lf 3539327) (lf 15570141288) (lf 43433863667727)) (node (lf 134702591025301) (lf 7379508364282998194206) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502292496) (lf 1130511267736879112) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1949928) (lf 1153030365385375752) (lf 1949928) (lf 1949928))) (node (node (lf 2080563219) (lf 900827139937992756) (lf 101162317971504) (lf 2080563219)) (node (lf 417835) (lf 900825483422728232) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 11141341222) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 7305649321597894688782) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1008918473160097827) (lf 140750642348100) (lf 1351717)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 891820488761327684) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 9076626827968315326484) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 101165136543766) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1008922871206674499) (lf 1044943972449714246) (lf 819750800901554310)) (node (lf 7822338331541218279556) (lf 7896107282434980642868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778319) (lf 138003205521488) (lf 778319) (lf 778319))) (node (node (lf 40134926016521) (lf 3490145) (lf 15972810800) (lf 40134926016521)) (node (lf 855780147877691534) (lf 864770298527350800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772246155) (lf 8265060189303468556360) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 738665108900970504) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898505) (lf 864777994370547742) (lf 972867685371478052) (lf 44531361898505)) (node (lf 135802102669491) (lf 8265006123018195828766) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 85221547048972) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 6789068428839538032652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675913) (lf 963877534855512118) (lf 134148204101680) (lf 1543675913)) (node (lf 532541) (lf 963886874261880872) (lf 532541) (lf 532541)) (node (lf 6510288981) (lf 16846340214) (lf 6510288981) (lf 6510288981)) (node (lf 141304157438144) (lf 9002839848374808018958) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1089541) (lf 3473729) (lf 9076536757075279380502) (lf 1089541)) (node (lf 26940786647049) (lf 6715326490739862650896) (lf 1153055659521900632) (lf 26940786647049)) (node (lf 963880284776317062) (lf 9298167918430513791028) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709958095064) (lf 1130538761970434152) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9597722763) (lf 3244397) (lf 118760409858116) (lf 9597722763)) (node (lf 3557187603) (lf 1008885487811280912) (lf 3557187603) (lf 3557187603)) (node (lf 990904631520952460) (lf 9298113888429124780108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7047028777) (lf 891787497708060680) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731932296) (lf 107214463729704) (lf 1044925280752042020) (lf 9731932296)) (node (lf 35737953558581) (lf 7896161313535881281566) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771093) (lf 140754333843470) (lf 134704738771093) (lf 134704738771093)) (node (lf 974903) (lf 972854491232206860) (lf 974903) (lf 974903))) (node (node (lf 1302683) (lf 963877535526600768) (lf 9002902921859335503928) (lf 1302683)) (node (lf 4228309039) (lf 7379517380278345973806) (lf 4228309039) (lf 4228309039)) (node (lf 123159866671304) (lf 1130531060959739942) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 1153049058022850582) (lf 11074117765)) (node (lf 1400971) (lf 954842291477217296) (lf 1400971) (lf 1400971)) (node (lf 57729796874309) (lf 9298077847537477845046) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 7969633025762309292040) (lf 1892547) (lf 1892547))) (node (node (lf 9731940485) (lf 3375485) (lf 15570108496) (lf 9731940485)) (node (lf 64324987297813) (lf 1134993975837786142) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 1130484879457419272) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999))) (node (node (lf 5704425477) (lf 107214061289518) (lf 8560181054193896308774) (lf 5704425477)) (node (lf 466985) (lf 900818886352863272) (lf 466985) (lf 466985)) (node (lf 65426781003799) (lf 1130538756333289492) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986683961) (lf 107761669537806) (lf 7986683961) (lf 7986683961))) (node (node (lf 999886538786652302) (lf 1008916274136809507) (lf 1153056756886061112) (lf 999886538786652302)) (node (lf 1441187619047669808) (lf 8265042160611307880494) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728715) (lf 138005084799024) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 6789149498030877360148) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 101166210285606) (lf 9597689991)) (node (lf 61026184060967) (lf 7527082309176361648144) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 7822338327135587500096) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 7969669054559328321544) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 878288798419763216) (lf 15972810860) (lf 96216999387275)) (node (lf 9002857885867424759972) (lf 7896017198347805163550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 137997836746760) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1071931485487497224) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838659591) (lf 954870335466537012) (lf 891820483057057840) (lf 5838659591)) (node (lf 1548459) (lf 963875879145439272) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 12349300792) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 9076536752677232869390) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12148056197) (lf 1135019264605519939) (lf 9076770969544670511172) (lf 12148056197)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 1024093) (lf 1130522266879852612) (lf 1024093) (lf 1024093)) (node (lf 3227941) (lf 891794095449096212) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 118757322850326) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1135023667417153620) (lf 1044953867785797712) (lf 8486322024707295297670)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 15101321375) (lf 138004682096720) (lf 15101321375) (lf 15101321375))) (node (node (lf 110510650499205) (lf 3195235) (lf 107764488110136) (lf 110510650499205)) (node (lf 1071961176664227982) (lf 9298023783451228373008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551710733) (lf 1008916274136858696) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577798375) (lf 8560027915313891016712) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 918821190502998046) (lf 1107975676205858852) (lf 44533509398541)) (node (lf 101717107859607) (lf 7822320294045380313118) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 16845488142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 107761535320076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5972877321) (lf 1135007169977540662) (lf 140753998102576) (lf 5972877321)) (node (lf 1024061) (lf 1135024762163740712) (lf 1024061) (lf 1024061)) (node (lf 729173) (lf 1130494776941264932) (lf 729173) (lf 729173)) (node (lf 3219847) (lf 9076689875064563744782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 7305739397988488773654) (lf 4630585349)) (node (lf 57727112224777) (lf 711647911196475408) (lf 1153056760107286632) (lf 57727112224777)) (node (lf 1646665) (lf 7896071254737473241142) (lf 1646665) (lf 1646665)) (node (lf 140752589652184) (lf 1130537662861443182) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13624500363) (lf 3244399) (lf 134153572876356) (lf 13624500363)) (node (lf 12148170899) (lf 9298113855443775946768) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 963886874261880910) (lf 61028331806791) (lf 61028331806791)) (node (lf 128108541542600) (lf 1071931485487235080) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570224147) (lf 116561319460904) (lf 972868784883105830) (lf 5570224147)) (node (lf 4362543159) (lf 9298122870339612098590) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 1130494775867523092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805995245751) (lf 81373390077966) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825323532) (lf 1135012670153392192) (lf 1044936275599687736) (lf 156136825323532)) (node (lf 516143) (lf 7896026214343152943150) (lf 516143) (lf 516143)) (node (lf 778323) (lf 1130538757541249062) (lf 778323) (lf 778323)) (node (lf 3326217) (lf 9932505108) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 101166076067876) (lf 13221798021)) (node (lf 15771984011) (lf 6641611572038928285712) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 1135007169977630774) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 666607514862911496) (lf 1990851) (lf 1990851))) (node (node (lf 918813498284261508) (lf 3506557) (lf 16509747280) (lf 918813498284261508)) (node (lf 93091568025198314593222676) (lf 7527055295275178770462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412305) (lf 738675560167014408) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 9076680864566774104072) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136283269) (lf 1008901980485607470) (lf 8560262118987189125158) (lf 117110136283269)) (node (lf 12416630964) (lf 1008905279020367912) (lf 12416630964) (lf 12416630964)) (node (lf 103367511432038939215151126) (lf 137998776008726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7047159865) (lf 127552879132686) (lf 7047159865) (lf 7047159865))) (node (node (lf 303139) (lf 1135017070347386952) (lf 9076689904751377694788) (lf 303139)) (node (lf 106115624304824) (lf 7896125293534955274286) (lf 106115624304824) (lf 106115624304824)) (node (lf 1663131) (lf 1130512370469748792) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 891794094777827348) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 127554489745446) (lf 10134610055)) (node (lf 61026049777679) (lf 8264952072126085890064) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258756) (lf 954868679756595264) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241445) (lf 9127198728) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 107212048023568) (lf 17181818990) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 7379517371482252951582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 1130531058946473992) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 8560262102494514708488) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 1008905279020367907) (lf 107759387836464) (lf 100615985488019)) (node (lf 1564843) (lf 109956397858856) (lf 1564843) (lf 1564843)) (node (lf 9076770979996205891734) (lf 16845946950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606779068) (lf 882783596853985294) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 30239724216359) (lf 116553870327875) (lf 1153056757691367492) (lf 30239724216359)) (node (lf 46734412161093) (lf 7896026217641687826484) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 1130537660042870852) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 1098959680724140052) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 135249997512726) (lf 1335431)) (node (lf 57727112241189) (lf 1135024762163740739) (lf 127550597431376) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 963869282075787316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 1130531064315183192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 109960357789828) (lf 3342691) (lf 127555697705016) (lf 109960357789828)) (node (lf 35737416622097) (lf 8265042144118633463824) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 8265105225299742343240) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 7231871349203642138632) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 954852741804097566) (lf 828752498637864996) (lf 10035389090457605750796)) (node (lf 135801968320663) (lf 918821190637289502) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771155) (lf 1130511268139532302) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980596) (lf 9396125708) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5973155861) (lf 918839882200670272) (lf 8560172056890246201400) (lf 5973155861)) (node (lf 1548469) (lf 7379508373079091216430) (lf 1548469) (lf 1548469)) (node (lf 729161) (lf 91269867372582) (lf 729161) (lf 729161)) (node (lf 3326211) (lf 1044913186124136462) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 9076626829067826954262) (lf 2483200005)) (node (lf 57728185999369) (lf 9297870661063897497616) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 900819986267308086) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 76974940848136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167489035) (lf 3482023) (lf 118760544075846) (lf 5167489035)) (node (lf 16308920467) (lf 783713199668396062) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556239) (lf 1135024762163740750) (lf 61028197556239) (lf 61028197556239)) (node (lf 1126030764498567338) (lf 828737103596027912) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12013723795) (lf 810743593928343587) (lf 7969822193439333613606) (lf 12013723795)) (node (lf 466999) (lf 900815587817930792) (lf 466999) (lf 466999)) (node (lf 9003002017000365523092) (lf 882790749048438804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928128694) (lf 6789077437138304417806) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1302559) (lf 918844288233209928) (lf 1107986671322398776) (lf 1302559)) (node (lf 12953575583) (lf 7527136368864564609070) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 138001997414448) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 9932767252) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 118758262374436) (lf 2617319431)) (node (lf 12617859236) (lf 783705505234534416) (lf 12617859236) (lf 12617859236)) (node (lf 57730333745161) (lf 9298167919530025418806) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 7969660047360073564168) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863553039) (lf 3408255) (lf 130856380121176) (lf 43433863553039)) (node (lf 103916265447573) (lf 8264925058224903012382) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750363153) (lf 85221278351368) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 1135014320159031342) (lf 882806686598234160) (lf 954862087049461892)) (node (lf 499763) (lf 918834384642424872) (lf 499763) (lf 499763)) (node (lf 119311441748119) (lf 1130534358420930582) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693417238545760312) (lf 17181032462) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1351843) (lf 954875276826345539) (lf 107759387934788) (lf 1351843)) (node (lf 140750441922744) (lf 963865983540903982) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510321741) (lf 138001058201656) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 7231952420594004721684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 17181229094) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 7527091316375616405520) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044953874296258696) (lf 7896161332227578953792) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1099005867796758692) (lf 9127460872) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 783705509597364358) (lf 963877532305375248) (lf 747687701318516772) (lf 783705509597364358)) (node (lf 65424767508503) (lf 7896026205547059920926) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 1130538755527983112) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1044909887589253128) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532423) (lf 1135006073083625524) (lf 140750776483888) (lf 118208171532423)) (node (lf 1466523) (lf 1135017065582231592) (lf 1466523) (lf 1466523)) (node (lf 53332287348821) (lf 16846094424) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640652350) (lf 78072573722638) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 56627600613383) (lf 117653516173379) (lf 1071965570347958342) (lf 56627600613383)) (node (lf 117111747322053) (lf 7527136372163099492404) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 1130522267014070342) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 1153040261795479572) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 90170020102166) (lf 155653)) (node (lf 100617059360903) (lf 138546787237955) (lf 8781623065464292442182) (lf 100617059360903)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054863) (lf 1130538759688732742) (lf 6376054863) (lf 6376054863))) (node (node (lf 2751537159) (lf 3375457) (lf 14496235568) (lf 2751537159)) (node (lf 131404458746023) (lf 9297978747454954586128) (lf 131404458746023) (lf 131404458746023)) (node (lf 99740291179273090748661770) (lf 9298167925027583557696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986864231) (lf 134149546344456) (lf 7986864231) (lf 7986864231))) (node (node (lf 26939175854093) (lf 1135014318145765392) (lf 1153012775078117412) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 864777995108745246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 137998104920076) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 1153056753664835592) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870386419851410) (lf 954863182198366262) (lf 1098997064119550000) (lf 963870386419851410)) (node (lf 9224227824150015983770) (lf 117653516173352) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288983) (lf 16846274670) (lf 6510288983) (lf 6510288983)) (node (lf 17249050817) (lf 828740402130911246) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3375425) (lf 7305649325995941199894) (lf 1335443)) (node (lf 57728185999399) (lf 711647908646338576) (lf 140753998102608) (lf 57728185999399)) (node (lf 127007083520135) (lf 9298113875234985246772) (lf 127007083520135) (lf 127007083520135)) (node (lf 141302345490649) (lf 138004279427176) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 5033271307) (lf 3342697) (lf 17181376568) (lf 5033271307)) (node (lf 1369129474381381648) (lf 9298077826646756917264) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 990904631520952460) (lf 1008918473160114252) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9076870068535266164902) (lf 747672312182259720) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724123619464) (lf 1134996726899245086) (lf 9076680879959936892964) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 963857187447881758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237781) (lf 1130534357884059662) (lf 121510599237781) (lf 121510599237781)) (node (lf 974963) (lf 9002839847275296391180) (lf 974963) (lf 974963))) (node (node (lf 10330573028832359645192) (lf 954870336271843392) (lf 8560181064089500958776) (lf 10330573028832359645192)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 123159866687700) (lf 137999850012710) (lf 123159866687700) (lf 123159866687700)) (node (lf 3514795) (lf 675621311187435540) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 1107967979624726550) (lf 11074084997)) (node (lf 3154468875) (lf 900799095143464976) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 918834384776822838) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 6124958618387998687240) (lf 1876131) (lf 1876131))) (node (node (lf 9731940491) (lf 3449251) (lf 135253218738246) (lf 9731940491)) (node (lf 31339638464533) (lf 954849988058611742) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929432590) (lf 9298167937122211463254) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639370194860933196) (lf 7305793433487435923464) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 172037) (lf 878307492130979886) (lf 882796791798988838) (lf 172037)) (node (lf 4362543145) (lf 1008901980485435432) (lf 4362543145) (lf 4362543145)) (node (lf 65426915254295) (lf 137998642282516) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 91268994875406) (lf 7986913337) (lf 7986913337))) (node (node (lf 105014031999119) (lf 963880277192015907) (lf 9003056044246666379320) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 9298023799943902789678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827019) (lf 138004279394352) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 17181081620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3277139) (lf 135250937036836) (lf 2617434119)) (node (lf 1433647) (lf 6715425569931664982032) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 8265042170506912530496) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693637) (lf 6789077433839769534472) (lf 7315693637) (lf 7315693637))) (node (node (lf 81605370723237347941498886) (lf 109964249595939) (lf 134155988795496) (lf 81605370723237347941498886)) (node (lf 134702859460757) (lf 7527082316872943042590) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396644407632502259728) (lf 891797947497889800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2097390) (lf 972852292208951304) (lf 2097390) (lf 2097390))) (node (node (lf 2080563207) (lf 918841538447507508) (lf 1071957873766367280) (lf 2080563207)) (node (lf 1414164371881738282) (lf 918839882200645672) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 135804250415255) (lf 16845684774) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366077) (lf 8560027918612425900046) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10773348921001831055364) (lf 1008918477656555596) (lf 8560262135479863541828) (lf 10773348921001831055364)) (node (lf 614467) (lf 9298113871936450363438) (lf 614467) (lf 614467)) (node (lf 761941) (lf 1130512371275055172) (lf 761941) (lf 761941)) (node (lf 3522847) (lf 7969876226739257507860) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 107762206408726) (lf 1106053)) (node (lf 1035927981531652258) (lf 1008922877850550356) (lf 1153049061244076102) (lf 1035927981531652258)) (node (lf 8412634141899923931268) (lf 8265042163909842763828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6375989279) (lf 127553751547984) (lf 6375989279) (lf 6375989279))) (node (node (lf 4899282953) (lf 3514795) (lf 16375513136) (lf 4899282953)) (node (lf 1071961176664260774) (lf 7822284257551779889168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1053954476615417994) (lf 9298077857433082495048) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 7231862342004387381256) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398543) (lf 878307491057238046) (lf 1044925280483147812) (lf 44533509398543)) (node (lf 105015777091751) (lf 9298023791147809767454) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 1130531059214909452) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 666609716033650700) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825393685) (lf 1008906378532118582) (lf 17180753968) (lf 3825393685)) (node (lf 8389140541) (lf 1008922871206674472) (lf 8389140541) (lf 8389140541)) (node (lf 6510288981) (lf 2097307) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 9076626824669780443150) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3506497) (lf 7305658333195195957270) (lf 872488965)) (node (lf 57727649128485) (lf 7084261372214724771856) (lf 1153056759033544792) (lf 57727649128485)) (node (lf 1035937878814244998) (lf 7379562420672666271798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942040) (lf 138004682096748) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624254603) (lf 3309933) (lf 127556503011396) (lf 13624254603)) (node (lf 7717969971) (lf 1134986279256702992) (lf 7717969971) (lf 7717969971)) (node (lf 120960037978252) (lf 8265105227498765598796) (lf 120960037978252) (lf 120960037978252)) (node (lf 13282128667113555558440) (lf 74772159791112) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 105564055535656) (lf 1153049058962374692) (lf 1204243)) (node (lf 3825655861) (lf 8265096195010743402526) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 10403086356) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 140746884251660) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 1008911880586788928) (lf 9076689898154307928120) (lf 1269907)) (node (lf 4228309023) (lf 7527091332868290822190) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 137999850242086) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 8559964871516177481748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 1153056754604359702) (lf 13221601413)) (node (lf 1925291) (lf 963849490866176016) (lf 1925291) (lf 1925291)) (node (lf 44535120437257) (lf 954863182198456374) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 8559928836122088685576) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787525) (lf 3391869) (lf 884816) (lf 112709673787525)) (node (lf 93089501971846011145191444) (lf 6641611579735509680158) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523155985) (lf 1130485978969063432) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960527) (lf 882780301003620360) (lf 7449960527) (lf 7449960527))) (node (node (lf 5704687637) (lf 954858784151855150) (lf 972868784883367974) (lf 5704687637)) (node (lf 106115288719541) (lf 918833285130780712) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 10403102742) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597337) (lf 108861181181966) (lf 7852597337) (lf 7852597337))) (node (node (lf 999903581552459926) (lf 1008916274136809539) (lf 891820483728162884) (lf 999903581552459926)) (node (lf 1441187618913452080) (lf 9298059828740921819182) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2056403) (lf 138005219033136) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 9002758786880050085908) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 107763280150566) (lf 10134560903)) (node (lf 61026184060943) (lf 810727102998806544) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 7896125303430559924288) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 675614718144200712) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 878307490117713936) (lf 16509747308) (lf 87420906365063)) (node (lf 9002857885867424759956) (lf 8264952079822667284510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151123) (lf 972862740790706184) (lf 5839151123) (lf 5839151123)) (node (lf 7852679251) (lf 1098953083654373384) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 963869282075574307) (lf 107757508788272) (lf 5838921751)) (node (lf 1548443) (lf 1008911876090232872) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061571270) (lf 13154607172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975708) (lf 747675606690611214) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15369412773) (lf 1135019269370642508) (lf 1044942872938086468) (lf 15369412773)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 15101305045) (lf 1130531062973005892) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 8560181044298291658772) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 127553416003606) (lf 1597573)) (node (lf 26940786663461) (lf 1008923970718318659) (lf 1098997064119550032) (lf 26940786663461)) (node (lf 47834058006599) (lf 8265060178308352278580) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 138005084799056) (lf 14967038111) (lf 14967038111))) (node (node (lf 79174032212100) (lf 3228003) (lf 108863999754296) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 900799095546380304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 1135017065582280776) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 738665112927502344) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 918841536971112478) (lf 140748494602276) (lf 44533509398537)) (node (lf 135802102669479) (lf 7896107270340352737310) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 1130494775464869902) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664330421) (lf 108861046964236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5973155863) (lf 1135014320695902262) (lf 7305793459875714990136) (lf 5973155863)) (node (lf 12953559221) (lf 1135030259721961512) (lf 12953559221) (lf 12953559221)) (node (lf 6510288969) (lf 90170355744804) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 140747018469390) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 828744800177422358) (lf 1409392645)) (node (lf 31339370061833) (lf 7822131135164449013776) (lf 1153056760509939822) (lf 31339370061833)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 1130538762373087342) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 135253084520516) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 8265105194513416765456) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 1008922871206674510) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976939) (lf 140746615554056) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 123158389325864) (lf 1044926379994775590) (lf 10134659219)) (node (lf 4362543159) (lf 9298167906335885885470) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 137998641790996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805189939383) (lf 1153002877996924942) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 156136825651220) (lf 1135012667535679552) (lf 101162318168120) (lf 156136825651220)) (node (lf 516127) (lf 8264961095818015064110) (lf 516127) (lf 516127)) (node (lf 680011) (lf 140754334040102) (lf 680011) (lf 680011)) (node (lf 3522827) (lf 101165002326036) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1105927) (lf 3408207) (lf 107763145932836) (lf 1105927)) (node (lf 11476967565) (lf 6715398548333900709904) (lf 11476967565) (lf 11476967565)) (node (lf 57730333810761) (lf 8265096208204882935862) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 6789068426640514777096) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3539325) (lf 2097232) (lf 1171471)) (node (lf 101716973740197) (lf 783713201815928862) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1130493675550572552) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449731119) (lf 1153029265873731592) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 1008913530592428078) (lf 1044926380263669798) (lf 98966046916740)) (node (lf 12886417590) (lf 1135006070465789992) (lf 12886417590) (lf 12886417590)) (node (lf 103367511432038939215052822) (lf 1130511268676403222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338862825528) (lf 9530343438) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 319523) (lf 112155421147171) (lf 1153030369411907652) (lf 319523)) (node (lf 1153027620231151800) (lf 8265060175009817395246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224371956932425629850) (lf 138001057972280) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 81369229557780) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11140956198) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 9297969740255699828752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 972888033719779464) (lf 963875879145553984) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547845) (lf 101164197019656) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 954842291477438480) (lf 135256305746036) (lf 96217938911367)) (node (lf 1499191) (lf 7527091324072197799966) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 137997836976136) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 972852293551194120) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 1008905283517022260) (lf 108857020432432) (lf 118208171532435)) (node (lf 1564827) (lf 954873077803057192) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061472918) (lf 1269840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548161054572732) (lf 891790796242944014) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 25841275035655) (lf 116561319460942) (lf 972886377069412422) (lf 25841275035655)) (node (lf 97926681115943860034904130) (lf 8264961099116549947444) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16980353237) (lf 1130538759554515012) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 140747421122580) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 17181098006) (lf 1597575)) (node (lf 31339370061863) (lf 1135024766928781398) (lf 1099005860212703312) (lf 31339370061863)) (node (lf 98531217821732469624815622) (lf 1008905279020580916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 138003205685336) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 109960827576454) (lf 3178857) (lf 12348915768) (lf 109960827576454)) (node (lf 35737416572945) (lf 9298059812248247402512) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344237589254090412032012) (lf 9298122893429356281928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 954849988058832926) (lf 9002839860469435924516) (lf 10035389090457605750792)) (node (lf 7010591510958326464662) (lf 7896125284738862252062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530389) (lf 1130512367651176462) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513849524) (lf 135249326424076) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5973155849) (lf 918841539252813888) (lf 9002893914660080746552) (lf 5973155849)) (node (lf 16980091061) (lf 7527082325669036064814) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509781) (lf 137999849750566) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 1098956382189486094) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 882787995705966614) (lf 4630683653)) (node (lf 89464347826477860678582308) (lf 783705503087001616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 48933703852103) (lf 7822320307239519846454) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 630578719991365640) (lf 1892581) (lf 1892581))) (node (node (lf 1140957189) (lf 3252619) (lf 127556637229126) (lf 1140957189)) (node (lf 8929043885775664726162) (lf 819741997224230942) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 1135030259721961550) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478797) (lf 7969822176946659196936) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 878300895061114926) (lf 8560118003799113007142) (lf 14161207443)) (node (lf 4362543157) (lf 918829986595848232) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834291348) (lf 85222083919892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1112522164304265398) (lf 7305586271203111387150) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1288081172555022350) (lf 109964249645128) (lf 140749837041720) (lf 1288081172555022350)) (node (lf 12819292335) (lf 864786791201767470) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 10402529328) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 118757188632596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 127554355527716) (lf 4764803079)) (node (lf 11409850508) (lf 7822203192758487072784) (lf 11409850508) (lf 11409850508)) (node (lf 99135164195684672269221896) (lf 7527172407557188288576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 8559955857719852957704) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789794827) (lf 3441023) (lf 134154915053656) (lf 43432789794827)) (node (lf 134702859493557) (lf 9297942726354516951070) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396644407632502292552) (lf 137997836484616) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 131407344877742) (lf 891787500258377736) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087049461892) (lf 864790088797028387) (lf 891813885987192880) (lf 954862087049461892)) (node (lf 499755) (lf 100060793061416) (lf 499755) (lf 499755)) (node (lf 122610110881991) (lf 1130538756467507222) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 6125057700878335901710) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 954875284275494988) (lf 1071964470836330564) (lf 1368227)) (node (lf 140750441906360) (lf 1008901980485697582) (lf 140750441906360) (lf 140750441906360)) (node (lf 8389402717) (lf 1130534360702631992) (lf 8389402717) (lf 8389402717)) (node (lf 3408159) (lf 7969822183543728963604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 12348489776) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 819734302253563920) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1044953874296242312) (lf 8265096213702441074752) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1892455) (lf 118756383326216) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908618) (lf 1008885487811190800) (lf 6789149506826970382372) (lf 783713206245908618)) (node (lf 65424633159703) (lf 8264961087021922041886) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 140754333794312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 1153049057083326472) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 878307492667850806) (lf 118753162035248) (lf 118209782210711)) (node (lf 2056371) (lf 954875276826345512) (lf 2056371) (lf 2056371)) (node (lf 48934106603593) (lf 15570526312) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014640521278) (lf 1071934784022118414) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88858040197222780681601030) (lf 117660831105102) (lf 1098987168514834502) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 864790089736650804) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338135) (lf 1130531063107223622) (lf 6510338135) (lf 6510338135)) (node (lf 3359023) (lf 1044916484659019796) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 91269531746326) (lf 286725)) (node (lf 127005875364007) (lf 138551552344142) (lf 9076770970644182138950) (lf 127005875364007)) (node (lf 117111747289221) (lf 900818886755680308) (lf 117111747289221) (lf 117111747289221)) (node (lf 778327) (lf 140754334302278) (lf 778327) (lf 778327))) (node (node (lf 2751602697) (lf 3408225) (lf 15570108464) (lf 2751602697)) (node (lf 131403384938639) (lf 7379562399781945344016) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 918844280381472840) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 135249057988616) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898509) (lf 810734798842003486) (lf 828752495148138532) (lf 44531361898509)) (node (lf 101717107957927) (lf 7822284265248361283614) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 882790748511567884) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 78074720927756) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870385950048390) (lf 963870386754863158) (lf 140751984590896) (lf 963870385950048390)) (node (lf 1548349) (lf 123151745400872) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 16846323828) (lf 5973401673) (lf 5973401673)) (node (lf 141304224555201) (lf 828740404009959438) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1597587) (lf 3408193) (lf 8560027923010472411158) (lf 1597587)) (node (lf 57727112241161) (lf 6420178585559972954128) (lf 1044953868054364248) (lf 57727112241161)) (node (lf 127008023044231) (lf 8265105214304626065460) (lf 127008023044231) (lf 127008023044231)) (node (lf 141302345474265) (lf 1130534363923857512) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5033287691) (lf 3178861) (lf 108864805060676) (lf 5033287691)) (node (lf 1466419) (lf 954842291477528592) (lf 1466419) (lf 1466419)) (node (lf 112713499443340) (lf 1135019264605536332) (lf 112713499443340) (lf 112713499443340)) (node (lf 1908841) (lf 1153012773199069192) (lf 1908841) (lf 1908841))) (node (node (lf 9731948684) (lf 1134993975838007326) (lf 8560181053094384680996) (lf 9731948684)) (node (lf 9076653868811560468630) (lf 1008893184392675358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 1130537656418992142) (lf 134704738771141) (lf 134704738771141)) (node (lf 974951) (lf 9076626823570268815372) (lf 974951) (lf 974951))) (node (node (lf 1261056277933637640) (lf 963875879145439267) (lf 891813888537444408) (lf 1261056277933637640)) (node (lf 4362592287) (lf 9297969756748374245422) (lf 4362592287) (lf 4362592287)) (node (lf 119311374647496) (lf 1130522264866586662) (lf 119311374647496) (lf 119311374647496)) (node (lf 3547567) (lf 6789077440436839301140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 140747555340310) (lf 13221568645)) (node (lf 7181033515) (lf 918813493921382416) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 7896125297933001785398) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 639585917098639368) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 3187075) (lf 17181491270) (lf 112709673787531)) (node (lf 64325255864357) (lf 963857187447570462) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 1130481580922486792) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1639378441399517260) (lf 882780299124572168) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 434197) (lf 900827139535339566) (lf 8560172046994641551398) (lf 434197)) (node (lf 4362543145) (lf 1135002771930857512) (lf 4362543145) (lf 4362543145)) (node (lf 65426781003847) (lf 1130534358286712852) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986815065) (lf 9529851918) (lf 7986815065) (lf 7986815065))) (node (node (lf 122606218043535) (lf 963880277192015939) (lf 1153049060304551992) (lf 122606218043535)) (node (lf 1441187619047702584) (lf 900815588220796974) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056415) (lf 16845209648) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 738671705970737172) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3342675) (lf 17181212708) (lf 4764917767)) (node (lf 26941189349415) (lf 7084360451406527102992) (lf 26941189349415) (lf 26941189349415)) (node (lf 119310502125705) (lf 9298059838636526469184) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693605) (lf 7305586267904576503816) (lf 7315693605) (lf 7315693605))) (node (node (lf 81605370723245044590043142) (lf 112163272884259) (lf 135255500439656) (lf 81605370723245044590043142)) (node (lf 134702322458773) (lf 810734799580200990) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 1130512367248523272) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17181819112) (lf 1044909887320621064) (lf 17181819112) (lf 17181819112))) (node (node (lf 3691241495) (lf 954862087988478004) (lf 1098979471933243440) (lf 3691241495)) (node (lf 1564861) (lf 105558351282216) (lf 1564861) (lf 1564861)) (node (lf 135804116164807) (lf 1269808) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585662906428) (lf 8781388847497343172622) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 88255274414891845003001860) (lf 1008918473160097859) (lf 972885278900027460) (lf 88255274414891845003001860)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 8389369933) (lf 107762542051396) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 882786898073387028) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 108861718052886) (lf 1138821)) (node (lf 1035923583015338118) (lf 1135023665269669972) (lf 1098987168515063878) (lf 1035923583015338118)) (node (lf 8412670170696942895236) (lf 9298059832039456702516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 778271) (lf 138004279394384) (lf 778271) (lf 778271))) (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 16509747248) (lf 79791760605864921497911300)) (node (lf 1071952929991475342) (lf 7896071233846752313360) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 954873077803106376) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175837705) (lf 900806791725080606) (lf 90167201628196) (lf 26939175837705)) (node (lf 105015777091735) (lf 7527172388865490616350) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 137998105411596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576181) (lf 9395634188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972877333) (lf 1008913531129298998) (lf 140753461166128) (lf 5972877333)) (node (lf 499765) (lf 1135023662652096552) (lf 499765) (lf 499765)) (node (lf 5973385289) (lf 2097403) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 1153029266276384782) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 747680006884605974) (lf 1409359877)) (node (lf 31338833158153) (lf 7379409277394614468624) (lf 1099005860212736104) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 7527136373262611120182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140752589668572) (lf 138005084799084) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11476787339) (lf 3162479) (lf 13154222148) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 7896161305839299887120) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523139655) (lf 9298122895628379537484) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638257865) (lf 972852292208689160) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 109964249595944) (lf 828753594659766310) (lf 1543675923)) (node (lf 3825655861) (lf 9298113863140357341214) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 16845537300) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896983) (lf 1044912086612508684) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269899) (lf 1008911876090257472) (lf 1153030368606601272) (lf 1269899)) (node (lf 516151) (lf 819750794927980590) (lf 516151) (lf 516151)) (node (lf 761939) (lf 1130534359494672422) (lf 761939) (lf 761939)) (node (lf 3227913) (lf 90169885884436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 91270471270436) (lf 11074183301)) (node (lf 11745452171) (lf 1008885487810969616) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 963870381587415094) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 5534689829625983565832) (lf 1990891) (lf 1990891))) (node (node (lf 13758505101) (lf 3416479) (lf 15972810832) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 6715398556030482104350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 10402988040) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960495) (lf 8781532959386884407304) (lf 7449960495) (lf 7449960495))) (node (node (lf 5704687637) (lf 963865983540641827) (lf 1107976775717748774) (lf 5704687637)) (node (lf 105565532897460) (lf 954862082686615592) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038939215151174) (lf 16845553686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597305) (lf 9530114062) (lf 7852597305) (lf 7852597305))) (node (node (lf 999903581552459918) (lf 1008916280780783688) (lf 891820485607211076) (lf 999903581552459918)) (node (lf 141300197744825) (lf 918829986730311726) (lf 141300197744825) (lf 141300197744825)) (node (lf 1728667) (lf 17181925424) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 9076545763175022510100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11140726822) (lf 11208302727)) (node (lf 61026049810471) (lf 7822230214356251344912) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 8265060184905422045248) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 90169080578056) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 900827137522073616) (lf 2097260) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 9297969747952281223198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102158438002440724053245970) (lf 1130522262853320712) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 1107960283043332104) (lf 7986896979) (lf 7986896979))) (node (node (lf 47832447049751) (lf 963869287243235380) (lf 972885277557686320) (lf 47832447049751)) (node (lf 2056381) (lf 1135012667535654952) (lf 2056381) (lf 2056381)) (node (lf 8191327264458147414166) (lf 16845930564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975676) (lf 8560036925811680657422) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1026919682161262724) (lf 116553870327843) (lf 1153049061109858372) (lf 1026919682161262724)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 15101305037) (lf 138001863508036) (lf 15101305037) (lf 15101305037)) (node (lf 3326245) (lf 972858889278717972) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 10067214358) (lf 1138823)) (node (lf 31338833174565) (lf 1008923977362178134) (lf 1108004263508508752) (lf 31338833174565)) (node (lf 98531217821735768226848834) (lf 9298077846437966217268) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1843297) (lf 138005219033168) (lf 1843297) (lf 1843297))) (node (node (lf 900799099506311300) (lf 3260771) (lf 12348686392) (lf 900799099506311300)) (node (lf 35737416622121) (lf 7822320286348798918672) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388872717) (lf 8265096218100487585864) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 1153011673687425032) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035244958226898321416) (lf 86866653634590) (lf 7231952429390097743908) (lf 10035244958226898321416)) (node (lf 135802102669463) (lf 8265042151815214858270) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 137998239137806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134705544077493) (lf 9395896332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825377289) (lf 900825483422752832) (lf 882806687403638840) (lf 3825377289)) (node (lf 1581245) (lf 6715425586424339398702) (lf 1581245) (lf 1581245)) (node (lf 6510288969) (lf 137999715532836) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 8781623034677966864398) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 7969822184643240591382) (lf 2483134469)) (node (lf 57728186064937) (lf 7895918111459421437968) (lf 1153056760912593012) (lf 57728186064937)) (node (lf 48933166964805) (lf 9298023804341949300790) (lf 48933166964805) (lf 48933166964805)) (node (lf 876645) (lf 1130538762775740532) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3309935) (lf 17181474884) (lf 1155085)) (node (lf 12282388627) (lf 9298122862643030704144) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 1135023662652096590) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 138549404860456) (lf 140748628820006) (lf 12013707411)) (node (lf 3825655849) (lf 819750793317302312) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 828747553519894548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928259798) (lf 6051207674188580175886) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 156136825651212) (lf 1135014321366990912) (lf 1071957873766563896) (lf 156136825651212)) (node (lf 12953575607) (lf 9297978763947629002798) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154291384394) (lf 138001057775664) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3195149) (lf 107762072190996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 108862657576996) (lf 1006706695)) (node (lf 12684927117) (lf 7084333429808762830864) (lf 12684927117) (lf 12684927117)) (node (lf 48933703852041) (lf 8265105215404137693238) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 7305577260705321746440) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603766799) (lf 3359103) (lf 127557845188696) (lf 25840603766799)) (node (lf 134702322573477) (lf 7822203200455068467230) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535388905489) (lf 747682759421771784) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503516619794991923246) (lf 891787498379329544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 116558232961156) (lf 1135002774548742190) (lf 1153049059096592422) (lf 116558232961156)) (node (lf 12886417588) (lf 864791188308672552) (lf 12886417588) (lf 12886417588)) (node (lf 103367511432038389123694614) (lf 1130512368188047382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338862694456) (lf 130851414065166) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 352291) (lf 112155421147203) (lf 972885277557784644) (lf 352291)) (node (lf 1153027620231151800) (lf 9298077843139431333934) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810525) (lf 1130522266074546232) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 1044916484390125588) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 130853024677926) (lf 13355835527)) (node (lf 91277957880799342247591950) (lf 7084369458605781860368) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044945627757707400) (lf 1008911876090347584) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547813) (lf 107761266884616) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 954870333050617872) (lf 17181868148) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 819741998834958366) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 8781623031379431981064) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 1008905279020490804) (lf 1044943972181000240) (lf 118209782145171)) (node (lf 2056383) (lf 963880277192015912) (lf 2056383) (lf 2056383)) (node (lf 9076798001593970114710) (lf 2056272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986864191) (lf 78070694674446) (lf 7986864191) (lf 7986864191))) (node (node (lf 56628003282983) (lf 117653516173347) (lf 1044943972181082182) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 9297978767246163886132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353229) (lf 140754334285892) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 8781623037976501747732) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 6125057705276382412822) (lf 1204363)) (node (lf 26940786663433) (lf 1135030262339436640) (lf 140753058463824) (lf 26940786663433)) (node (lf 98531217821735768159698950) (lf 1135006070466002996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457348688) (lf 1130534362850115672) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 109960827576452) (lf 3211625) (lf 130854232637496) (lf 109960827576452)) (node (lf 1369121227842846736) (lf 7822338300747308433424) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 112713566560397) (lf 9298167929425630068808) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 747672310303211528) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605734408) (lf 963857187447791646) (lf 7305793448880598712356) (lf 10035389090457605734408)) (node (lf 9076653869361651925158) (lf 8265060166213724373022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 1130522263255973902) (lf 134704470319301) (lf 134704470319301)) (node (lf 1103514964915290292) (lf 17181016076) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261038683465875464) (lf 105558351306816) (lf 1153029269094957112) (lf 1261038683465875464)) (node (lf 2072765) (lf 810743595673223214) (lf 2072765) (lf 2072765)) (node (lf 119311441764553) (lf 1130504672680280102) (lf 119311441764553) (lf 119311441764553)) (node (lf 3416479) (lf 1153056754067488782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 882787997585014806) (lf 4630814725)) (node (lf 89464347826477860678582280) (lf 810727101253877776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 630578721870413832) (lf 1925349) (lf 1925349))) (node (node (lf 5167521805) (lf 3375481) (lf 13288439878) (lf 5167521805)) (node (lf 1482805) (lf 864777994169024542) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 8265105231896812109908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429645) (lf 8560117987306438590472) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7748434236364146507923) (lf 819750793317302307) (lf 828753598149492774) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 95662746484776) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 137998642053140) (lf 1761367) (lf 1761367)) (node (lf 135805122822326) (lf 7969669057857863204878) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1288081174635470870) (lf 954873077803057187) (lf 8560262128882793775160) (lf 1288081174635470870)) (node (lf 12819292319) (lf 7822284274044454305838) (lf 12819292319) (lf 12819292319)) (node (lf 2056413) (lf 16844980272) (lf 2056413) (lf 2056413)) (node (lf 3326223) (lf 9932996628) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 11006738468) (lf 1543626759)) (node (lf 12617859212) (lf 7895990169053459496976) (lf 12617859212) (lf 12617859212)) (node (lf 119310502125765) (lf 900825483825446976) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 1153002877594271752) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603750407) (lf 3473791) (lf 135254426697816) (lf 25840603750407)) (node (lf 101716973625493) (lf 6715425577628246376478) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553310987325458780586000) (lf 1130504670667014152) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248936169) (lf 9002902895471056437256) (lf 17248936169) (lf 17248936169))) (node (node (lf 116560313360516) (lf 864790095440904244) (lf 101160438923312) (lf 116560313360516)) (node (lf 516147) (lf 963870381587218472) (lf 516147) (lf 516147)) (node (lf 122610110881943) (lf 11007123492) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056435) (lf 738668407435853838) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 963882476215304259) (lf 1098986069003206724) (lf 1400995)) (node (lf 1597507) (lf 1135002771931119662) (lf 1597507) (lf 1597507)) (node (lf 794717) (lf 1130537659237564472) (lf 794717) (lf 794717)) (node (lf 3440927) (lf 828743702544842772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 13153894448) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 7822239221555506102288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 9298113881832055013440) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 127552476479496) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908614) (lf 1008913528579162128) (lf 7969741127546529169444) (lf 783713206245908614)) (node (lf 93696104730989123407855654) (lf 9297978755151535980574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 1130484879725854732) (lf 1744981) (lf 1744981)) (node (lf 8389566579) (lf 1098953083654602760) (lf 8389566579) (lf 8389566579))) (node (node (lf 118209782145159) (lf 100060793061411) (lf 127550328799280) (lf 118209782145159)) (node (lf 1400987) (lf 963882476215304232) (lf 1400987) (lf 1400987)) (node (lf 5973401685) (lf 16846225512) (lf 5973401685) (lf 5973401685)) (node (lf 210014103650366) (lf 1107963581577953294) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88859811084653856798556166) (lf 123151745400867) (lf 1107994367903793222) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 7822284277342989189172) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338127) (lf 138001997725766) (lf 6510338127) (lf 6510338127)) (node (lf 3457327) (lf 1153049057888632852) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e008800d03014f160068182a7871a0c032820088530fac21453c188e20272179c07708590bbe179836905dd4efe92381bea77b17b49ddc6110c554b3e03e92cea7731584214418983123ed40cc90988313065c0ce8fbc830b062400c8184a76f4edc7de9099031a404a9dbd3b71f6a06547d053b78336063c80553b5826a0552390c5ed0b4618aa38ec7210c821c729d9c5f10f0618ba9d8c7070e1231fa290c5210ba94ebe378871aa75b1b74371431186220c2c1c24213877e0f0410953ab877a0c729d4c1350305229641188a4a42b485490e92130ea246ca90ad3a9242a1d3c8d853a98ea61d348dc53a7815603ea9d2c0ab01ed1cfe3ae878a8e771cec324873ea50b06ac94285d4a7471a8410953a187724ba29cfc0fb049602ac130463387d217b42f784108c6318cc2dc863090430d944188820a73b0c0446e8815918a20529cdc25b04c6092c06953998c2618aa9cbc0ab01a513ce27986faa72b02ac07c539383be092c014536d80ba4db29c8c3b907a54e3e00d8656a71b1a3c20dc3e308354e2e1f1806908394e261588384a70f01440ab538583ba1a7432b5383a4c61eaa9c0c13d0ab613f29bfc12701394df634e806f041d4dee9bd8a750e0a29ba9bdc7070e122aca9bcc08f0fd31fa49bbc8c90f59201645e8804a6eb1ab40ff9373a4c62272430c88310c14dc64638800a6df4d1442d536d87c6106c9b5c08f107b20f446387aa91af235c46c8868a6d3006400f80f8a6cf1d046e653659c2a4d8e3a08e16a6c3116421f8ce6a6bf0924145535d8e0a35229adc39726054d66287935791a221b6462886ca6ab0fa42369353808e103a9a8d0d3269f1d04868534d8cae1d7c37a85d4a6970cec1a48c2c919b0e941e2479f919a1e7c9a4c8870c394d1e39688c391a21d5c3d0c7a111850fde1f083f6882f0f8c20b5345918e20f29a1d343268a41cc10a905ca68b08b4110904ea6874144843821b20d107960e981e4a68301b404b533f8692290a99ec5770b4d4cee1f0865f08960fda99cc24907094cde16286610076079a99ac249015e03da783cf07022604147a74f079e0e043478b53338e2a1dc2998c13502ad4cbe24085db09394c96992861ca65b0eb40b381bea6570ec407181c0a61f0e9498747118e221c3432b53298e521de2993c61f264b0f24991c88b111a20b20e6c1ab03991dce2a983dda5921f7a0afc5f70ee505660ac801102bd0f6e0ed80450cee0b840f7409f87ba0d9c1ed409d813e003404e479380a2102a3c8c00b0f261e42990c6b7091910c603d8430a63f187c98ec77f2637491444247cb918a1f2a218c3eb0ad61a7c21853198ce2102298bc1dd0626084298ac66103c914b608781112105147e28f852d0ba91cf634f86f1062e1cf2989c2b907094c462f984a8a61f0e341e4530d803e060a985c135030d4c261f481db00a600a2983c4f10ba94c1623087eea607092412c48af918e22ba980c67900a6103241cc88310714bfe46487e8a5fb1bc439e47ef8d2a4bea09bc13707091e763ce87ee816b06bc05a442b87d610aa97dc3eb08594be634d86a3051911e60ee8478a5e70fac97947a78fca187c3d3888ea5d70dac148447984221a5c35184788fb74bac3ed52f78d960a4297ac4c124bf1e8c3f04857a4be215a979c6a308594bc63508210a5df077410952ed82760602975c8d911094ba61248290a5cf17cc29a52e58d3e4b8e1f58430a5c30fac3518430a5bf07743518212a5bb20dc3dcc8bd0f714b6e1cc83d890a7236442948ab917a22aa96cc6f10e314b5e2f784a4a5ab17c41ce92d38eba1dca968c8c910694b3e351821090e3236443852cd8fa2221a3d1c7a310ad4b2e928888690ef223443b52c98f4221d23f6c83911061fb2963c5f709554b161cb929aa587204446287d2a58320d4464889ea57f06ac0d780f8a57b0ea41d98bb8a5771c1c1c88766a573092414652b78c7a1ce295ad2b50e9a1d3c84c52b5a1361d4486b50e5a14243743a990e4a5671e9446952b1836e4abe05b929aa55b1a6439c52ab810e39ca954c77d254f491446552a591b64a8e928928ea5430e5c1e9528f871e4a3a94fc37905294a760ef81e107094a6694c83c6a537092412f5299a47a1dfa94bc7450e86426294ac4890ba94a4e3ae839f0ee94a4603980f88f531ea44098300a51f17ac3838766a51b49c41e3528b904e1f4646787d0a51349c41e2528786a241f20e7c0f5039d4a1609e81cc901f233c407528387da0fbc2ea528185520b4293fc57f09d6144a93ec0d124f707ac1305279836a1d9c0a086fd0a6d49de158927584920e6c1c252738bd606d2938d251104d49be3d488710aa549b61cd825ea4d70aa418052698bd61d9a933c675081d49963f39263918e1fc207fc77d247a0f2a07ec0fd002e03fa930c8e3078a20be3d3882e9123182c3bf478f8f1e224431d525f9176237a92ec77f04f2496e46f87ff91761ffa92cc60f0efd1ff646c87fca4af04d401452558356073a929c4f10a6d494646788cca49f0704926c825249723643ed52498382491e47087e3911a1f8a922c8d911ad490e05b825ea4830e541e9523f8736096a91ec8d711b220923d2c7a50fad046e08d87c18fa2233c3e043cd8bfe187a1e5c3cd06b20f2a91dc5df071606d291cc603074e06fa311c4870945188631185ad0c41) (ReplayFast.packedGroup 6 0x4b441fc5333a6664162a39c2f52615517e340841aa8770184134868303fd50a632f86aca80f3d9421f8f62a7a73d942258f60a7a31a0420d93cda6de13929bac49726754cce215932885cb0b94299532f8d1e09a4467c8cf27194ca682e843f20ad4c5682d843d20ad4ad6a38868f04d2233a880c789013d43961df8f678c26495246cc4b509663d9a467c8450ff207fa464c8c9221a087488048c9844a08dc87d48c78d3a083a462c2f5030922f6351842e91771a5421747bf80c21efa45ac68326e9226e32d945e91331a1ca1d4897a56a439244ac3e927a52236034940691170f8c9e6488380d250a2440c1d3262921fe3ae933290fb181c994487b89964cba0f4c1d303d1079e0e981e687eb0f841fa420383aa080a0fec1d503f910761f1841c83ff07540ff41cf8782073a20cc3e30831107e1f1841e9063113c9e840a9906202a23f2c8310fc91f6641887d8909322344244823911a222a3e6c88d0f991ed641187b48f37208c3cd47b390461eca3ccc8830f31210e44188428f77220c3dd4851917621423fdc8bb0ff51f0e45d87c290232314408481d919e2072404c8cf1011213e467884e90972364425481391b2204a406c8b510191e5e45a8796890b22f4242485f917a217a3dbc8c90f6d206e463881a9017231c405478d918e1e3231dc89b0c7521e644c863a90cf225c31d4865912a18ea2dbc8810b6d218e43e85b6909721e42db484990fe16da40ec87b0b6d13be43384ee9037218c277480d90ca13ba242c84b0909202e424848486cb20741b2480990360d92157c80b055d1ed640682ae8f2f202415740a98f6a02a2005c79700151e563ca800a8f1b1e3400547998f32002a3cdc79b001551c63478069096a106aa37c69b085150ae031942aa8db16749de53ef80d24fba192c3eb0649500e222940285e70fac179421383ba084a279c75f09e54e061f79380a71b01a49c6532187da4c820afc75d02bd4cae306932aa66f08c499b479387d21e4aa35c3b925414c661f49318827f06b409f46fb8ebe1bea107c1dd041d08360ee820c891b0fb424641ef83b607ba105c1dd0415102e1f4840a88230fa420846bb8ec21aea3b8c75d0ee11dbe3ae876e8edb1d743b6442f87d610ba15ec1e1057913f61f784fc839706ac0e541d1835607420e4c1ab03911dd63ae8774a4d30e4c934440d87d21032204c3e908110c6e03c831aa7db01e49f652df80fa4b7a980c3e9260151a62fb9292948300a4325820e86d71cac520426381d200a212ec25d06d6098aa33c46325f5519603892e2a7a300f49e8537584424dd2a31c69b25f54df604a804708e5207e1de92768faf1f5c1b2888d103d084603781dd26fa1a741408285042150561e8941482b70afc0ad546180de4fda3fcc8230ff1517e11b86aca8bb122425442118422516e1838384a55b1a642af92aca8b31a6439b537583aa09ac9ba5457a6e61ab2a2ac04708da4f2aa29c0b101f54c7e300931ea5e3025400780fa8637077418d92f0a8a34f64356544f862a0d529fbc1dd27ed4ee634f93b890d7233c43553d187c2197c9e8544987c65122a26c07b25c114be03e92e08a4314bc29043f987c20fe2100c1d50401512e1ce8384a74701e40ee831b27454b3e0ee92cea893150c20e53d783aa4f5aa23c5290b4d21d62db8875118a21f2967c313259d511603b92e2a887197c33f86aca787043c04747f1918e1fc49e153f78d424fdaa20c6f1287f1a8439b543d80a24cc29e4c3fb0b4922963d988a50d5915a645287b28acf15a42b348b98ff218ec411889a916701ec9e4451d8a3a17523fac5f30a6d10b634a83eb00e210b23dfc2690d1e07541f184bd287622cc45c88bd104621043fa87bf083e080c0b780e6a87712f4a1cc6b50dad22a646488a8a86f22f445954358cca126ca075371a6e20a7aa19c265053d50760ea941ca863010c04d53e98ce214a49f4481991b220641b2542f87360bc2a16c6b50d8550ae34384bd083550a617b93eea84f0fac34a8469085914f60ee92ce8a7314e42dd853ca84b1a4c97e440f87d2103aa11c41b284303943de8840a83f0de414542518cae094436c8290a83b07fc1519371a6e21fc2a0dc6b30c821cdaa0cc697282f11bc9fe47c5918e1f12a0ac2db06ad504e18b8184a8230b8c1ab540f8d6a1b12a06c2e302b14f2634a83eb08ca4f22a05c3090709502613280faa80f0f8c17e93cd27de4f769ee8842a80b128424f85d48acf159c2ea540380ba4f92449c8c9112618eaa00c1dd04214ffe34a846127fb19c435953fb90861b5c44188b6a7f309ac36b53f7862a08429fac3e100660fe29f4c3e927d14dde3e887dc906b4ddc41a53f383aa1a3417e8200a7e31bc439b53e980a24fa29f7c1d50d1e08029f6c697262d4fae34886dca7d311ac20753e78a524cc29f2c3e30d16150420e53e3801a007433a8527081d4f862948156a7bf4b4441f53dd91061fda9edc5c50945157e32786dc8ab7157c2ad85d4a7b34d1444e53d784d607fa9a9c3e10cd2141c1fc457587d6118c9a945738ae6170c2ba52f380fa4bca9eac4f10ae14f4e37886750cad4f4628483f8a79f19d42939354a4cf0fa493353cd8d16153420e47b191061ec29e5c06d01350c9634f8071085d0c8e191837106494cde0e99336a78707549e147bd917a1ef29e4c563085d)) (q (ReplayFast.packedGroup 6 0x19c7314e67a05a3a740328e66a05b016402d805d205952663369498a9d311a404d533388d24cca92bc07324ad539e34781fea8971c7c38c82b12895418603a9060a9cb18540e654e38cc21ab2a70c07728c5537e16f81589ed314347b4505f80ea417aa64c679299153763fb84330f62023aa60c04f2981056e336815aa9b7185492a54d98cf2014c9bf54d7841e207ca00531780f24c5aa6ac04f0cee0b9c0f754d390e6153aa68c04d08153cde22f8f36a99f1984a4c54cd8cf2014c2085321815a4c82a65c681088e00c433088a48c9f193c31f871ea993014c20748a5914a023aa63c55d0ab21752a62c5290f25514633f84b328a1530e02993d2a4cf014493353d78d124f5aa60c673297f0b7c0f754bd80fa4c12a5dc07b0fdd52e633683f6a8fb19b4a3e54b78d0e00b408884b326d952d624386baa9670ac419054b18d2a0bcaa57c67108d61acaa56c6730d6552ae34a84650d6552a634b86b2a94f01e49e954a5861e0d52a51c6a3041d5286037809aa93f10fc3565451a8a2106a831c06b024202ac831549d80d6048404b5499806e0792a4ac471008a4f2aa49c86d10c5521633b81eea8ff0ac41de8320a8f718f497d547387364a6aa38c0cf094d519e022806f27a5512697f889f0d5951063519466a7a312d49e8479d8b8618aa162c03f0cda5094162883b0f3a079aa12c50907f15056116844f27bd501e022825ca7bf19b40f287ed07f14f4e34b867326ff5004107881f03dd4dd633c81eea6e70e5c1e9933b86e6097a994c06d01294bf60389426a2270ca419182f716bd444601f86610d5a227c97f81e482b700fc1fc81e709fe056a418c683106112b6341822703fd129e25385bd0959407e931906327de007c80f50678d1e01a413584b3119d418e347806924c650240ff5061850e1a749774263826a098c9d4505f850e231a292d47b1ec11476292851c9e87019ca2440e781ce3d0a6b0c3b707a9357e01c84970c69226630e881d110d18d6270885d10b64b449a286348a570ac417443258d42083a128c2b909e5039e073806f064a10cc82c9113096a018c12894611abe3584832868b08362104a1b852b08e21a5c9f6905b041e4014132818f20ce3ebca0a821120c2226482f452b896a018c219946120ca1a2c20d883f25a24174888874120b6418c23690550cbe52749e886170b4a13fc29583f9007a3eba128d11320b212d420980e700de0774192905325fa11c434b905b041e50043a8874b077a418c832866f0de20c6c128948513f94bf6829905d0e921d3c832944120c54b869ef942aa5bb14c42085113a226415a888d11120b9444e073806f25c14446889874728c24192441c21d11051cf61dd83d881cf3d0c8279059293a1cf41928433222211c4237905120aa416c0319471108a1fe4347826904060bd425a88410f7a039c0728003107e4b449a9900505fa4bf2888c32508661cf482c90511f8e088482e40e7a652039a3f8c665014600e406192dd07ed1cf682783250e7a11a482b473d864a1cf482d846720ad1cf619284330af2444c888847300e24d0c82e86830e8e1d3439e87f12876498c44e942920a94ca60dd88c504054bf6832942520c54ad627f803d07f1449624a933aa247522c2705113a0ba1d4c8295111864a118c82b51098612061a87ec84b0f9d409e1dc83d6a0471a6c97150218bda14d27e3c06125691fc6341910922264444a14869f25fa227417a87f090634dcca1d473d8d0601843a3874d0e7a197c356889f113a4b449318831287608047e3947320411cf681191250e7a448a812c5ef0945407e17a8186864b4ca41924f6b82a204fa7b0c03926e92b063789458864b3d0c560947f064a401482c84b51ec13da633483f895832b0499990569ecb3d8c58a8167187d3d8e0b6816915e53d86648816d02d230eca4c8b1095832b047a14f5da5820fd279bc529081d2b0682c947f064a520c7ae93431e6e52645604f5da04a12d48134ac196ee05a45604f3796ee05b45ac48bd84d207fa192d059203e0c947ae806f117a3d8446cc04701350c96a3f901f1e6e43f482c8065064a4ccc7b18f610d1e19c4815848f013a040c99785a9282e3dac30b86910a9a236420f936f09c50c96a038f6527a60c949e78f6b0e823da280fd01f265301bc9bf809a8f2b1e54072501f813a040c994948321fa51fc82c85a90c2e527c80f904f013a4164081949520a2505c348905f0f7e4182815c047205319c4206501f80c612d4a49901f008e19c4a0b868f081a4cbc348848f205640a4271827310b6498c9a282030e62107aa4fd48320ad52760869050a9371714317532f8d261aca813d01f00c24094813902104424cbaa4cc3bf03915216a429056a8371a4ca0d53f197b605bc5d7531580de026288cc69327e1441e536833f151543f6a4193149193232488c90fd0442441aa4bc50d1911525682b843520a9524e812843520451e563de8794a9234f7c20e548f8a6a172c252548d8b8a18aaa45c85f106d52263f285b6a90f184c0e55485a0b6150c80252678a62499aa41c07108554cce03888baa62b4c5482c5329a0b24ccc0389328a903122405a547fa7964dfe020937ea8fb125c1fb463587ee18d420d4f619ec610d47b0547ba58250a29b9d373285151e641283c6a8ef02b424f9320a8eb50a432f803d113e) (q (ReplayFast.packedGroup 6 0x177c30e565786920f2a3b9c773037d59561b9836704b5594e3048169037d4b6e3c292daaca3184c3c4862eac9f1874b26d31b0ef9592e2d785ad07521ca4ac5877caa970a3414880ab2a9554a61cd952905d559261c69524ac8f17ac0db4f3f8a823cfa985c0bf18b94b7605f81b6860b151c40e4303860a0d7c181421384260732256c05b0959056e96892ff02b53dbe02892dc9edb11bc2164e4d80da4c2a722ce451c9a08e41138f6c9c9b3de410f8f6e9c8b391472382211c993d7e14c8f5f1eda08647235633835a06bcb1956458ac21cea6f1c44708a6378ab21c2cb03cd59069688d9aac7f003497d5457a7c64bea0ffd45703fd58f60398100ac7735b46bc84371ae11fb633687ecac73059c6a65371a87609a40869370919f01a446747ed807e1fb2b1bc03f0cda079295fc077257d58d60d781ab050e01d407b538f803a4e3a3f6c3f70fda07929b5c4b326d5233e34788ceac67076c0258028abdb12d49b653e18212023a6d4c65f0d061ab26cdc65f07ed3656af68d9b1b2a086466d4d998966306a6c8c05127c1334e6c88cd319e1048e02481229b2336446d482191b31364611382331b21334e66b821b19a558c609095f0a7e309cc25e93f115a958560d681af2c2958be93281e4ac5b0dfc1b681af01a6012c12d562b835a06bc0ee807d005158a61bf836d04b5589e336803f26f34de40f256258432023ab11c60f03815886a4583f6ac3f196c11386acac3b01d4080554d8bd65532b0dd32b2c3349341e354a380fa528ab0bd3f70ae14f4621f93d0ac27333c6b382391af957e66b38d7d0442358a9f0c1ad27c1370e6e18d9b047236a26e1c21f044e370aabac60f2aea491c99654cfa99e0a7eafc829ea96f1104a5b5499807e19b4b099498ac2b190c3228028a8531a04a1456138fda0fdaa24d4cf0cc25122b08c14f03cd583e2598009892e0022b06c46329c11ede10f868f26d9002621a803909c2357c42e80090f6e030aa01c26b26e24f5a9b5c68726d9339602e936b28053386672843919c1582e9b59604a9970174a65560980d222d2a11c0632845533e11694ceac0f01449da560580ba1072b01c3150e7158060d681ab030557fe338846b295157f605181050185229602e865b0472111c34088a4abf70fdc456c835011d1fc624d87f0907322b441c83f6abf34bfc40155f7908622daafac6032b9957ce34b820e9483077452055f186da0dfc12f55ef842a4162685c3a7078d341e6858499092a341a685cd0b0936379aaf6d5ed042a08ac66b55ed9b22087c669487f8bea0e7443f55eb8d4601f4a6c55e987de0fac2b755e78bbe54d2af2c17502f600a2ae8c5f709e2167c1fd95d10a66188c38855e38ae615dc27885aaabc313c42cf8534abbf0fa41f684a2abbb1c3c3898656abb71804ac4931b0c3957661df861502fa0732aebc6490c7a1c7aaeac47d08ea1a5497155d3877e05e40e455d18d5e108423955cf8b9617142b855cd8382572e3ed861ca20702dc06a812685273a54895822722050a3e1498373051d56163049584ab931ca4ace55c790e64944a9155c58e5630b2ae1c6d504f1570691e877cab7f1c1c3848c98ab7b1b2c0f883b9051956ee350820cab73177495d55b789f204faadac39925a556ce1cc95b18f0e0f62ad7c07504155666acc88d0a4b30ed492c555582825552ad6c20506a556ae39495a9918649a2ad3c7572a361df297bc0d525ed56969539524aa0717b4a8155a38f0a027aad0c5d90b161862acfc35f05a15676275857f0aa5566e308862eab3321b42895597840a4eaaacac3a92abb181caae55938e5256461d4877cab1f2354a91558d8d961a9c370558b90ee154aac4c6012a11561e3958756ab0b0ed4aae52a98c120ed439492a92a4555861cf9560ab0717bc315557f819655faac0c3f10a6555fe0628028aafb17142545289a5121d9aabdc72302c20c8aabcc70b2ab555de46592452aeb183ca8455738bc61d5ca7e8766aae30f14ab7d2710ed155b6067812aaab70e44aad556b902a1f7aab0c5f12ac155a633a840caacf1a741065565843244d2ab1c20501de0a2a437c7d910dd55863c192d2aabf1e0c318555d8e521df20e1c60d01c6070aaadc2d1102223443b35559872e544aaabc4f10add555637e82ecaaa707cc17f55518e521cac61f554fa91a12a2aa6c3930ed1552e03a8028aa931c143838c08aa8f01ac080554591a6208c30c5543819e097aaa0c5e3257554fe171871ca4bf497c261553d8732544aa83c3c12a0d54ee1da92490ef954e634f8428aa6f1b543bf5535828e06d2a99c8db2a63494495d48578efe215c261552f8baa097ca96c0b30d721232a95c2f12a530de412d5527816e06e2a92c5e30e0a1d9aa91c70524d1548643b8780aa3f4a9c3b3551d8eae546e3d088dcaa3313ac3c0951790922382a8ac86d0a1d544e1dc83d8aa230ee4148451b8a361752a87c7310ef954369229508aa17182ca84c3af0e561df2a81c6112a0553e6a7c849caa0f03c47b355058bda18b2a81c59d0c5954060788290a9ff1a5c10654fd8f422342a7dd4ef033d53e642887d4a9ef011404d487790ee2382a7ac8d10f421d6aa79c3912576051c46987a5036953c624685d4a9df1f443e45241876e0d3492054ed82c21c8c19054eb80f610aa733c7c30fc1398e8168e6700d2) (ReplayFast.packedGroup 6 0x1b40c0578b85322d84b91978995925e1e395953aaf0b1f44b235781ae965e02bc1c1151e9d5e06bc1839b07a62f0c0818b6d053241f4bc282b12f020c84350820f00ea574c7a380d716155e0683e9785056201e41078697210e08ecbc0578583e20834b4c86970476421abc1c39b07a62f0c1cd83d302062db414c96bb20fa41a461a822305620c74bc0d7291ce55dfe3508075041d5df604383371ce9563e1c992730fb2563abb3d76715b55dee30483b52a1e05bc9df5779aef208bc111904eaef339c410b8e6eaeef5ddc11282231cfd5dde839823b1ce15dce1d9955caedf021c67e54fb872653ec939576783e65d9aba0c1c925e301ac9785729873601b404a81eb2e815b060368186aad75d2c642976f069a2e54043956b07725ca2ab5d7732e963214bb7834d18b60ca4b608b3502ce0eb4baf97510e5607c4ab556c1aee60924ba58c852ede0d3462d83291446287c1cd81ab2eca0a349d08cbd075e1cac30581f10a7a5b043be88dd102a0c0cba282ff02c233141538615070a17342bb577580820962bb9d74b190a5dbc1a68b95010e5ca65f5972905325a62bb8c103103e5c040d795f100520344b16576faede5d2c9208c84aedf5dbc59a974b190a51acbb8575f84920a2c95c80d50d965d7cb11577198b62e545f5972901ae0a6419c96feaedf5d2c642976d87360eec1e9576b80de5002bb2d6710db21b6cbb29642aed3082cad7807903915d9e19c906aaecb1d7cb695763802e034abb0c04305dd5d7e9239258ae970f0cba5575da78e4ca2badc3c124e95d660b081d0aeaf059c18057558112166c0d4575382c20c9aba8c60f26595d3e2f384990ed15d36006820aa5bf56ec96f820b00f215ca08ec4d102395d2eb93829d172a5c9cb4f838d07525c544139676ae930e8c19983c6ae8f059c80456cf82825b3aba2c16d0e620c0aba1c17b03955d0602182e8ae7f0e2c1e45729ae52316ab9ec38d0ecd5cee3c590a4ae731cfc6c7573784920e743ba973585c2096ab99c7232a751b2639196648d8f1b2431b86c684df09bc3bd573187360984174572fadce4b72b96d37725b95cae1c592dcae532e540f98beaaa6f182ca9b57278f164242b92cb612a162e1ab91cb4501ae2b22b90c3a72d255c7eb4088e2a9db5994a7681beae3b0784b6a52f7a4b24bdcb1157198bd65c62b8dc7a52c8d5c466b49710ae331da4b8bd2b32c8d5c563e896472e2702dca39557d8b7255f2b88cd67103d5c3e3e8839b2e1b5554b23837924855c2e3b0824d07091c5e3078716ae131b2c37156c3871a5b0c1e4570780d60262b82c827079109be1b1826f05fd5c0e1d881c0ae0306b41599274adf317ac1c996f903695b6e07a96daaae71c142c99572adff3dc4ad7912eadfb036463b56fb9e9256bc83556f9a56649a2b7bc1eb272d5bd692a80ab2d455bce03c820eade30e14b77d255015e5a8ab76c71905d95bae38c82eeadd30d1c19a8b60adcf4a2c1e456958be65a52b72d24d07915b8e1d383492c32594ab70c3fb094d5b7e2869474adbb05b40d156db81e600a2942c1cd250a061a15ac2b50df55b661a2907c8f9b1f3441656d78c1a280ab6ac2b300515b4e1cd9275253a0ad432b56d18be60fecb3a8532ad9f1bf417856cd851a5afc14856cba196416410d906ead93013423e56c7874e0e8c57e56c598a2036c5da56b7874a5adab61c82724a25922b60c07527ed5afe03a9400ad7b4a2c1e556bb83e60a64834556baad60c0ab5ccf071e1e420c0838f46ad6f0e8c5da56b582223c3ab59c2b507095ac61f483eb08e51c5e06b81c08cf7100438b867aad5f4b7465456ad84c20bc2b47c39b2d1d5aae7a396a7ad4e2f7406c8adaad5307b412e56a781ae036c59356a5849603eab51c1cd24aa5a8603980faad3f0a7414d8b44ad3b49940f3569b8dea195ab4cce732d2e41a2a32c47d28ca11cab4bc06f04155a561fd84a2ad27036430681c0ad2307ac12e568f84b65a3616a8384ad170b7c12e568985364c3ab43c0db099a0472b42c349214952d612694b4ad070e8c9465681905e0f1ab3fd26902821bf429c567d874e0702b3dc7d125b959e61df8384acef0d241e356758b96128ab39c249247d09861bc82608e031c044495671873607b4b37c24904b5590e36c86db0cad357e21a8d5ea7a304349e8561f8d06587a672c44519c9505601f9414a8a310fca28549f8d02527a292c44b0a4920c622588309bc719acb2147f1820a1fc2670cde319c154ee307953aaa6b0e3ca9a54cb8466532aa3ec03728f94f7e01f93dea84b00f4a1251098276442245ec0611179206e1f3881a901b0f9c40644ef87ce13ba157c1d9055d1ed60ec87b48f2f07643cb448587ca1212405c3e5101559963079664aa1f0ebca8756478726591aa5cc03f2971539e03494e69ed300f47b4566d80da4ea279bc0511e6d50ee110943aa7730fac9dc488b80ce222ab35c3bb1ecd50e625e868704da50e20e7c1ab039d3dbe33a8f6eac570facb15502b88de40aab34c3b5249649143079665037e1c8c0b08570accf177c1c785990c3a4b34af35665876a1df2aaac3930bd61f4492881b52aaa49a2b31c5e302920e4c0da550f8c0e543aae0c60707521ca4ae09656acc317bc314565f8c1e492c92281bf05f61df296ec5e925b95976300861cacb7221430e56598bfa)))) (q (q (ReplayFast.packedGroup 6 0x1dd42eb85f50796209c3e896ae8d87568cb4f8d6b06aa0bd484481c70ec60e6c15f810305c61c3c38982e11f66414401d866703d21f9c3f5926311564224828866704b6093412e86c70d86123c31c86b52736422c00a8041270a39cc834821900b60802758cd6b2b46071c1cd810316da021c7398eb128d21dd463785f5017e31f478781492f220104b528fb29d630b8c38a8fb3029231f2745ce8b221a55947584e8b9d16089c11990faade31abc37148578c16215ab57c38b24f65abab74d6e92de14cd62f2838b24f705240da4d6bab46071c3ae81032e464cd493d9725103e5c446b58ccf046a0d245b6572582065c8c99a927b2b465c94b74907d2e4f39d408a9096ae4b2db4bbe8c34a4f7092493d93a780d601bc1455335ae460dc41e083bd274e5ba483e829d26694e9ead1810316da30d49d38b0a85af0de416b825aae47568cb4f907d2dfb0d24b78c34b16d95a7eb4f8b6d05322f0a88ac75d07365a3c12d85c105c21dd274cceb5226e086488a4e8b9d16086c74c55a3ab464b6c0e356bf829249faad1d5a3038e0dcc1e796beaddf1044a66804d04b15afe1cd96bbae6a1dbab55c015004e055ab52c01902ad05ee30a817b03a15a661cd87130edd568ead181c6ac27005c105556b8f0a1b824d6c0bf0365071eba581c7135a0ee41e08b0b077a30d439596fd2a754e9e0438167066e402cb948e74a5570e4c96e5243846a08e410f913c9c8f0e4c93949adae964e9c0e383b707764cd47238299135a56bcb5549ad838e0edc1dd8e47266a26b49554e47a4862ed24d6c9ad038e0eec1db9335079e0dcc081927b00d6391cb5d9243aaea2b6a723cbb515fa0a6406b8f80935b071c1db89ad07765a5c72349ad838e0eec1db83a106e655ac1cd89ad176a2bf438b87dd0fa2490cb2349ad838e0eec4d69723067241f49e3c10d212d26b6bc497872ecd071eb09974b278e26b44d881c70492040cb4c820524f62db43c5976f2ee11dce2758772ad334f1cba581c72ad630d4b788c76ac275d2c9e381c72c265b145855613ae964f1c4d889ad038e4ae40d59764a77f0ed430793bf24b141ee83d82f921494f1eb5293c7069a5a640e382490206584c104869724f64cd40438ccf2e49584e1cd81c72d4a4f1c1ec834d2d320774124956b28025b3400e806f2dde5d9436f9612ad4b071cb4c93c72ad606ac1a6824902065a94b5f82090d2e49ec04397259ce6334473f9275045a0b54737527b87365e4493d56bfa62e5afc0e457198e52315ab78c3af0e56182cb8a88db0ef95a661cd83d9278e0d34b4c81c704920a2c95c956b0736040c36f947304b64e540ed801d2eca57e4b77cac916c22e1c1d696932e2a1f72b62c3b52ebd5a96b92971511b549ee93d8094ad334f1c0e38249051603d40d58249020651ccb4797912f2d4f1ea3581c69ebf0ac418e41c7ae965e040e38f5f274f2f0c5b682992e4d3d7e0f8834d2d2e082cad780792ed23d7cb775335959255d45b04f5faf165a647a380872e453c1e044859b034d071eba581c717863d7c14c8f0721213d7eba581c716d93c1e0e3878a9a9f0e4cb8c4b45816e5c6a0e3d781069a071c99a8d4f1e0e5a945a28bb515b6059c8049007042a4012783c06d00e63d7c9d38b449a9f4cd41cd834d05aa4f1cb528b45176a2b6c0438167201235346a78e61070a01ac12a8f06ad4b5e2cb52806b1e8e5c8c06b96bb15f94f1e03680731ebe2d14b7893a5810e333a99ac39b069a040c9e396c5274a096499a96b8a74b040c9d297911ebe5bbe5a28bb515b6021c0b38e60ad8b0e6c1a693c7020607ac16a80952d4a2ed456d96392de15a96955978b16c25d1c56453c782064bb49e38181012a007c0d680f71ebe2d14b7893a7810e39c473982151cdd3d7e955978b2e463d1a0e3d781069a071c9a386150e765a947af82d5274d5a9608197412d4a4aac5da8be7010e05b47304f5f80da01cc7af8b45176a2f9c043872d1d0d3d7eb7796bb2d8a3d7ab77cb6117222e1c39680db1eb14e9e9a385c7073606ac1c2834d0c2a1cec0818255274e5d04b7896a525570a6495556a596c22e44396816d20354e9e03996b8a68f07340399254838f0e6c08181c7268e07249d396a504b14d1e0e3839b2f2a5e041a683292ad605849a38b45176a4d0c04386a729f6050417886fd24d223443d0872b0ea94d1e0e3979503565e041a6979307360ca4ab581032f365e5c94e8385268e0044b77534784960e6c9c995e5026a0bc437e934705322d845c892692f3b232c922950ea68f41a47398fb320a208645b08b9103324d1c934579b8736040c04a979100220964b77c1870c2a5bba0e3d79503565e041a697930736040c0f582df012a5e5c1c29393038e04fc2e181cc838f5e541cd81ab020607ac04a9797070a09540e396b8af3341a47a3827321155bc65a2808719a239cc1c282551c76044c73d41c7838e040c0f580952f2a06ac1cd96f12f2f35a466881151aed5e56bc0834d0736040c1bc82b305aa0964bca93a7a74e0722bcac103030e1854b7a579392aa263cb5d8934af23010404a56ffad4e337c11b8cf2ad4f33746db823b1b89391e0f8820d2b76082cad7869700f2391c5a28bb506721cacb538f8c9c8f5e2c7238b612e463ce4b7f82fb1efd391eb538e46af1f1c641754e479c8e5bfc11d8f78af1b) (q (ReplayFast.packedGroup 6 0x62860388128a0ef09b41349076b13f208c30f589d8b16165454b589b8c9218f438c578f83b60784bc75271871a49c4b9e5899b136626414d829d1575626e5138a2d052e2892c4ccad105322afabc7c6550c8a5e3ac4bd649071a4a32c4ac603074e624e30f87db038162461d895f486732afc19c8af0b11f16542c58c60aaa70eacaa955cd8c060e9cae656edaf165bb2c46c5990eb14bde922924b04920ef497b415d803200340ae526187524984aae588b8ca6190c38f45538aa64aeac44c7d12c8e02dc12e57e98e125fa2c43c58902d25e6cb29555b8e0e556ac42c4f12cd161b637e986cb1070e14183828aaeaf0eb4bab58798cee1c6ac2dd87930b630aac3cc70730f13cae039818281ef03dcbb24f0d86860d246014e3d9c7a3cac0cc8f0caf4b01acbd280f8af4f003cbd35881801e003407c587f808a025207bc01f003203dab4dd2832d361752c37c1491845546e30580db30dd496ea8d875884ef496c13b587da74e02521b0c39707720d82c3dc35722d14bb603c92ecaf6b0ebcbda471787661c5a9eac61527a953ee1de94fab0f31c14611587782923f129a6c69f26991f1631e87c4b0eb61d4ba857578fbe2054bab58758fbe20543959756b0e7179c95d575785520cb4bab58718102069ac37c6d53071157e324855eb0db05041685771876a5dc4aae586b873e057ac34c33d2d7a54d2c33c3a72c325a4ac32c5f518f95cb6b969692b0c70e7c1c25813871e604a951d2a3104e0cfc1e557f1816e5fc2c30c38f2ff24b72bf4c38f2fd25fdac2fc01f003203eac2ec5f30baa127c29d585b8e12330ab6ec1410a750d962c496dc859b051c1c7836505994b0e9619534afd70e3c0a397eb2a691be60248154857b1be427c82bcb0b35f943b757c9876a5f2294cc3a92531615e7889097022641f2c2acf5b021a4352c29d0911eb6042474450479de23fd40c59046b0a3007c00880d2b09f007c069584da496491497b584b8c0e182c65c5849865a0b32c23c38930555ed630397b4b08b3144c21c2a904dd610614d972f87165cbac1fd5d9190160561c59814a5675fdc9599540b0770e4cc1d583d867a1f04a9a583b91b6238c93996808f8b18fc36e41718fce1f140b858398902133426157e9829e5fa2c1bc6a72e1160d60ac81491f694e760b6939cb0670adc1905831877660be1cb83d884df1cac137582d8bd653cac15c3a930213ac62bc8eb0b0532094c13d2452ab960960a381b0b0471bf41695821a58606c2c0fc14f0e120b42c0ec6950cad09ee37e827ab03713ac28855a3877e568ac0cc6f12bae1ce2c0bc3bb25b50d964088364af2f5e5c3e958158752604e951882730230cfc1e35273872649ca3ebc7d70361603e04481a0a73b0ebc398939d2a1d6036102828ab0170adc1c258098d9621f2c03c2492536601612d98038096600633981eeafff01140f754fba4964914a76837925ed0d8612492b111b61f7497b42cf828e53ea13dc1e3059d09de13d836104ed5ff63ec88d525755fee94792a72ab95fe63ec88d5251d49ce3e8925124e60b2493457f7871e17940a781b4aaf317ac0a79578a5630e4c2f587d125614bde1da92f6afeb0aa446d88dd101e20543d082d10602063c3ab57f380860552bf8c24304bd5fbe3e881b4afdb014c9ba57eb8fa6204416657e9a5860b42bf3c01100320252aadc5eb2ab55f9612f825b2fc7012ca4257e18b8a1292befc3ef07d214cabeec04b00920ba2bedc34913615c663959718afb3042c739576faede2092bebc3b925b503fe1d1872b0c1603fabead39500ee01ac23b57d3801a055abe8c291051a01d49ca565f875e597c3e757cf8c1e0ed40df57cd873a1c542fa8774ac470ed4b1144ab8be612ac2e5853aaf9710cca5c57c9878e5f1e9269750af8b0e549c845538b5e154abe1c42108f55f06339866f05dd5efe1d4860b078e48f4a8457bd8d96035414757bb8b3e13c4bdcc3fb25cd5ede0ef81dd0519492692c83b50c1e4922bdac7310f015ece278859f0be60fec29957b182f205cc014550d8c165432b59c75f2d655ebe024804b05dd5eb6148828b2f571a74a0053078be64c1abd4ce7f1ce2086c73757a7801a03eabd2c00f012932fe2c98cbeaeb30354bac57a38de24adc38c57a190ee153abcfc4f90ba95e6e3ef97978f96068abcac63f0e3127964f289e900515e4e30387312a1e1604275816d2b1553b630783b524964914a76578b85d219dc1765789877e0c7ab3cc2b12cf11dce30485810ee55e064708780aeff0ed4b494e679cce045abbec04302ad5dde2fb8774aee323843f19652aedf4914b32576982fa3d7abb3c3a907915d960398180aec70d2c04381a884df0eac922881304de2062bafc06b01295d2e30a81d0a4e349c41e45747a4e249a2ae1c3b301b6570ab9ac5e52e695d0624a94b8ae6b05242c98516ae530eec92a57258be6128ab91c7d30f960682b57c1492b1d5a961a581a6ab4718540be81d0aacb1a7c39c54efaee64e6e3d288e0a26b08c489a528b85623d7cbbf8320a4f717342df8534a21b1f3c1d9924b0e2d43eebbb8e7520d6089c84d4eb182c2068a6b5c5b310d6144a3e0d28b078d047e3e0811e8fd753bc0d446c38bca49ea0e3c6c3049235acad181c7222a0ef41aa46c7af220104bb146c3ab465a7c6b58329038e0e6c75886c328d2) (ReplayFast.packedGroup 6 0x171c1f481db0cf216fc3b085d107064d346d999730e8236c2ab2c74d1b614d8e3af95649c431a7c2b087369c0719e41f487610ba20e0c2e385bf03b64d8c32e8e031c424d343a38e36b2f71d048765363a6c6116435653638ec217441c185c70b7e37e470a934d26c565263b09948b2e71d7c3ae9972b2f301dc07d45698d5a15a4a1a5977adea38eacbac6830ebe1d743d587b1268a228c9c586ad0e5a197471b997385c261e2cb8cdab1b8a1d841c083770516348436e8fc70d3637f2cb7c76107020ddc34d94e105161b72cb6d94300b6371434d8e271c1e0454a01596b889a37e2c0ec7610ebe0facc0e59698ebe1d7438c59678e9e3852cb2c6790ebe1d74caf59638ea61cec2b28dfab28f1d743a099471bbe149cc4d4111805a044404758f3b1e65322cb0c49b07ed657e2938718b2bb1ca45d9498b8e52262acadce170e923752cacc56329d5655ecab843f08963792cabcdf9087237a2711ce231bad655633b8718b2a712dc5d759518e624e2aca7c7491c0965366d280691bf1652e315873eb2931a6c36e59478e921d1c6eb59458c7a1cdaca1c7610ebe076c1f486790cad650613286dc9b5365046cf8da91ba165061f587610ba21d7c1c185c70b7e076cca0934d0cae1a6cca187491be9650ea2187491c69650633b99410d061d3c6d85941913664fe3a78e2eb27b1d4c3a38de09c471d24711593bb276419c6ea87531c164f3c70a593b9b3e36c43a993cf1b4d233e13588ceb27335946b4943b1a25347e6d38dc12876347ab10c4950cca588427359378d1e085445e92652c6d646e1cc991a80c30184110826903fd629603798a4b26b19d4929593380ce153420f5931886a1254332841b00020fda458ce730ce622c4a548e7091631b7c741826b0ce63a0473d88b11cf23a1634a86b291631ad4344806909661b5c45888b71152210c20d8435087a39dc73e93012992123c29386c50cc63a120ffc68303fd64bebd48233044e413a091c04302455e0630783b326561b543f19780b25b0524bcb86c2b2270ea42ee9912b2570e9c3019326b253184c1dd81ccb24f00ec33581e8afc70b84bf1562580da50c29e1c02d043e4f0aafbc0312c4950d602d821f011d4e2e347938a9073126c01c8839286950aea1595f728716496829906b043239d2b73d6e72475648e2f68532ac9b1804b2657d380325f4ac90c3990edd647e2cc8620b23b059c1d695cab2371e1c3b852538bda167492959198bd618649659268b22f221c3e89647322b02dc25353779c8e4ddc0df539d85524e72c89c38d2cba442c443888f24a220bcb9e8745078d230e461973c82bf0e643c2815eb2231a54214590f8c424c8cc1558118712604292fc0e324bd64362fe85830c395666aa0870b2b31642e1c781b4b21301d4af945558e521552c83c3b3221526b62f489aca7a3018c9e84831844220c2c25c601309554de1d995369bc700ec6f155e7871e579ac82c03120b1407e039901eaa975edcaa54635886a18d2889c1612225098e0398262b207100c7b58028b2030ebc5d458f9871663e287fd3432bf25bfc12a915319a208e46bf4e919d2243fac7fc3a907662ce298ec601263a1872c57c563315d63f61bb85d49d933b242258ef285d70bac93382e8b1f70e2c1d498f98f8206da898cead043244c2c68c67131a163de2949724b1eb19d420858f38a4e0bb2c48c0d7312163c61d39652ae07035cb8158af80f610ba954ca5114964aa451257d98d46195abc1c6030f9e1f4492588870382043430f431b863615b235dd7d9315e5e0c721425384a61aeab56d6ad081563be2e585bd0a6d63b61ce8774b13f627c470564dac9a187ac75c6012b2163a67879089093641fac73c60107524c9ac72cd751ace638e08a8cceb1c3126c78b41398272055ac6fc21504563a7ac65c1db31955bde1cd825b2dee097ac6ec29724c1636e74591531b8a33741138d9cad4f0ea498f4dd99bb25a9abd7d7af272d02be0578384ad9b0de415896ccb1b3126c4dd58d7abb628aa7b5c4f51ed55bfe7399087044e41a28ebc45323ad59e60d596789bb35bfc11a82391bb163561f786530c961ce42b658d3aaaa221a3d3c7a72c456346026840eb19f02dcc66c38b036d632e0ef825ab19317742ec8a12aecf0e34bb358c7a992129ac62c58d1519630e338840eb18316342c28c7ab17f4b2c3b3513ba06e470417e913aad5b014cb5658bd8b06162c59542d787360b5ab5ac5db0bb22772b27c39d2bba1dd2899c3730399442e300964e9c7738ecb5a50ffa21644cc10c8eae9d2343fc75082151d2143fe115821f21fd62c616f98b0b1770ec4ae542138d424e8c10958b988ce04a2c5bc0cd005162c698098b09ed70acc7b558b5843e419ac59c185027d62c6170853aadab0b7cb6a58afafb204240868e7a8a4717742ed8aa482a7054c04a451b8a46146ac56c39b05d962ae84290c920e2435c7a88831215562a68fa9213088e3b92a95c39b2a552af615982f086730ce41a383351579629e03898a5808a0262beccf472fb2420aae5c6032b9606fab46c3a7249d454e16c968ca25344a48a9821b04663a828a9ce91044e43fa894d1291de608648a956ad8736013402896ac9c7738ec78b810f1cf538ee08981151c755ad684196b51ce5628e03980751ebd5b5698082e10a714a7694e96d50709))) (q (ReplayFast.packedGroup 6 0x228433b853b115a1a0466596df1c29332e89292c1285122b67078e29092a14345be48a191361994257803d04061d7c3ae88ad0d021ab4a3a889f09fe14349689125114122b644d8665095e00f46ab841304061d841c0875f06de383c24a8b7112620fdc23b8833106e22aca078e27270a097ccb890631b55226e44d8e1091431c6470a489b91360bec2578141113649ec20982031c5e14345ba8475199611ca44dc4af113622846a48e2f0cd214347128ccb11593526257889b11421a0410196df1c5d22863af875d32a9226e25781411aae080c2df85cd0a76226c450859f0b3a2dc45bc84cb16e5228610188a11a921ca45bb85a31722132c5c24d498e522dfa450ce25223243b244dc4ff0d0251d2257cd77113653542e685bf095e14cc27f8d5704061d7c6a48d4b114212545b883f50b3e4b445bf889f0e5250a47158d5da8b21b8a450d4d51a92352c27f82030ec235746da863d1c4a371ca4f889f113a22849689345100a0fe41fa800128a2517c71684cd28661b726aed4d51c5e35246ed874f1c49352e32f86691c51352627f94d5082635246a588ad0cd238ba6a5d4c10ce6080c2e3837706fa1734238949528624cbc2bb806b06422ddc0e88b591ec61cc46ae48ad840633d46e3805d00664fd408a88ac9a9319cc10187610ebe076c6a1c49516e224c469fc6af0cad2d6e3ae8b750e0a2dea257c4af1aed2d3601c9960895f226ca6a84af092a2d345ad8ccb8ce6080c3b0875f03b638bc6e38ccb0cae1a5c3488dad1a6b419c7164ccb925e24cc23885071c392d6e33994d504061d843af875d03b638bc67a8dc70cd201740198115011e1eb496883f926d638b434886570e0a24e25a6c49529be53546ed993f1c4912be44d8d5716fa537c6ab875d17061c1444d8d570eba2e0c2f1820329aa2d347148e2f0cbe1a04356889f113a4b449a291253262000425884af083a13aca49927e969b377c49887610ebe0ddc1be81db0ce6195c34b8693063e36c471b82f916b5226e6ab8d3f19fe226c5a68b7d0eba2e0ccb9935c913734fc67f8d57040616fc2e684ff0a7649ec66599731a86226c69c4cff892a3512665cb710b3e2dfc88c87291a95226e340865f0406351469a84951eba226a5a6cd571a7e2d343af875d0e3234fc20982030ec21d7c1b7875d06fa076c6a482ed1bd607bc00a80450096195c665847719fe52dc3488d46969b0dbc2df875d06fa173433b978b1a8a352429d849516fa2e0c3858b4c9c0b33d411c8dc6897312e44254dfb8ebe1a84b014deb96f62dd43858b4a85f719dc17d4db5809e52fa6d9cd3529aa372a17dc75f0eba535417d4d559b6a087c6e742fba4f61c62101c43305f6355498082031b66110421d8de89b6733ac21a8ce284070bec2198d552602080c673996b1bc935566aa82fb04060e041b785c706ee355cca186970d220a54aa1828d2dea03f46b9838106ee0a346d98ceb19ee337466c8cc704d6651a6d9c4411aed355e2e885bf094535566bf820305f64d8467584471bf10bee101804505f66004bf68d5532ae37f26aac2fb2fda0114c00820332ae38ca17dd47b00d6080c036806f003a10cc3b083810ebe0ddc1be81db051665b4cab82fb1bf234746d18d571b7637f41348673265e195c1938e050d220bf4ca98e0085f751eccc58103040665b4cab8deb00da01bc035801d08661d843af85c70b7e17340ed8e330ce6195c6d98d5531620bea6aac63d265e4cf217dc63d32ae0ddc1c0828b0b8e0744219837d0b9a0c746fd84351bda35546dc932f0d2215dc17d598b88660272cb6c433260265366d9809cb28f12d40868a5a9b670e041b7954285f70bec68a8d19328e34a217dd94d1b3e36cc6d7854d05f609b45d9594da7e2377471a9947843a1534889547b808a10cc04d4e339bda10d47074dfb9c1e36fc6ea8da5329a1a4410e94031c2537ae6f58e331bf610d47054e33889210dc6fc4deb9bca37a421e8dea852b0e041b7825e840710cc10182951be70114038809a8407080ccc68df31bda3886cc681db0cf25f646d58dc5043e65b26f9c20308b2116c6f999431c421d243a0994732e63852710c5c707d6076c2df87610ba20e0c33c934d1c2d37ce3af8deb199a38846fa4ccd8e921d046e899731be522e61f587610ba20e0c2e385bf03b637c433c94c9269a149c71a87411c650a560ed820319c619e42e383eb0b7e1d842e88383269a33eccc68cf319d610cca64845519de149c139c74119f1080e1f58761070217443af83830b8e0ddc2df837d03b60f84cc7865f08a651ecbec934d0cae19f434d998b00aa01ec03b8071084e33341938295198e336467d8cf705fa09cc0ea8bb3175e080c366872f1171662ecc784530866112ca7b8ceab2df33dc66c838106ee0a3466e8221331551eecc7844f08a610cc33b863d0cbe0f84179947b00aa01ec03e8071199a33646778cf519f2331c341996f19ee1ad413987f932fe33ea3fcc1d50dd60bf431d87f90405663e6bf998d83b619ccc0e598b84d62cdaca7c6a11ba6653c6fe598980664492becc7610ebe0facbec5987b27e376acc2cdd11bda1d3c6f9470191521c0436059838daa2f0241ec83d083166063af943eaacb55946d399731b6265fc3a08db2b2ff1d7c710556587d61d842e883830b8e16fc0ed87471b664d3433b9564b2fb) (q (ReplayFast.packedGroup 6 0x171cb5095e28547054cca1805307d2171c0ed86a3054601d431b95e285f7054c14a85d10b7e12a406480cf3286014c1f485c70b9a076c22f82fb095e15a435080750aee18deaf280f88ad30e042e38377051a03ec9a380fc895f1a642bb95e500e64e5217dc75d02a619e43af829507f61c6422f846b0ba216fc25480c90102650cbf6805304060dbc2e3837706fa173415182fb0d3215dc99882ed21fe35cc6b28d691f8e344a17dc6a50aca40b46bf8d851aca35a432d88b48547054cca1867907d21d841c0875f0b8e0ddc2e693850d420a442bb8079261205dc1054295a602167ca6641538c6e66346bf81db0c6e12bcbec86772946099429e82fb331a054c04082951aae080c3ae8569092a0a8c6e588ad1bb20c549b348ad96e21d0423e997f1b990a8ecc48837100a12540198239022a0a8c5c1962111371664c89456983b618dc25797d90cee6634cc28637095e14f418a889a895f0bec31b998d02a60a5410184af0cb615a46dc8da100b618e445a8265329237c22b4c29505f6080c0a98637331a12bccc492d1113e587c6ce82392aca36a2257cded1b8a36ac0198665092a045425783f68a0f12dc5e742fb8c6e66340a98295040637bc71280330cbe0bec6d68dc7044f089c34181150ad10bee0ed875f0ec218dc1f585071c5a1a6c32b86771c5e054c6f78033331a389414a82032946417c13282fb1b8e348c08a8057011e1ebc40282a30e820f0c876944f330d141e31b998d1c4a076c2838dad2fb219dc717874d1c3a01f435192e30ac265ea283cdef0c6e6634712865f02a6080c02d88b51b8d0bee6e38637331a054c11c8e2482a70a546ab815304061d841c0875f06de076c17d8673331a37946738dff04be12544568e011996252c28348ad8dbe381a17dc2fb0c6d141e25b8d1c85f7141c4568cf516fa0bec70e8cc78e9a38ba5bec04516f922b67128507915a35fc6b780450a0e2df60388ce28a0f331c28381db2fb219dc6c3450783b6331cbec86770b9a16fc2998295092a355c0388b7d0a0e35ea5bec6a316fa4b8c675874d1b8208dc6eb4ceb8b8e17349679616998f0a5424a804507d6355c10187610ebe076c371869b0cae19dc6638db119d61d346d34ceb9b6201c42df85cd08ce50c4699853b292d331e0388cc70442372c3a68dc119c7119c04d4cc78d061a6c32d87610d5a227c9689125000265040ff48adae120fac3b0875f03b633cc67b869b0cae19dc67c87410e9a33eccbf8cee8c73089c02d81fe8c6f054c6b944af906a50d214ac1531bf26634707829502a637e4cc68e0f07d61d842e883830b8e16fc0ed8677269a65cccad42959c2a1d043a68e1732fe382a0a9cd77115a12bc6ab82030ec21d7c0ed8153052a19cc3488657002a0e041b786df04be331c24a8dcf0c7234ac82f8d550c6e33f2663c6df1c610a564568295092a38944568295092a12bc6e38e05046e08846ed8dad28c20f6c87687411c5d0a5614a8153115a12bc1018cc71c4a371468686391a42417c6d5821f19d633ca31cc665096a0434270885d10b622a49689345326218e43624cc782a60a5445684af1aae080c3ae865f19c6331c25a88a1194e20fc42092d110be366c1fa84e1007a04343828db2998f2d6c68b8239046e331c68c946107b634a43a08d2699c712bc82f8ce319fe367411c8ceb19b133fe257822704423374675c06b1a35338e68282211a05333634e86dc852b02dc14a4b5b9a42345c1108d1482a7054c7168153115a12bc1018665092a2d6c67b803307ee20cc9a28ccd1b9208d410f8ddd1b5e53049f68d470316356a666ccf71c4e1a0411d82272c0a37746d787291bf638d25adc8ad092a054c6ab86e304061d841c0875f06de076c3398ccb096a349412f894b808a18de090939682a7355c45686e309661a1c101876107021d7c1bb81db0ce62d6c32b938f13b212544a5820f04ca0a440a984170a7e1ca4cc090ec82a7125400a81ef04061d7c3ae883f10824b44a1b86d70c6e054c71794d50e324ad467f4153892a125c687875d140e080c7b4870519fe4fd44fa8cf50242054a4a5cdc707020ddc6d6828d04d6252a5adc4b30d2e19cc101876107021d7c1bb81db0d5e332c24a8dad1b8e0a341358bc6915b37bc6f48ceb1be212cc6758df10d0e2d6c4568ded0ce637a46ab82030ec21d7c0ed8ccb199a126445b8d091086106c02a805d19c6346e090987e99d72d6c1c0836f04be22b46f6867303b61d7c3b086910cae00540f7905f1b4212bc6ab83811b72087c67181212ded33364568ded0ce6355c10187610ebe076c6658db9199a19f434886971be2368435a93f8999b1d843af875d0cae4e3c50386bd1bee1b7c6f886870dae099413595f31b41332e64389d91a7d2d6e4568ded1bd2080c68d84b5199621045ad8db89997018c3af841b083219f4345853f0e6e37d25add437287237c436f8df6915b12bc6dc8237047208846e88ce31b4201bc9fb889a9143018c25a945e895f12bc6b7489b999a37d2445d34524c665449f744af9aae080c3b0875f03b6226c45086731a862284339889b0cca12bc01e81410406076c456996909fe49ec1fc9973106637549a2819719d6011423893cb265e35644458e16915b05043b0875f0b7e173429d8e1516b614344998d3e9143226c257803d0282355c10185bf0b9a) (ReplayFast.packedGroup 6 0x222e864874721a5201629a95690a6d12be11684ae8f5f1a74371465d8cba432c22190b88cbb115421e90bc8c6f17b431544af85f608c48af42fba36608a48bf42a58cc208b4a4f4295807e0fe2139c5f13235080e02981532c5657aa0a9c20304e6382c0a999432fda0a946ea82e11c2a1d343a18294854b1d2c3a982959c2e1a4c7074203840609cc14a8e0e8407080c0a997ed06de0df423593e931e50a5610182731baa659ccb28152840709cc0a999432fda0b8410186a126ca054cca182030d2e09cc707420384e6054cca1820307020dbc1bb8dbf1b4a0a54707869108d6384c146930104d6550c59d86e52782087c4584295852a09cc0a98e172fda0b843a08e14852b054cbf682e102a6650c34c86930d3e09cc1018dbf1bf238546d28e0f1c261974b04427382a6014c139829508da4c0404d809d00d60a8e0678126852b0a8c0a99943052a0bec35082a505f612bc39d815332860bec34c82a30d4e5fb437392410c6d12be0a9994305f61a8434c869f052a0a8c13982030b8e17342b78735095e36dc6cf8dd320ce3772257c7530e9e658c6e0993b1c3d0e0e1c9928d2a990a961528d9d044a36da17dc2a3052a64f41518e23052b0a5413981530cf216fc2e683db05f50be62319482852b054c33c827326aa0a5470e81530cf20a8c14a875f0eba1c6466342a5844208dc6cf42a384e6054c151846f1afd0a8e0a99301329a09ce14a815304e60a941518e211bfd0a8e13982951bfe076c0a986792fb20be4cbe815332861a6cbf682a503b619e4bec86a705461ebc2e383e90b7e1d842e88383269a0be41708273052a19f41f8820300b612bc04787b11146380c356845f0cba22e4a018dca85f309cc0a999430cf20fa43b085d10706171c1bb85bf06fa076c4028ce719be6634bec934d0d3633cc66c831f19f60be4cb7480584e6054cca188050d2e1a8cca748058f5e09cc0a99943100a38846fe8dbb1ba6368c348823500b6500c70048058f5e09cc14a86a71bb2054cca18dff1b8e36b434d805b280638b2139c153328609cc3b083e90ebe19e49c28568854b0a5467a4273852a371c1018153328609cc4028295054a1a4471242a5854a0a54101821f1a6920161c0837719ba33646798691051a33dc259826b0d5e2f1a139c20304e6201466e8cd919ee088483348058d4e054c14a97ed04060a8c1528d351b8d1ebe14a81151b8d0a9614a8dac84e70a541398dad02a65fb435382a332861a6414a84af1ad2080c08a82a5286912be0a98679005e43b46a287491b6a376a152c15332861a6410187ab0f5e498c9a2880527de4e2c15283350e5a65d46f0427382a6650c34c97ed19f61d2466f82e104e50a560a99943052a2a5444684af19ce054c1019943052a2a544468cf30cb6337433e84131296336445682210d321ab467d888b1139252e54a81530cf20fa43b0875f270a1b8a446ca9502a60e041b7825f3286080c6658ce30d3a2df44468d1d1bfa36ec6d1865b00c12236671815307020dbc12f8b7d32861a6434e8a950cfa080c4a584b51a2a34a46908b5b00d2196c356888d113a3444931934528aa4f9468f494b82a6650c67186990d3a0e041b7825f19962a54bf6805307d2080c2e383770eba0df42e681db16fa1ba44a580cf018a4c04a66925508da0244c8187210ada06143c5834d063d252e994837707020a2c2e3837d0b9a07442bb8327129611b46758b5d19de651c086826914662aa40b78d5099df345468882fd1a512d765d78b5d053229f2675c37706fa0c9c6e08d9d1b9a354c2a082fd189d338e54a86e296fb054c0298b7c9997054c23198a71707033c9804b7d80d6048404a4a9582a60e041b7825f052a650c33e8203331a1a4434b88ad08de40ac067809c9297324461d977b162122b66738cdd19ee336435a84b304d64fec9c646378b8e16fcca54295852a054cca1863702a60e041b7825f3286080c2e385cd115a1a4434986970d5e15b498080cf12962a546488729022a37324a5c38106ee0a344a58b7d096636ec10f8da296fb372410f8dae9297291459d81150daa3722456c15307020dbc12f80b70102650cbf682030eba11ec37193010d3a1a6436d80cf115a0a8c5b98b3b16f617ac1c981b7116b4e6ca9b48ad8b8e17342b6808108f6386c6e28dfd1c5604542a08a988d4b016c10f940285f736d429b42a381020e041c183771bb208e4c6d429582a6650c352869d05f611ac33e82030ba2171c1bb85bf0db60a542d194cd0952033cb7a80fd054637146d5821f32e10a8e32d82a32c3e1ab411c8d9c854722749319938852b054c17d82952792054cca186a50d3a0bec2358203299a14a415146a582a60bec23586e285f7054cca182fb0c6f6634257c69b0dc50bee0a9994304060bec25785698d2e1b8a257cd851ae63594c5a8d6885f7054ca6485d1260263dcca182030d221a74151cd7f1aca34bc6b4865b005e089a14ac08102a6650cbf6805307d2080c2e8836f0b8e0ddc2df837d0b9a076c14a84a9019e032417d94c931ee149c176863705461a4434e84af0d7643fc52242a382a60a542e885bf0952032417d94c90a4e63dc92980cf0102650c15186930dc50a8e0a9994304060e041bb82a3051a15a46c286bb1ad2344c1368a588c6f054cca197ed084e158c7b593088ad315a421380fa8ad3))))) (q (q (q (ReplayFast.packedGroup 6 0x274a677c6110add33ae1d6987499cf0eeca6d4b7d87724d7a520c00b1445079633381e4942f17c430886289407184c2ea49cf8d1664ca4b1d0ab217610ec73e49338016281a498c3c124a9244630989bd122212d4473c4b3249114b61f583e911ce24c4296963b1ae210d40b5493187d635cc21c892f1afd14b629683ed07de197431286270ba919761f5892f0cb914b647383eb218e14b421b816b21c1239e49983eb07d235bc85b90a71ada10f467190aa80170fa447390a90016239c4978931129310e4865493191ce0fac85c492f8866192c32186b291cf002c219864b0c861acc334c3eb07d219a4853843f215919a621a844b217914b61f583e9216e10d486344e189c23b1421e8ec689c3112421b8ed68963259495540a583ae07644044085a48a54da005c085014a002c506894909c21d8cac78a0d0c86194c286871921a10f7e281884a80171384005816b9aea35dc67190d480170214013801500160fac1f4815708e6252427090c907d63eec85c819b031e425c80893ed219a41bc33280690d1e1624a489424810b002c0b585a3010907ee1e081cc82d702940b58027003a005401181fb0b7e17042f989e512920f7c46d80a52a12263c258852d12a912c6a9b8a0283f702940b5800b03f612c446d859f2a12285c4c7982d0e5225e4ac89241136114b62f5866911a61e94a9a852c8cd34aec296c81f12f112c61f483ef125d05ae0b580a50016167c2d184b082d70294042816b09632df450b416b8bf605acb6b892282d757a41f5817d31a90296270991f02d602941f4991682d725240b5888707bf1f449289647093655320b5c4e1323d0296270991f1292138400583e9110a221c44488530fa249444b187cb1c8e591c934954d13ba00f44588669096220cc41b85790b3e22ac3dc89e10bfa05ac4ec80c301460294a0784c282d7391c0a1964711ce0f7c05c878d0a5a05acb52893092cb02fca7c494989c224ce1f490a88a73192c329873689c3002c270853912665abc5204933926614e44b289ce8a7324cc29c83e912ca25245068d6f216e35b4671c6270c4a4a0a4a4c539126625242d185f911b6280c50b864b07d6194c1f487370e5221f425991d296fb181450149658ec6190c32984ff0e3225924e4c7d310da14424b2c3e90e0a42ca4a4c5a10b3e5abc50649338a7215e42f58949099617e444389330b3e5abc4fa49498a7217ac4a488872d5e2df24a4c5390bd60fa43e892512c8e02dc253952316fa221492295e712ca0fa43e89647016e494425385392a4627742cf89e1016e5dcca3989488a8f0e541ec44e1801614e44a396af1482273c2f58b7d110a221c928954d24d219a41f487d12c8e02dc25388b1106e22ac4ee859f1392278466f8e4710be1ee401e88890f421f2c270940f07d21f44b2380b7094e579c4b288530a7215e42f583eb0186028c052970f098e212c19485470a9262340d386a7010211da66fc4d313b12df62bc861d126617fc2cf89f4948314e42d18ccb13b9273e5068b7d13d124ce4e4861c8a7314e43188539010a273c41383930f125abc49989a50eb70ea41e34755868e63e229cc3e907d611cc52089cf11821f243538475010224d4b578a0d069614e40a08e47033e06a43ec81610b12235450b92692bd21bf42dc97de8a730fac1f483ef0a7214d437e85b90eaa1d6c39185890ada285a665c5ef2bbd331e24c90ae939f0fa44e74a4187d218044e18887139f1f4492884b10bf2591c93480b7094e1c144ee4933869624ca4e4c5ff0bfa27f24e1c5eb111b166430e45f98726142e3e892512e9e591a258c7d124a259fc723400b911a273c00585eb0bf2270c258850b110e332c30f8b7d1376132c4de492f925e14ca4a3c497092a353a258c00b07d60fa485590bb0962221c3e8925103f6591caa685f331b112c644689cf0bd6188430e84b1137917e644689cf001617ac3b183e909fe251c8558d7b1af2258c443861d0bf6338c2fc928292c71f449288e470a1a49a24a3c88d0b16273a446c00b010a270c382800b010a270c3b186430ca60fa493488d30f4a391c38c888d21b902161f483ef0bda0214497c53511cb1bf40a096f8810b0fa41f7992280170e4c00a83e9004615e466389bb0016021447780d3017e4b743e887d9110e2354b2c954d139e239431386251a0e340494148e587d23ca424a8f2c810b002c04289c30a7e1d8c32586430ca61c6439b87050e5243d2042c085001617b40fd88db2ee25dcc4889507128d07ee1f483ef0fa24944723926902821bf429d4085801614fc2d4400b8af2331c4dd8cdf11ca17ac1ef8027003a00541f480231392339c4e7861d110e1f449288e472c8e49a4aa68035016e124c05d849b0d7e1af440e85050dda04c44068867001654d44b19473125e290404d808503f63a6a66fcceb1392339c66f4ceb8c0a26f2673c59d2d5e270a663ccc719c7577c2f78cdf939e332e2ff89bc998f17ac1f495df0bde273cc8b861c96fb0fb41f497248a1749443e883e924d2391c37e81410a1614e44e14b5d88ae11148e64b5b80825b22186c30d28b52d360a48b4e967701bca184a9580ae042c22c808e92970174018937888f311e41de95f29173125ca4c48b18cca2d3232ec65d21ae432421f90ba915b22b48078545218922b62a185412035223628585092165) (q (ReplayFast.packedGroup 6 0x192c3298737131643e267cc1a107d642e47a68cf3896e4302509c4b509663d5a4f6c471013527860d0864b0ca618bc30886130e6e28724eec64b0ca61cdc1cb955907b20edc4ee44a5819e12924eec98b003a192c9778023020206841f59235242241347cf93f122b1245682c98df226124163098305877e07320d0c3050342332c1074651845608541168ea2860b068410783050f12194432595590db90c160d0820f0a720fac013801d060a24142f585e513da2774501859d0b46060c48a89e1137605a44ec8415201d24162f48305860a068410795611a5d0c160d0820f0a7205ac48283049357054c12c49058342083c4d58a130a5a33e44824a138342083c4d585390b465aac21981a102060fa485b8fc5007a588487749ab8342083c29c857907d60fa43c186df0a5a002c4e9838b0b4611dc1a48d0901021faa488c7830a5a33ca482c62f07d614b448890c68a1b143487b48fb801627b2477d12f04364582182c1a1041e0c14475c38b0a72002c296890511de280c2d088eb2dc623ea182c8f100160c124cec0bf11e30ea41a498f8860b068410780bf2ac227b20d0c6cb0342177cb5386cb1426068418289ab11e2177c4ce8601263e187c1ac8d5291e323c46bc88ec9357194432586dd060a068450997d700460054069800b1ac10c1636581a1142626ac69596a7060a1944325931f076a24a436e8d7701e2355409449ab83421b2c2ef89ab2d4e0c124d5c78503424352182ca130bbe068430086cb263e187c1da83b313560c14486894511e703c4ad141a1942623cc6c286cb0c96194436e83c101e2361c2cc94db0c02185c32183eb004e007432983e907de35a40e481290b7205840c380811b36256cbeb982f248234ac36f871b0c3a11cc44485a50f9614ec0a081a09b370ea498e85db2c9627826c3cd8713b213544de4d878996133c4dd4d8594261b2c2cc8cdf076a177c98e4cdf9232132c48a48f39426337c47884cb11e5337e50984d919bd26ae1d483af12f90c163658885110e4914429877f0ef20ea44ce89ab1342120418284be9aff0e546914d7b8c02599a6bcc5db2d4d35ce1d7931e9adf25acaf34a13926a35bc36583ed07d218042ef931f0c3e0d6444387d1036e06d405b84a50be6284a6b7c3e9126a51c468a493181e224c26b4c0f124a934560058d149acb125c24a8f1a9a872454ae6899c93fb27f44fa891913420d240b48d429ac30fa46ac89ec9aab0e5c6ba8d549ab70e941e44d59a1526384866498b8e56262a6abc15304b535565be821128d5354eb3d88869aa305247fd4d4b82a60e041b7825a9a934f749c54d47832e3eaa6a2ca1324752526c78924d1a1519a633483eb07d242a44a490b89a870e2cc964d3f8bbe0e2cc954d39801624123f5c6c302921faa69bc16913f934d699183c69a53132c30f44af8b3234a217dc4af05f524f6af3893c9a6754c44434d2f801626da695c5dd0bb627b2694c61b1a434b34af34d17a5761664aa24d15940e134c4824d0f8be614ea520c317013d24a6005892892b7256c4ce4a2382a64dfa4bcc70924fd083e4bc820f2fb526c61cf92d292f3345410789b1071600540138023003a290449a89e50bd225560da87d1104e1d6a49ac5f72bbd21bebfb886f0a2516462c8808d0351248eb45937291ff1c8ca59420f91fe009c00a8155124623fc4bc8d150c96190c00e8015126a07bc1078955141a3f647e682151f91283632186530e361c7c4f4c5f5131f1e14ada495587d20fbc37e87070e12288c6908a0c9247248c47f89791a2a190c01380150ca62554511871b0e0e05548004955aa7a248e321801511fe07bc4bc838f1a2a1e1451185eb251e234c3d281b9016e4d6a47fc9351a52009c00a88ff02ae27a41a6898f124625540f9864b003a500468a8fb09247009c00e83b9124603c40e48ce7030d248e325801d2802263c50685931a2a009c491818102ce3e8c7d28fab0442087c2d58fad08e2393a4f4c34b072a3454325801d13d2263ca008fcb03e64e444aa49e99a2a34dc1f48fdb1a720e54321865305620edc687944b2dda0ba412a8d171e163f7c24d89e89a53002c5118d278f0a21fa47fc1c711fd346e1d48d1a9a470d346b04d159a2a051c4bc4d15828234546918a409a4b0e546874d2387d20fbc38a8d218bea14ea68fc43b1cfd347673a90930876425268dc389305260aa68cd2a52cc9345e1f683e9019e4b1a688c38d2511343e158834d05d9341e1c6974892d74b34310450d9a1e009c00a81571f8a15e4286476f873e1dba286cd070be234542fb8d1307d2344431091e3110e14343e895e712d60e743b74d1582922832688c4cb1a21344e0a489dc9a2305244fa4d0f87d2343c85b4a13801605245094d0f804e00540ab800b142614347e24d0d87664c72684c00b1425341e6c78d8d25053416c1c88530f9d340ebbc99249a03136430f4cff876e60ba67ed31b0c31256e26589a08a7318c43c487830a72175c0058a07127226dc1d48347071663e41e380b7104a33f4922953712b519761a398dc8a7318c43c1865d0dbe18ac9cc86110a7228760058a071252287439490d321e212dca9d4cfd8c86005412e947303dd280e2f8875d07da0fbc5014cfb8c2215b267cc5f119e5280e0d58a028cbb18c43c196b10cb933dea9b92a72c91197632e8cf38016) (ReplayFast.packedGroup 6 0x8ac66c493582a636746cb821919b924ceadf9549181d0f3626983cc925f0e9c1c585df036e1f44bc1970492530cf44a4491989e216742994911829206ca486c00b077a0924158881f2e0206bcaf897dd0052628cc0648fb80a651cc9ba48f7845a533a476c00b018e62da475d00b1cea062c7da41238246055241cc34306922d223dbc147169914e6c6085388ee3002cb1995f08007508c001936c8eb700449e2466998de305468d8cac8a7331f42c08c808a1b5bfc2868e7f043e41ca286c239044239c225cd537248e4caa1f7c33f004d083e1c4990e837b160c88541a1868e05ae14e83ca81f3177cb2e8885248a564a011c38b2e91007615894ec802b181c27585d90c32221492288710ef212e42a7400b802a083c29c816b07de005410785390af20684494801d0046002c2d185a10a1a280c07c81bc8a1b24cc2668ccb11f50fbe00a820f034224a447588ec8017005410783ef001655844e943e9a19e33e485c4015802a166428688870fa219a449495e707d25f344b046699252166400583e9136d14362ef965c87db16641f4c349004f177c28640158bbe06842cc80150716597444387d11a8a009c36188f6804f0e2c0db80b7036a0fb41f492dd258e344a00ac5990c2e009c00a8157125206844d288ed029234b47de85a51252002c4db875d0bbe1804aed861d2cce25f444289612bb2207c925890d0e2e2512329c0f107824ba2325c3b30daa4c7231ac3c12a0114b630a893086f7026c09541a1834224a41bd820f07de26642cc83493226274c49a89bb0bb61436b2e888f105e0faa1f7c92f0cd10fae1c5875a86f7068448881a10a7214b40b58d2b137906f650989fc834306f41bd853908e206843738d390a710dee0de820f12520dec3c5893507d611c40d086e287d710cc1f781a107d60fa42cc90db215642ec86c84b3092a27621f7c1a107d60fa486790b92152420c866866510723c5c090942b1e9d0dee107892903420fac013801521e6431c86a84b313421664b42991306ae281c43f815730ee27d20dec1bd12520dec1078d150866040c32583eb003a194c1f480230e6e1dc439c853f2bb214341f7873f0f1624d423a85790b3e04a4b5a80d50202350c40f8d811ada12546ba43ef83420fac1f490f3216e431c744868700660174b0288450f660d2c04741bd87d60fa40de90b7218e3a24019805d034243cc08190d5096618d424a90ee837b34541bd83ef0ee21434494820f07d600741f480230f1624d423a86010af204ac09497cd016e03542d296b52bb21874080888528fe492c0b081bd11e224323b8c10303420fac1f49093212a39d484f803300ba425c259909d092a18d2286c92906920d0c4b043ef87de10cc081864b003a50043b843ef92520dec1078d150c960fac013801d002a0fbc2868181030e18542b6859f28021edc3c581570bbe24d409580b71232260673d895ba12e065c7dd4919925223c44ad47b7a1aa34ac83d89808a1b0dec68a87b70a1a4074744819121491ede73d90110c87064484b450d87d20fac23a8579041e24a41f781290f16262c06a89350b3e15dcb5a895b0c2a573466f437b9a2a192c013801d002a194c29c85a30b4214343ae8a0303061cdc3218ce306f60dd40ab89188c87143468a86428ee306841f590c521e2434c25987b68c8717c431785c90c96194c29c85a10e6e009c00e8a0303061d741f583e908ee168c00a8157143a1dc4c45864313160c8c15893d305d1287632586530e6e0da41b389198642262c321ce872146065c7e1450d8a7216842d186430ca61c6450e850d0c26246269bc5bf0b8e18ba50eca1d0a71345649483eb07d20d5c1aa84751a2a04a469b8d398b421e0c50eca1d0356352c6714a1d8c96194c39b81a1143934de494801d00461e2cbe685a52bb2040412483bd222934561f483eb08ea24a40818d150b42083c85b90c71d124354019805d1a5618d46af89a10bb623c268ac92906ae0d541f483eb08ea345448cc027003a060c86a901d1a5634dc48c4d15abb2190c3298d15041e168c3098a030e32143268ac1a107d6185c2d290f3218e435443f84b3126534061c981b89273035449c49dd8b32641a477c3b711dd26562cc8d6e927b0ee495c4939a0ee5e62495c6011a0124a600e8929002a265404a924113ba083c6a98601127a177c69c861f110e494449580871cf524ae49c92bb125526566a989dd132a083a506ccfd2b1126562ef85992bb6002c4ca493d93ba3454107492993ba083c6a989290c0216642ef861d110a277410792452b12002c9208994925327741078d53004e00540aa8a0d127a1664494493d87d20fbc2eb853b319124a64ee820f0c02068430e8885110e49143e88d55125224cca9b893d01e24e826aac9dd041e180430e88870fa2221492281a1076a57d492c80d5274224f436a89329aa706843c286e491df0d34a5948c9876a594a10bc8c9042e08a411682152279085e4778217226934be98d95a08f6f0fac1f48e87218a423c85a907900661eda67cc4bd1e9d284e0d08a1319f134ae0d083eb218e12cc8794d099d5a08a475d48578cca20e23cfc3b30daa036c42b47698f3e1da24eec78913b927861c08d5693bb192c1f58027003a194c1f789e10b720e5cc1883d9076e1ce40c0857713b92786317861113c234241db95b29a13))) (q (ReplayFast.packedGroup 6 0x519a69fc6732ffd34d60a98d9299ab054c66a4a1f865e5fd250cd347250927e61de988293e307c488949b386e25b321b2c33b06c903fe19a80fe92af650ca6c490182a6454a16dc3b725b50ae615c86fa858f165410742c1a9aa0972133c4f50a69078669a861c83bf0e7caa140218f1260c200dc0cf04b9004e70d801b03be076cc65825d247e0e1c1cf80b705b6004c01089b280270b6c05b81e112ae0a6c1d28901019e004c70380b703ba076cb2387cf0fb2235493482c1058e2064133904e920324042f589e5867e63e24abc02112ad26463ae986292bf02fc6a740258bd654d200dc01b1c36077c0ed8e171366097491f80b712be00862f597fd2c8d006e1a481db12ce07840ef81db04ba48fc05b8a1f0bbe63ea009c0130036009401098f912f6177c4f2498787520e0a4c1d62304da49624b1c93912c525ee2f498f8820f0e2c1d386031a7e0f24083924e92eb0e2cc734967873e59ba4b1cf451eae09ac7a3492587165b9a48dc38f25b9226e1de83268cab17c49cc42db92be07844ba889b12f50786009802512c607842ce815705b6259c2ce8e050c8a195438c8fc085b7258c0f0859d0c8a195438c80250026055c4c841e192c6078416d946d0c8a004c012865503b6055cb75471b877e5da216dc2db12c6191400980250caa1c6c0aa92531c0a27e216dc1e112c60d2416d891b2f1e17b427883a90c220e2c1e38dc71049246e4b181e106920e6c16dc6450026009432a871b02aa25ec92981471c0a3f820f0c32912c6191400980250caa28641d4896313e20e2c19483c7104a260c391861103c213c4b348925130e0b6c16e925283c30e2c1e3882524961f0432281dd0026009432a81e103b6055c38c891b05e25f3c1b397531c45260e4b189f10652576475183a90f821cac4c14a0f82fa4f524f8c963141e0ea4194838b078e38bc41386fd0fa24944723814124a6548c1c583c7104a49144f8860b2b21283e4b183a9141d380e37e8e26941f0ca43e0946d141d286638d815524a628644b38a0f0bca25526e3d3992cd224925a6c4b51699286670189f992ce5be24c8c1e103b650ba4c3c3a9071607840ed85eb1c5e5b3c4aa496f8c2607324b1c9870caa193439b81dd12de0ca44b1832292df0ea44b78dc7143125be1d4838b03c2076c2f589911c5e255437e8707028250bc4b749918752371a4c3c3a9130e0fac412924513f1261e0ed83351322261c3948e0e93f355744c3950b13f13b162f793989d4717b42ce93989d174b2cc864e378b4218c271ac7d12bcd38ce2ee973c9c6362144124e2fae8e0f1a716c5992bb51f061c587c09c57588cbde92589387180c4e14e298bba1872713c14124a5388e6858825104e492c3e8933513064cb430689f09c43164cc964a1f92ea605450f4e1f8b1a35e24b3c149028e259a70ec5650b5138167028e038e0e380a328c6511d15386e1cb98ca9c2f0e7cc65496383ba006c01281e103065e240c344e189c2258a70ac5ef2a9d384ec9797a920e6086482e4e118dfa0b42707c6072b22622446d4e0b871e60f2703c97b067a26ca702c97b0e12283a701c70512cd38060ee906903b64144009801b043202547394dff8d2a51126fec72b150537ee6f697ac9bf328cc2658a309bef071c54d4df5838e293a6f8c2912f6e350a6f6c017001a034a6f5d7971c8d0eb61dd95b282df05bc197872d075a49aa6f4d619037d379615895969bc317a405f98f89bbf428c84c8747213537763098d689bb70e9c14d96e52e0537661e08f669a0b341496e44c58c0a134420a84c49b6336c43e74dd7874e0e2c46d88e111c61f443f1882f036e588c08283c8841308241474dd582d21614ae54dd3878203c40e44dd1a49a4caa6e7c0971ce91f6ebbf87db0799373627c81750ae1372e2c296589b930ea41a48dc7aaba371691e83ea9b830e34ab783c892ab0e2c4aa4dbf8a6e581c29941cf8c26073a6ddc6cb274136e6bcd81be9b6f0d241c689489b671f4492892789b63492c9954dafa4be4caa6d6c38b06921f063e086c29b570ea4885486f8bca053c437477382d21dca6d4c44d0221369e9f692cf08e5369618996969b4700c410c805b2c5e08026d0c031022a1104b054d9f843e4f5a6cec43f09ba4dbca2f4d9b8066113402d95fa9b2f02ac024800a852b00ec96892ff2c220a5202bc05727c1361e03b842a9b0b434c7ac810b1d0d35e62ec861c9ad317bc3174d61815a1232005c00b24ad355e005964e9aab002cb8e4d5380164a726a2c00b2f61350e00596da9a73002cb694d2b8016552a68ac00b2c65344e005964299f3002caf24ce38016574266fc00b2bb93376005957e84c7002c1314cd980164e4a388c00b0e21195e00586568053002c0144ccd889a5d02117c68300b608bc666833b04013336330822f00621fcc97f834303cd332e97d8b5d8c8e12325a6c43f279a228250eca1d1f2e12d49024a1d896612dc7c84a13821657b2503c04f27a51386270845116b9280e2ee8601221618741ac98be8ed31774300876893fb0104a4e49f5abb2169a4ecc7611999274e2f19598937b011c20549bb864a0c8410540e5821a039241ac3332f910446a3e8835022126de02d95f6934b054c6cb49a18ebe1d7433a995e933317acc7c498b8d02538a4a5c441129525f608a94ca92c3010404d4945842a) (q (ReplayFast.packedGroup 6 0x41e411284470ea5089642f907903ba0894001926721ea01444db85290f26103c5ba863d0c7e16ac2f787050e122dec6ab8b4a936f000c93390f513171d3486f48f780062cec440c85f20f10896001822521462204832823304363a1c59d9078910319e46da4225847608c41128e8720ca210e7ec90788007000c84742278c7a103201dd2f320f1000e01d9065044e210c23680031eb201ac029809a815f03ec0e280ae908723dc873822721be00ec832884307b6105a421d02d21cd105e3a690f4844f23dc8738fc31d0e00bc20b822708b2434a113ce8720f2439c86982270aeb196c876441791ee439c2ba841721e115d6001905f1eb1105e7e190d3047200bc22c811526d6062c8628417203500ee0018f5911ee3f0c01d857521da3a1c216907921ce08b401d81e525fe227c42190c50d462204a71867f116f417c878488188660bca421c447131515d6216907921ce15d497f889f1086431415290d2908701d4a204575845a2202001c8f721ce000c8328661045a15d44218e8708c6431486988a127b2527a421c5750866000c83288f721ce08b47e1803b00ae1eb497f88808aeb000c83288f721ce3f0c01d8574853f08b414f81e48aeb10b483c85750ea74bcc8624575845a43b40f28a130fcd000e47b90e71f86000c000802f1d0e15d433c805301aa3624037820314464314876869d21e212f4a1c89b7116e10cc421945e800719e402980d511ee439c6c480031d0e1d4c03782031446431434e806321e212f44db843328be2104a1b943921d926dec528b83024d1d4e0018e8711ee439c2bad07928761fdc421904f11ee439c33c80530aea118c9808a95214626dc3a9846332b12a5603893cb03de629c7b58cd905b2550a001c8f721ce3f0c0848239032e062c851901b000641e4a1d87f70f622a54869400386264b3c03c820b28024314132867d0d3a111c00184bd21e140b681690de94274d14509504fa18a284e45090d291ef3f0c47b90c51eda3a1c982807b209d23de86986711f8623dc3488a130d6523de7e188f7142711bc2358e870332437a47bc8f7211e3d6408684b5142619c4a544a139eb2423c878826d20f20a3c2168a5b20ca04a4093846f1705252e2208a1291ef3f0c47b807300d6406c0c58e8691ef23dc83280531296437c23593011b12389c98290c5300241cc82e90d2a0e71a44a57505d8736423c83c90f120ba4ae412483c12a864e54a39505d84d612cc5e3844101363a1a4a5c8f720ca252c7438d9b83323f0a4a5c05308de40ac69f970729920e6c9e58f6b19b2550a47bd0d310be41e447b95ff21bd23de7e1885f20f223dc4a581991d0e011c04c494b9f8611bc0cc8e8691ef040c84794191d0e08aca5e90ed218a199c4a5485f885a423a360c74f21e910b642f90c50d823a1c21690b51eda439c6cd8f592c1a43c4135905d0206048447b8f1ca0bb10b485a86c11d0e217c8628097808e025a6cdc6c11d0e217c862842d216a3db487390d3042a4dc2216d0d31b363d643608e8710be431410a842d21e25384219846921ce1a0c888442d9b363d643608e8710be431410a868920ba22e478e80410242444487384690859417642f90c50d823a1c038843308961fbc8734d9b8d823a1c42f90c500e2434c418942721cd1b0636090b50cda085486981151b361c0624a90ec8d8300c402d885f218a085436090e70cc21c049eb943b21e23d64a70843320c51c0601887010fe51b06018885f218a085423090730d823d6482e80568d83217c86294e121a61b048785073a0e6437c22b90d2a0e7217c86284610ce21a5479b98af1f86413e0c5901a917b1134869485f90be22f4743844121a522f642f88bd1bc742d421a90d2917b217c219904f0d1e085402390d3087a437c9e793e921ea3f0c6f187e724c622f47ac906780d6026a4dbd01b214606347e1485f936e217c74349b7a1a600c410a8115136e41763d68701a5fe1c02827d0e70cc2413c82e8e870062418e11390d2a0bb413c42fc85f21a5413e873843f21a53f1e931906328763d6242fc68f042a3f1c7ac885f21ce1984a4f8fcd113a418c78e485f842a419c87886df21f11c060f290ec885b10b49a082152782437c2b988ad16ed025e0388463012d1b0608a89b72706367a20bc199289a158c86f41bd8e9e428a003c4950d6a19fc225865f07c212cc0de9931224a52e41fa883f000e00f483287011f86535487a41bd89661ad44198837268a22bc455885f082e1b5c36084dd076617740de47538ea6437a816c7532145044608881971e3a365c7e14ffb88d611c485a8e87092a1994019805d022a57ea7efc5e7090216da7eec2e129093f6e008800d030d3f6602294a09f9b08b4a244fcb835a3374af84fc9abce4b346e54fad84ba5fb425342fb85f641627d5c369056e337494d4fa5877a092414582050eba0e7c7d18cdd035a602a7d1c39f25353e7e2ef83a70c06166430e95cb110e1f447cf838b03c13e7e0c6923a9f2f3f740c58ebc8aab181c2aa4929871224a2488c5e512213d8e3009592940f054c5034f5d83565d6a794c05b27853c2e196939c9d4701bcbc84e2782a6530a711c153294d383e0a993d29b3f016c6cf4e0780864ca26e6c6151b9938161cb9026923317b448c4dc788e22cea450c43f114119be33793ae85970b2cc934d9382a6) (ReplayFast.packedGroup 6 0x3a1c01980a121ce197c11c944300ae43c47ac94e1044a431201dc003216a0284873865f007643140ad80f7113e0896a4f90d281ef000c85a80f720f201bca188fc3007a056c05090e70cbe22a496892ff07f23da427f90f5044a428c1ed829520c908960378003216a0284873865f1b124cdc83280450cee288c34e989b21e21d8ca1690ec82b70284873815b20ca08b4847415b81ee210a091c0a121ce000c85a8043008a3f0c8328509282900ee07b803a82170adcadb40f78142439c07b8221211d03de84780f7218a434c05090e70d06000c85a865f293e22742928fc71e3903de42f90650142439c3418003216a03dc78e852521a503de05090e7000642d4c53812121a6423c4188f588143028483c823b021603dc7438003216a19cc02292fd218a056c86f8471044a3f0c09183db01361acc87a806b0d223da47ac92e121e1048e07b8e8702b6437ca4a901b08e2042c050812320f1089607b8e8702b6437ca4a901b08e2042c05090792982048e851832305ee048c5ac415b81ee3a1c97e90c50216028483c8003216a056ca6083db1f8643d47b48833268a16249c5415ba14603dc74390d325fa431408580a120f243e436f90f1211e12cc10e88ce821710cc08590650ce6056c74290c482b7000c6f14123843a423a07bc0a120f2000c85a80f70876114486290df211e10b48328673295503de09180f72146042c83294c11b35048e05090790476048c80d80f7214653040c58fc28247437c050907911664314091810b20ca19cc847821f1b3e43c434886b321da3fec8694123814241e411d87f70f621fcc96880a120f203dc8518003216a53047e18f6921ea5f8c78e8f29211d03de07b8003117a42d207bc0a120f2088c02d8003216a00cc091883310764d143d9819d011e437c0c8810301ee406c45990c5271614fc80f4123800642d401990d3022219948764111800642d438083f681ef3d64084908e815f01cc05780f682172204050c10b1d0e02847e181970316428c9f6901a8217000c85a80a11f8600f46c48d9320ca042c088908f1eb23c748698003216a125cafe81270f7220dca3e93c10892437a088c10b1e3a01bc82f908f21e2434c00190b50226583c091410b8082434c08581108247509c8624111a03601bc0508fc3031e27b486f410b8082000c85a8d891b26419403780a11f864fb485194e9218a10d40208003216a026c238908f21be08a416240a18d2e07740018d891b16028429f810b1d0e371c037976b00864ccc86f95f3077a22b409a8e072cda0c64014826324aa093c2e185b9070a048c17293308217044480d810b20ca53040c890a282170a7c05090d30222406c02c8003216a1134019853f02163d6482f908f21e204549b5852f2189042e00190b5089a00cc0858225011d0446050853f0d2e01e408892e3218904466c48079140e41949f690a311ee04d400190b521a61134019808103ba01746d481111e3a3614024808f02b61eb2050d0d3000642d405094c120ca19b401f93ed203608bc7438dc700de010c59d90df086611a404a90c500ce0a947ac84b5083220fc96883f926a613fca0690f4854b040c00190b520be04848788f1d0966357a117d0d3000642d405094c120ca4fb480d8059089a423c11581152c4d039624a91232e81028600190b52146028474380e5045e434c6c2844d11ee04a4522422f81ca028474390a3211e23dc869905f21e2000c85a8033089a04549b5875281cb028474390a301ca43142328574844b1eb49688ccd21d903960508e8700ba428c6c488f701ca01d482f8a07211e43c483286871b42434a072d0a301423a1c47b84331eb23a1c02e8003216a00cc8698d85096a20f404740a183ba01bc02195f304ca0394b1281351c0e10cc2348029020603ac86990c501423d6403184b528421062072c06f2be6099434b976b077a36246c990650086428c0ee8003216a406c19082b700520284112843308d2434c862806701ca3d64055908f1e3a08a445c40e5896a106442087bd01ca423a112c04303ba01bc34b976b2be63eac98a4003845e3a1c11290e70006506483c4003a11e1b04001822521ce4fa486f822f1d0e11bcb1288ad0ae6406c21690652982428c10e89f0844b14c4832822f1d0e0894869846d21be10cc36090c50d02000c152889d268a3d0c450901b1eb2217c83c81dd1b2e423c7e68f1c854b14c483290d30d824314152908e8a63000c4a590f50a620b9c0ac494b844a08bc743846d13151b061178e871eda118c11290e68aeb067486f422f800608bc87393e921be15d483294c10d8123de11a908e8d83067485145759102000c11790e727d2437c0ce90a327da23da14fc22b211d08be117907921a60a7c5099064853f08bc83c829f218a25f4847422f845e08ee42f9064845f08bc112800305be08ec1fd81588477000c7b794cd136e43d2117d08f000608bc14f823a845f428c83c822f20ca5354360423b94264314851857521e21a0411d90650062417c7ac894b21a5284e14f80030cf236d48518a130322406a509c00300a2284c9f390de9427020411286a70af211ea2bac23900ba434c2ba9450853f089422f90df082e423c869800321da0454a6a94a320ca0994018829e844b000c93390f5044a4194a6489b78a52262a47bc1932035089647b8e8710be)))) (q (q (ReplayFast.packedGroup 6 0x355e4cf861312161c84498992902c20eb46ab87891c6d355e43983e707ca355c6af894d13e6365ea9b860b2a2d355e1f383e307ca355a439c5eb0bca28422a8c8ed10e615424cfc9f11b2e249c485899f1b2624726cbc9f112160f841f383e30be21e1c13980610c5e18c437e891f0bf61ca42bc85a30a9e2474439886b2e69242e4f8890b1b2e0bdc4da4d9793e2242c30987211346364e0a485e507c20f9c2c9952326ae14426c5c6fd2da136263e892aa9b0b17ac1f083e70e0a143a6abca1b0c0e21d42aa484daac221346ab89f10042249a6b2c5791abf17ac1f083e72a461c149ac4d57804217ac4f883e707ca267c48e95231196212c4e9c60b122d267e2d18b4493371e24c17484daac226d44cf860b07c20f9c1f285eb109621344e9899b099a355a4e9c5eb13e2242c30985ef0c561c842bc89d31345355e05f849c9a8b0bdc485496587c20f94b9585e912c9344e1f183e50c1a4bd40e04cdd8c4607722abc3e707c61ca42ab4b3b86920faa4f8cb3b13e2557a5acc3e707ca2d6259dcb3b19ba35146898a1a9a8b33746a287891369351666e861113e20d241da87c107d638c45084d438c1263c42c487df259226da66ec60f19b9344e1f18589199b233c6664ce387ce0f94425882519c533e646d955c99c70d2466fc38d1a1533764f883e707ca17ac425881d0f9e1f7472397cf07c20f8c0c7818b215642ec2318e7c999b0f9c1f286090b12207443989b6998f0d24c4b4b83869251e25bac5eb2a2d2d66a4481be968b1e243184b3b93e218c2509c3e107ce1c142f193592c911d161c6973d0e8a342a467ca13119d2a5630483e707c60f9445ec81d1179281e238812893e316842d189f110d6281c2bc8609136e284e96488dd2b09281e50485e513d927c62d185a10af221cc4f885ad136e179450449f18b4616844f8860d0c1227ea4f8c8730af20f9c1f289b71412524c4f6c57907c20f9c0a4851093a70f841f383e50e0a545443149b787ce0f8c0b48550917b21cc45e498b8c2a555a4c1c087068206a228bc3952711145628a85af0a2d25f617e8da292d70954480494b8e22074249bc1c7157124b61248369056e096c94d804b005124ae1a58838921b492c92289828b63227c2d8879e91032204966891a91ef179c49548ed87ca0f9c40e48cf8b5e16b445ec7290a9d22e62f996f924d205044698b45291d16362c6954113a6234c2d988231c3d22de1c696832e790a9603b88ba853f0a7c15248b38092613c0ab48b18c261cb40e648ad8bba54ccac448a987520e34c8985dd078e1d2c3a8951f31d52286300861e913f0ecc26986d5263d2256b31858d12d522062ed892a90bf236c47087d10fc606dc881962290af3ad4111913690873f6c9e548418a8a1504819483f9bee303241ec371253d20ee067957c906f40cc81d8541206d1fde0a3814918111fc609097908fdb08b40f3401380263e923dec0131f951ee60098d968f67004c48647b1802623b2005c01300151e56009981c8ea7004cb4d472d80263512388c0131a851c060098d128d07004c67c46578026338a326c01319bd19160098cdc84c7004c131453180262252172c0130e21077600986568053004c01441db80ca4fca072c0531fb9004e17280131c021a0c29880130c9a076c32286b308661b7c081905103ba420c844908b08de11a483f908109660392360d6950b965ee20eec2e503ba076c8289069043239ca341c1db05ca07749a1457584563a9a2b8c21f1d2d14c60099090885b0ecc92e44178a3a169a190c38b078e209c3e8982486371cb400142e59c3624b470b89370752386c172892c85ef184c9d942e5871a076c00983c90527622441342338b324c9210dc2930436455410c8efa843708cc10d8ea4858b021441242a59aca3c4a14fcd591aca331a14ac5ed0b4618a212bc5dd079906f6922924b0c1e06f40df423b8e56000a117c729000508960a38fc08423592446592452b2907fea8f9584837b55ecb32412389e216742b841118782264207bc195032239f2050c53d063501862d093ba80af1ca4aae858924b500ee0f58d54800f017c0518794800702848738003216a001c22590d2800f423c030907901ee001c7438003216a00cc08888a30f62015c7ac807500760284869847708fa0454351812282b7012c9cb4111a1da044486f806120f203dc05090e7000642d4a2190f10d3a001c74380330cbe1ab434090c500fa434ccc4811510761ecc091c08f00b24b8c2b1901a822302840018007007615e423e4061800e3a1c00190b500660284873865f20c5001e87680a121ce001c83c8683211e03dc00190b50cbe1ab4030889f1eb24b4403588b11e3a048405590d3224a0004a0481fe800f423c07b803b0142439c00190b51b1201bc003867d0d02431423390d321be048c87684950fda41945118677082d001e00190b501ee028487380070cbe1ab4869889f25a20442003c0a121ce000c85a8039007a00fc78e8fc320ca535487a90ed000e06f207bd0ed0142439c00190b5211e08e4110822d046e3a1c83c90652146001c78e87f110ae22dc7ac400787b643d401d80a121ce36246c58257042243c400390c508ce262a003d0d30142439c0018007216900ee01d8e87000642d405090e7006603dc96890d3224a43b207bd08f113e1eb400190b50076) (q (ReplayFast.packedGroup 6 0x211e30383e707ca17ac304881d0b0e236c42348738d9209a41f189d1124e161c66645578d9264a40b085570bae5942364c3d714120f5c18089a90d92247c1d68a1b305a25c44c985eb07ce0f9440e88490b6e236c46987d92a1249a472389890dfa050469246c987ae0c044d48b4507ae0c044d483e10d9217ac50d878704e6149c85b46c9876a183c1f383e5103a16dc5ac88db0fb205840b39535131225c436488ee896317a43a2885f10e60f5c2f4874510be28242f6861309621e24316487387ae09a44e385e907ce0f8c1f2891f0c1e20744fd88550992130425f80d501c61b2c9d0895090bf1d1413483e707ca181c3048557103a161c0b088db3252211eac2890e8e8b0f5c1808269132e26a42c386088aaf0f9c1f2860710ea155a304c3e707c60f9430388bc896315e42f483d704d264a40b08551138e182447c83ad09ae12c450d45518c0e1542304d50707ae25446cb89fa87af211c1eb887330610f5e1eb814907ae211c3a285e90c12167448e814712d2183c1da8b5902ce49044c243d7908e1d142f486090b3a0f9c1f2885f123a183c1da884b16b21f3c0b3990b1c8e06d44c2896914220e1c1db834d0f0e0f5a42fc7450bd218242bc83e107ce1444434885f11ea357c493485f90be240e30885f10c5d23d63a285e907ce23d23a2c6090b3a15e430883e107ce0f944398d6913b617940a4851110d21d144eb48f587ca27c2439c789108d217e304859d108e1e1c439857907ce0f946af885f10d2212c3058a0490bf17944f68608908f0c04304859d1346211c6b289b4908f18449d9476da4b212dcb114609968a0c043088d13136a18ac1808269132e17b41ee89a289630f841f284b088bb121c0ee43dd8b1e357a180c45d0bde0f741f383e506020ea44a686090c2618bc59d8783104a286c2f589b68e8b182c42546098c12117418083dd075225342f7826907c20f8c48f89d314361e0c3b690c7216e4f8c3f786e88c130c041ee83a9129a0e2c22e85ef07ce0f949cc863111ea182448f8783143617ac425885f104a232c3a2877c8aa30f9c1f185508603184422e85ef108e18ac308845d0bde15e42ce89410c5e1e0c4e98300908f576430888470af216744e48b3b130a27cca868824908f560c22ec3dd08ba0ea44a689df0c22211c68989eb120617ac4cf89da93831c2428a49038b1e284a423c57908ba16745ba4609923e27ec42388f887bb09a422e89b907ba243c30995830af2240c30489c087bb0f74134845d1372560c3088d43138d355e92887d11c8e380c9344cf78f0621fa091c6110245338e38a946896eb27244ed49d38c1e17ac671484789a2211a4e0c9c913812596214842b0c7a00342064917881a246222ec45d122e51b41348655138e27ec2cd84c9219125362c38d5691eb183c4e94847874e211a426c69f05e5117648b826908ba184c42688f51a2633da47ac45d0c26245c5ba8d131422179c4b288f52a0e25344f98d9787ce0f946cb4d138be237da5bac45d109a0bdc5ba484d8b26344a22ec45d109a344e134859b13812136134884d0b1e243a426c5e1109911766f1845d1239211e06c8d1288bb183c13489c107c20f9c1f183e50bd20e2c4b2884b103a23d43e7884711961f74c669623016e0354ab08a11024a0204ba7845c9bc7284c2f089171bc537de3c1862c9bc7557c493884d8c1e21326d1c8ed29a5259626b896499ef274450989c096eb284c18049f18c1e212a48bc9170b3a19541f383e5167620942f489b79096264e30589fa86370bd418d49598e76000a4a0c9c91239245e48b83e112821e0c85b49418be2123c13484090cea1e0c3b649178af20c0413485a7122e0ea42bc848f0bce0e34509891d06920f1c41392512e7a4aec37e89692d5a0f841f195d9214e591411d8984922f183c1f383e50bd2212c4128b3a87bb15e413489c907ba2704304c59d138d0f7630489b707ba63c23e6c3492cae1f34783490b87ce0f9430395172a1d23a64129846909b0f9c1f2884b0f9e4cd232ac58912050c064e48a1084d327c4134891704d2213430982f70e4228144f98593142509a6474890b0caa184c498884d07c60f941d4860b12822564a9b86d511ba237c47188150f4620bc26380d51ece521c1df816113261cac19a830106060d6c13483c49283182c32a86130e4224c45ba95d90bd623b446d95372a1625025bac60b109a0ea41f383e519ee2dd4aae4cf792a233dc504490b91d227c4493860b109a0ea44f883e707ca17ac40e884911b6234caae9649123e51b448e48e985ee21341d485f113e20184aaf891f0af2355a32acda3121627c432a955f124d19566d1890b13e223a46d18655109a368c4858da91d8a27aa6d4c0bf0bd223c2481c3a91aad23a647486551205368e42685790b42168c1d48d57139228226d0c70910dd27261f083e70bca05244e4933486371cec18d4d5787ce0f8c394955d0c0e5e82485cd57121522e61fd8d8b1171367e19a989699f3207467c4d579aae21346cdc3a9071a0d24c1483c69aaf21341d48d5706923784c4b85eb11e2277c5048d93816e5b826abc84d1aae17acb5783e707ca2cec412884b0c1627ca6abc5eb109a267e1a483a9071a25547018e2e921727c46c988e8909b242c4cf83ad109a355c4818d938c261c846c988f49aaf242c6ab85791689) (ReplayFast.packedGroup 6 0xb245f48cbb1353134c2d849a3849261324cfd7151801265e2ff8b249327362c3b3498da4966134ba883bd18652626412924b2d2632ea4c2c38b1bb5041e4978107020a044cc4a4977897231d24b8d2b1269125a62cc85a52109254e1dc82490c06177cc2689518b32596a4a6d2b1110d25061589554924f2fa425c8cba92431c5cba88bb2923f4aec5d1491d8b261c14a7a952292270efc45880ab1ecd1f96bab932c8657169487042c98592182c55442c986560b24ab08ab486572adc1958a8f05922ad4554981512262cec5388a5f104e0e6c3f24913b02a29c41cd83932a6e1b5446d929906520cccaaa82b115010cae1648ab50656008451b457d8bde594209dc13b0af9243e36a929892170d5c1914909921234a2483c5dd0de75c2498e4677aa4a4b2c70f457d80f2061a164c2c90cee177c3c28a8f111a0f96447882f16750b265548ab70bbe0f945508d29110a221c92287d12a6e591c52f80b7258a0b2454743e587ca2ada164c8870592223a1f2c6770c2e1e2c2be8885110e49143e892512a16391c934928f1502050437e83e48cef241c55b986b073e0cac51b81ab0ede242c52f82490782259c94d89910cee012c9cb86f30e020a42485c907156e61ac550890b0766241c55b89b10bea2abc2ef861f110a221c92287d10efa5fdc538872b15020f9c547838b121e4c9a485c4cb1551241e2ef8907151e242c30f8913110e223c52f82c98fa2494441792b11c8e49a41f5839b059229c2485c907151e242c55085f9104e22a2489c3930bbe639c487c2971499242e4838a8f0afa242699188a8920f0cacc188a3691fb187c47cc88f105e611a47ac2b1069a634a3a8c825110a232c1e38e290ea238ca479c0fd1eb50cae1958a5f09722aa245ec7012fa11d561c69509247a5d22364cd4b103d0cae3aa8a7106562adc3648a8f076a0e7cab0929b156a02dc2ef89e48eab0cac55b839d0d922a3c1da8a4d2ac24a6c55a80b70bbe1d52195c6c9151e0e2c30783b5049222f4538983b0efe1b2c19592b124e60d9c1f5984d10490cae1da87dd104e588c1e380d506560a441de8a80917b0e2c30783b507364ac452688db0fba209c3be97cf078e1c8c0b08329066251fc54046c9917a1b24c168a70917b5f5c55b47e5aac24ac455b46c9af8a0d3436447458bd20ed44bd965f31991b26aba8a808cab1f7446d96652f9e1826391816111dd15f62f586011c3e187455785790b2a22e454c43e78f0a35fa00ec3b7069a00721f2cd2514e109a613486010bbe0f9c1f2859911310f8e35886e884d309a41f18a0b0afa18221f1c26907c626bc1f383e50caa28842f5981512ee0d2436488bc8cab09a41f189af167623d42d682690fca279c3a283e3135e0ea44128829248a1f2cac888f912ee051c19e8321016e5b8450089cd0caa1cacbaa9537142a263447e88f312a523e613487e519c6279a47ac2690fca279c1f189af0752382c67189768fcb17a413483e707ca1f9436488248fcb09a41f18b3b135d1d161348a011242183c3048a0b07c626bc4e98a2107160d2459d9299104a492cb1184b72f9a0d5c84b460984d20f8c4d7838b07ce0f942f290fd0d85155e6e2959087c7155c13483e707ca280430588f913ce17a447a85b70f9e1f943048a1507c62484ba895350e8923fe1a697c48c1309a447c89e70bd2162430448f984d2241c50a88ff0bd623d4465826911f24a3c4bb48f984d2490447c490784d22804305855707ce0f940af8a210bd623d42db83e30f9e1f944909647265602dc962895291ff057c510455784d223f42ab85eb0bd228840af89e691f3242c4c6455784d20f941f3855710961f3c0e38977071e06dc05b8a01258a365c4a9455784d215f21f1c26907c60f94673852d01aa28044a9860b0daa155a47ac26907ce0f9436448ed8aa24952467c0d5098d22f61c985eb04d21f3c41298cd078e02dc1d2947312a521d61d2984090e71d0c3b34869828e0d0c94046f58ade1bd42b948638c2a1a0c0e8485f9a66187242ac5510395211e3d188df2a6d1d164c6924112ed1b26425857d8c1628022abc8ed10aa131a260c5ff0981154607680e90051144607695d289630ca447f43e18bba3a2c95d43dd8e521b221ebc1f306050c060a689c084d30c0425883e107ce0f5c30385e5108e21a41ee82690afa15443a285110a1e05843988141029e1bf4c9489091a4a241a134c301096209a4487992902c216042a843dd87ae181c25885e511da1f7446443d787ba155c18084b107ae0f8c1f285e510be23b442a89fb098212fc06a86cb0daa25441dc92eb2a25217e1eb899287bb0c0425883d704d21e1c1ee84b10bca218a2abc4b10bca155c180878709620f5c134885f07bb0f744e348638afe18222abc3d704d218c42bc8557138e218c3178613152a243a431c2690c6215e425885f11abe27422abc5570c5e17ec31885790c120c0425883d707ce0f944fd84c913be218c0af886d1b0a286a2abc4b107ae17c42ab83dd87ba286a2abc6310af21822180c30107ae155c4d4484787ce0f94303884a8e8b0f9c1f18da28d930d0c3ab44b186021b2425885578e8a17ac4da8d4507c60c0413489970b0e233a258c5570d9212c41f188750b0e182442388cf1225211e13486c90aae211c0af887290eb09a43648557108e12c44dc815f13a1))) (q (ReplayFast.packedGroup 6 0x26a41e68bc1110a221c94d924b0fa202dcbbf81b716120e3c3cf8c008a070b240028c750bbe0f3444288870fa2213c2ff85df017e246c4d6887b0902300442597cd0a0631ea4e3c5990b4a461a4dcd76f004526d63958c329327264c001499f85520cbcbf44997932e2dac14d8b42932f0a7414c8bc08f4f180c2ee83b52f06591c08981050f4d264e25f829913131cac5af49278c022832490c663113d247e36886cd113d23a6bbf924b11d123de124891f186523cea9b8c74913f227ca0748918c06265a3e6c79910f113ce3e8970c897f1caccae4291a21a4aaa08ec8f71b12221a002c2c90466001425f811d052226d4641429185222fa43c4857d166632ecbbf87dd0fa20e5c12492c51242381412d86e90dca02dc06886b11fba5304c0187011222349416a8cc10e7613ca148c2991725047616480050f9a320c08e8b3307522624b9f411d800a0b24119829119761f34641838b0782184c1d483c910561f0c448811d1939224600287cd190608cc1d483490f823304406c6130e411f361648233000a12fc3c4857d166632ec06c977f0fc623848c18f8124b212cc365917b1bfe1b9a148c291000a2fa41648cbb01b61b54305842d06920d7494c4291800a320c002823305222fa41648b3301ae1e2447944bf800a0b2425f8c831b5232ba25fc005052208cc419892716650a460108232823b0474bac87cc84d31b5ca1b886482d70ccc6f04005859200140b58269071a203414883a9097e1b2c5c192450efe49643058b24897f0b241d483bd049217ac70584bf053a5f44a398b50897f0e342f583a904920f2441288270fa2633405b94731326267a148c38d05221b2c448829d170a182c1a4929885230ef412483c30bd61e7c3718291097e37fc1ab89b9053a60545a849b9b0d2457c8b28d9922b92036164800502d626e436589c70bd620346838afb1bae49624e3c9b90d9600140b5826907520e343cf85eb1c16306c4e38bf291230ea41c683c9104a49143cf85eb1c16224460d49c7866627063059298937300140b583a905920e344dc9677101b17ac1d48e0b104a209c925880d2e2a2baa4dcc16b04920f0495c829100ea1b8c34b9400936f1d7c9894993a496203448fc3bd309909a60b58005059209a414e8b7f0bd62672134c5eb30d20ea41c6972f0792304cb8a882682d705ac0028233091e0e34134894f17b60ea43058349253238bc1c188ab8d9a1b4438186ff0d8b1b1444fc8ab10c909a6164829b074a5a244128827105649143e892510ff617ac70598cd266a391c934954d017202f40a1866304d2264ca9b89f719220d243e68089170a1aac120823f03d201943c687e684d354dc659411d811204720b5c16b0009001e13480068ff309a43fc479b84d21e6a3c6c2690f192196134886490f309a443c489384d2224a31dc2690c75219e13488668f1f09a43c7479984d21e623c8c2690f2105ae164838d02d62f4c65182c5874a0a6c16283c882d70b24b9587d1104e21d41a4816b16850a7e3958c4e800b08cc002829f0afa247c44f4921872e092437286e904b61b6ca56489f853e08cc2be89b7132624842be8789059203f444f96231f2a3e043ee81132f0926de3c486e50dd21a4436e863f0d65247e1b083972562236c592899f2a16247a4cfd82d15d526361dc83970492502ca354977ad5e32ca490d6af16550a7e1198833053d247e47f8afa90670ee44cd429f853e008458e87892aea60b46238d7f18250a7e3c482c925561f3c3ec924b10a62354010829f124217ac6bf8717123d2036ba884afaefe313a14fcad92a362c9212bc29f1ab100161198005161225dc5e085eb049226343e795352c8e5c4c6004005859200142f782572d5e31ec63a84af17821e7e1e081ab07360924b3894732d66352c06887012e0237c2257d53711b61f44b2380b72dc212a4631813388fe13443cf4005859231b463a826925561f6446a92690dfa02fc6a786bd0d7e1f4c3e587d510a21f3c42992450bd6269c30584cd09023f7c257849d09d21bb4433878f07e214044198c7b101a17b42998005028604cc2bc980f07f1264e2d188b8913f035c06c8bda901711cc34f9464846708cc40544bf868a0cf45a844af8da21de434584be846726dc25782330591095ec168c008467227c4c9981504660a745c28257110e4ac41cd8b5093270e4c3008c751326095caf3899f110d227e44f89b9046717741c98601075208ca4dcc29b053a2d0a44fc5dd1782227c63a49938bba1f443ec888711aa23dc30e8c6d0af263042cb899318c526de2578c8305920e2c2ef89b731ce26d614e8b92895f12bc405c80b198925c638e90dc908f211ca8d480b8592071cc168c26895f202c4b884ae935f134c26c8ca292e317743008599072e25c2453c3fb0b5263ba405c4af0592202c26984d917b6166413483b3072618042ee99070c3a4c743b488870da61b3c92887670cc61baca0788a713ee1e3a405c6010bba187c44387d11016579c5d1889f1835202e2ee86010c3e221c92887d11016391c93485992bb6050437e8d251765202e2ee86010c3e221c92887d1110a49141d9889f263e1df436792ab2c8e598c72392692a9a02e40a186630dd61b14453880b1036212a257c2c9135e26dc30085df136a12bc61449b789a632ea4dac5df0b32576c47f8c58935f) (q (ReplayFast.packedGroup 6 0x41c10785ff05ca0f342ef8d290c3a2a642bc8a37074e0e2419f98f91bd202dc0b08530895f041c5ed43cd8bbe297c47e42e5820e0e2c537820f0bfe177c33b8e1f14ea2214443839f248a1f44c6680b72a6e0b92107caa714da5fdc3e88827220e12bcc084107841e0f340838023041e16c42608c791102195c63444c1a51e078446984c118d1193e3e888871c3d16c610781070b620f362ef8d21079916c663985d92fee1f4444389e50c3a1c242d9886e841f041c0118bfd09a617fc2ef861f110a221c925924510a61f442d8864f180a1d742fa87db0b3e13c45fe81ab0c2a175423f958917da568c0be80d5041e262a2d8c10717fa134c2ef85ff0c3e22149258bff0b621f6ebbf8ae08b63041c5fe84d3112a30142ef85ff0c3e221444387d1109e0f7c5fd85b1135e2e62327c1e125562fea1efc5df0bfe02fc24089ad07be21ea083c0230c9e134c26c85df0fb6041c58d8ae7067e34bc59486571646162c01347db8fb6284eaf389a98fa223f6413984691cb0a6c6ad47db8046193c26984d90bbe304447288270fb61f4460c8d933199239632784d307165d24aec8bf08fb7162c2ec89a88c9f008c65687db0bbe041c1c58ae7079a221c3e8972b24762b940a097bb0d862ba2298c5f728d2575c32784a9094e14c4ae747db8bbe180447e44c18f4a246a107c41309810786bd988e52f75008e10785df00462a1c5338a8b071e133c2ff861f110a221c92587d124a206dc05b95b915260e7c6568a2d25362e12011c20f0046078454a84cf142507860f08e35104d078653484cf14d9008e10785df0046180c1d3861f111e20bcc0885df0c060e9c534859507160784163c347147d008e1078023195a0b1c5174023841e29a451485950c42223c41780232bb22992172d29b14a5083e172820f09a6136c62f8d431621083e1078d450c0635642ef861f110a221c92587d10e2e353c1c781b7016e1f6c1cf929b1779353e6a2820f0bbe353a6acc6030bbe187c44392511a9e4a3c3ed8c789a9f1f6c5fe4d45841e0b945828ae111f317fcb33420f9a860b946ac839f0bbe0e2c47c8621110e1f440db80b72536083c57385b1159923e62ef8d451a9e23e41e64d5985ca35643108887111e1f44417923b028e22a45774d598bbe35141e6888724a2353c2ca928f1631353e2ca8ae29a8b16545884d438bbe041a699cb070fb631ca1f7c0d717790b966a581ab0c2a0fbc2788cad09a627ec26d8c070be6347c62f85df0baa1224341833f1a5e3254a3489af05ca15e40134d2fa5764a8c46981132e35347e20380d1094d0fbe65684d309b6301c6478c5f0b160fba68bd5d9141327ac2d88a08999b053c4aa4cbfa9920972656d5d916890446124811097b705645e995d906a22ad47da4b598c2e16ac5ed4ab381a23eb252fc7d124a2297c5ac8ab32fee29d2651ca8d14de2dd451a4c87990e328c21c8d1e994742f42298e78990f429c85684471ced31660d6979e97b70564c4e8bd31f79280650080c900512f4e0a4814714dd2e1652b932b15152e0e0ee81ed2e612dfe23d84750ce210425bac3a730212d669bd973c941b01fc506820d0c7a10425abcaad09962a92027c25f04ba013c66c4b518c06624a5a2cab506a2425a5a1c6b70162123255ac34906762ad2598c17f02ee00a255bc35121492ad61a18bec955f4ec4602870517fd2aa619d8b5695430d1c14b83ca9533162c54f4a95b08e29b2547ca3b1503298c25c8aac94e328d4aa08a2894bf2a34549954114cd29362d590e0946f162c51a49d18c022a345448a8b13a2295a510c2b1064d286e6d5990714ad28065008028942b17742ec8ab294272a1cc238a6894231cd4399938e941b01fca7f84768a271c142894a0b8efe27ac36a8a09ab122ea24a5c3b332011c361e0894a8b1b05342c642e58eba185427893d513161c342ea869f0e720b94ad1848b32f1281666585d493e718044f9877d0bba2384411862109b6134c64a4a0199b252024fdc4db09a6136464349f389e218544c585770af21c8c88549f1a5e6538495c49ed856e0c7227cc01f09f253c24f5d5891861279eac48c5293cb162c63949df856e26424edc615078249540e681750e21275e26984d918d122b651488ad1455274e68b8a3a93a3132c6979536939b132c54549c980ee00a213bc6d504ee54da2bac5752209264e4cb8005058a0e643b78cff13264a6c81397e312cd264e30b873b000a0b144c785f50592264c4b44997800a1e1416249758e2e035c733492f8b3232fa492c7010dc90b1616295610009226e103889a91d30d24450d6bd26691b061fd85a308e912be1af97e8858b12bc64080050592071c61386c119720b144748b30858b32e416289af17cd0c8619f8320858b071c613838905891b062578c81059232b4b9587d1104e071cc238c268a07383c14744af800a228428182c9073e51a43608967253626bc02580b7124a24bc26985df095d24be4978b24924b0a747ee96d88d83177c1d489970c0225d426984db19220e2c4929325028215e42c586c1196526bea348967073e4a6c025879f290926a6991965c9143140c00282c9073e177c4d788a1110e1f444d485df12ea0a6cb958bd2895f092416488a12d4e2214365924b248a5f44ac483bd095e2b1a4d4d8cf2535140e00282c90a0631b42ef839f18ea) (ReplayFast.packedGroup 6 0x187442b8885110e49149288a0d13f61ddc51795f5146e09b48464a3794c629742c68a52945f29c451d4a0d8046275e1cb89d693f74c7492c83b3144d22f638e88bc90af641c5018a62879b0f348b49141043e3b0a1e6c857046a0f324f0d4a325be56bcb4b820b0b56003403c8a0c93b7432c837822121051b6632586d90129234ead1961311a525f6513957514a924f604c97b3117b2f4c0ac937b1f811cce346897c8133008c04c95590e651b8610695670d2e1b821ffc3ff08ed1cce0118099072e0f641dd909101fa61520e5c7330e6a072a39cc7390ae516ce2ef8e2c89b71a3c20f43d59a960e5cb4783d486231d04911421d840a24b43b883848133008c10e83b904920e5c30b8311258a352c12d88bd2bb24904be898072fda16ccbea89f3050e0264186850d09b635d245ec3110046087496280d104920e5c12d83b928d6276c2d99395274e25d4c7289008b672df475186ba8623008c10e83b904920e5c44a88bd28d65764920830713c24b1418897d100061b7c12d97e52fda5f544fd85b2860f2df4183893c917b008c10e8895077209241cb946b145e25d448096b32ce222f49814a2f843a008c1248ce72dee25d61a9946a82b709241cb815a927b0ee412483971213352c1c24895ac5a57c2186d46b04920e5c188898d13f20c34af194e112791f161028b7c8f4f1c2459741cb8616072a10ec023043a03f430a83bb25e265da37ac191208513de21086930ae5087601187a712ea08741cb96b90d76339c26984d9016e020448484f707a60edc1d097912eba01c444a86df08e21ac423786af296a27cc37a81dc89ef010450483cf26521f1436f84710d6211bc35794b503ba13dc4f984690add27ce2dc93da8f8b4d0cafc86e312d61f140f74909979e242458d421dad721aec8418041141241bc10e9097079e27ca504c06f012927ce6ba821504424164865867312d607ba3d3c02319ce27cc2698b3f15861e1406b8b890f4e3d1a4f9c9750a7e3d3cb5c86bb210610cc2cc9791219201bc038847120de42e48658d49287527ae1bc813f19b104167c281051e450b06160946893cb39ec841821f20dd25d6011897501fa0eec30a809d32ed275e1dd95d906a60f4a4e8c641256d25d604e86ba92130a644ba48fdabb62eba469d5a32e9a218a26dc4d309b62dca084cf8522be042475d48958dc61b2c427c5df0f4b166498e473f81fa1aea39cc4f70e711b6602380430a69192e03680712aad173656e95b915990ae627b82b882ef4e8c2b7410b82ee042a15cc733057116ce9a790ca8b6355d462240af86f202ba0add2c502b6096a258c0d70961162e00f801130be218a298d80504bd140e86b9071044242120c4c1891ca239d40cd8e7c857b173c15e409984924e9c04c80452ee9088e84b8e7b044641ba258c0d917bd04de0d6813687bf3fbc772818b20850f3610e8ea6857b173415e838483975c2c0ee410788b6113c763402380460fb408383cd10fe072c54983df03c22a1c521809d0b650f7e0e583ed1512041c01183cd10fe2a4c2ef839b151617fc6948885110e49143e895372c8e4abc52b41cb820e0fb40118d8f039612c41ef41cb8a62072c1e6c10707da16c42ef8a8d0a0661ac54995230e0a2344469886d0f4a208c1e696468a070fb42d88a8d0b16041c011864b145a36343018d79110a221c92592512a462a4cb4c876f0e1e140c5c2464b8b620fb45448a8d020e008c0d58a8b0996225454996990ede1c3c4e885038e02140a2d8c10707da008c30b85b107be5ce425845b18a62177c1f680230f3e57642d884d318622794aed45b18bbe1804c4f8a088a63041c1f689d721a90f7e07e83ef1eb5041e01186170b6214c41f680230c2e041c2ef8a8d0b160f7c3cf8a2d0c021e2c70f95db0bee221453b973729f50f7e1f68107151a162c30b873f0a62177c011839b2bb64a6c53b962d103d041e29883ed0046185cb3883df0f1651a43878701296a0774b788617311e192c08343df8a6209241f680230736185c2ef873f253637b4b1696f7103e5eb41d083c10c02275c30f8885110e492c92287d1109e27ac699969307be2c0a325c4d309b6317a298c0230a620fb436c85df14ae63143258a8a91f3187404288848db30fb42cc86d909a631cc5de85d90c02576c30e8c31110a5764925871716091b661f685990c4222149228d170db121ee70f92cd2cc5214eafa87db81c62a2a36cc0fd1e9e0fbe36c83ef16091b6606c80db15a119ee239804708f5140e124839b28e6096cb7b86e11bda07ac2814677873649f2327c5bb2ce916ce0468e888b635f343c54531af9a12ba287c1ed0d6219ea260c4090cea5ab2258d0911b1a59c437290d50db21b6c0868d3905123d6a0e5c61700465ce42f997cd09e206ac30a879f0baa1224b5183a10c2a13c468f86831ed6072c0148077131615dc2bc859f0e4627ca257c6170f15083e1c5820f07d663ac1df817d09610f3605b858b1c3e16cc28783f1094d0b96ac48c4c841f5d245d641078b564322011c023020e177c1078a6715160b945468d210bfe34a454481e10cae2a4a172c5ff0c9e5fda107c20f11f20b92107c10705ca17fc10785df00460f3453a865714d60f9469443cd8bfe07844848a6a85cb041c6bd8a6c841f041c17284af041e221c44787d1105e5fdc651420f895e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221492280230e3e017c30b860107661dfc365812f219222b42cf89e0825f188444292452a6e221c92880df0bb65764920813081bf166406f85db0c06187c44292452496588c92c80d5025e23f425e90b931724322097c5db0c06187c44292452cca1c8c92597cf02c2588c06a83b501be221c47787d11282591cc448907016e34fc09240df8c06176c4ba405f8b3204bc011871f0c4222243e5805f01be06f4161c3950bb60b0c1dd861519ce07341e9816106520c64c38850a8633249c59b42c3924e2b3a0dec621110e49444eb85cc81bf008c38f812f00be188444292450bb60ecc98e95370d96037c1dd8615268e082c45640df924e2bda02fc5db01be06f4310888524965f3cb11805f0bb60ed498e910b0d0a221c92887d1323a058c49f80c0837b64745db40df8bb60ec45a880df0c422214925932b3176221c92887d1248a641c98e868513ce64740b1897f018104be2cc812e82632b9c95d8b28825f04c4011812f248257643108885248a54dc6b78ae6825f04c4011871f0bb6188444298bb003a0ec45a8924b2656180c92282f5320e243492c86cb04e224e4a519081037a273c4228621110e1f4444283931c8e646440c812f0dd60b0c3da41bd932a307a098d5d90206188444392510fa21c7c2ed8023078614fc0de834d0b9a25043019889323255347239647260202dc24998e9103a0a8428286ed0262206c40041bd8c42221c928871f004622c43018621110e1f44442924500460edc38f8617076a5994a7681bd0e460ac418c94a30ae6578c2d585c30b722504c8c98891c8e1bf498096dc928335bc5d348b18b9a2b741ca89408d731ae424648ada106433c135906e90d335bc577471f8b32008c38f878513d2185c526417782ee15b238fc0230bb61e141cc89e9131e1dbc2cc85c10dca1ba4365855f0d5e1ac498e86dd0e3e0e8416b970a8d731ae41c2450bab5e2792032c0650a15201e1c788688603164c18047ed8cc21fb228bc3b70a2d1fe61df88b0863714fc18d431986324bb23f8c05513251ece03587f08f33040c44a45038a0662aa346c38b1c5d15ee1d38de8802b15ec00a450b8d1a1fe226acd4b2d1d122e1cd87b287cb0e941d38ad280470fb4011426d93ba2b42129c3930a16221a107c5ff0b3223e2011c20f004631a458184b91775008e01184cb09b213541078253177a317c58283b50bb616643d295f50d9603541369085140e1b8a107c20f17760ecc63482bb8daa213a107c0230996176caec82ba8047177c011820f074e180c30f8885110e223c92587d1105e252c0df420f80460f9410788ad15a5008e1f2820f0c022eec56883b50bb64c7cb26861f0d0a2214443924b0fa249440df816502c6008c5e2894301831c9405dd6472a9a030405d86bd0d7e1f32011c3e5041e2eec56886010bb6187c44387d1076a221492581bf02c605945a88943132a2e6401190832f9a040c1508bbf100e122c48880dd01821e624a5c38b2476063468543e58bbe0f94107894b0bb62c0c25c8c689297252c30089758c3e221448690829297083c300861f110a4914a9b8b04927b4cb461748a587360d54279448b8c06176c30f88870fa2221492589110d8603041ac8b51037e058c003430daa6a2b82107c30d114a122c5e785ff0bbe0ea430f8e0b110a223c5ce9245105e083a456c5db07c922962ed830d07cb18041f2861e89170e942cc83490c42223c1c59680861b0c345dd8c690bfe177c245461babb22ea2186c5db114a2ef42cc85ff0c36221492295d90619122e2cc848a914b57642cc85db057617fc24547778d060732291c645024d122e1d986d519fa1dfa186c6011296282a15dce2d1861094e4e68a88843b122c12940af821e39d202ac023015e0154aac40998492087202ac0230f0a02bc1248099072e185c29192c501a2352c12d805528d649047ee97ed127a27cc5ac830d0ba65c9202ac023015e148c6a592c501a20ee4124826501320f0c3bb82bb2f8a1e7cb4797d1272a5d7c6b39635257e358c6b886df00aa1434347941c8577008c04c80af0a461ddc1cb824904b6352c96280d10f0a0ee445282bb2fa227ec14396c511590aee27881ab0c2a1c441c282bb026e61e4c2e48a58bbe16645e995db26f65be45424777872e092412d8d4b258a0ee49d08b7d0dbe3a8c29e946b06a65a3c16f8d811ace35f46678d711a5a00bc452452380461e140578099112a1ddc4ba95d911fe0ee430085232d8a08149ca92c48a47148c5148df913a525d6183946a8eef008c0578895077209241cb87772f8a240412d4777804625d4057c0230eee27a404c8a0d015e49042cc897d13f61774c8398d70e5612e453e40af815e2836011877713d202645068601146e166430e888724a2285451784b9155a56e45364a378bba2a3a517ca632b72294a50aca292b7228ea4fdca3b2aea2a12469ca3d0daa29223bbc77700460e5cc17809f06e6234cb5d809900461ddcc1783b7077627ea469c777004660bc1b9839730b2008c3bb982f0776026438e8599142a180451b861d26f62214443919124a224345174857ab5e234a3bbc09900461e143bb8857248227ee2cc8a150c021874442924512fa641ca9b872b14f9215e3bb80af80460e5c0d586150776339caec81cd07a6352c057968e8eef026401185990f0a285438e860126f6) (ReplayFast.packedGroup 6 0x4b6c3f881ab2482142c2cfc15b060d142e30085850bb618644439251110a4914285811d2ee62502285d773145d0f9e1f387f089974b741ac955c87cf176c30085850c3a2214922950f110e1f4413683e7145602fc08e891115fe27a457c43e78bb6180430e888724a20edc92092db142a136408e886885432fa4a9b8cba817702ec01182a107ce176c30085990c3a221c3e89535110a491407883c10356132cc0492e889e75acc38044cb9802576cb38839b04924ba461989b70e010f9e150830d01750c6e39d822e861b374c49885c701e20f040d58b7d25d2263403c86db28010a8605d85db0046180415085990c3a221444387d12a6a185cb9c85990bb60f9c18d826d15e22b841de82490916445418643e79612576c47b42a18542372c44385db04da0e5c958850a8543008cbeb83b90c02176c12482a10b321874aed8885309a2bea150c3970c0223fc2658885110e4bdc958859e84db0ed46ea40bb8176176c011826d0c02166430e8885110e49143e885db2a6a605c15097732aba2e641ac97cd0d862efa150d81711e62f02136c5db0c0209b42cc96670c3a221492285992bb60a8430b8c3317662bec2d98bf284db176c30085990c3a2214922966709e65dc4394977304da0f9c56645b39a4e24343c289c689e7185c2798b091782300448697cd12d113ce3c289e91afe169461081591aa102ee01180bb0e76176c2cc86012bb618744429245045e2ecca9b8c4e85435dc4bb98ace8177008c05d85db0c2e18042cc96670c3a22144438889248a1e842d9835907660a843c58bc517322f041cd84f30e5221f4194958d31190a863e881b7016e0efc081839707a649041948ba7174624ec5cf95ab311221f436687030dfe5fb4368889331d2200c15045b38c02166430e8885248a599c3d2955d0b66660c63a45b3a4822e8c36a8c1a81831ca4c8340bb804618042ed80bb111a221444392450fa24944a9a80c12ee62b4456e85b30b9903065848b330b662baa05dc5db076a375406085990f4a599c30e910b2b961a1444387230e4a05840b181650fa249442fc80bb11de320a060c5db076a375430f964d263e221444387230d0a492c3e892512f9e54d40b0816302ca1c9405d88ef134e030464145b3869a5c3a05dcc2912da02ea2cac38d07521804c8988a90ea2209c922925110e663aa011c02300a90ce6a9a8bfa84a738b4617413787da2c0a011c0230b2a0ce47d181370196031431a85df066e249c49c82528673008c29685df0c020ce44464595804616547d180cb018a16cc31ac3c101e2218a2d9c0230b2a04dc2ef89070c020cdc30f8927110a492c1f6893c8b2b177c0118249120e0cdcc8f833901e218d4ad186cb2d4e35cc6174339920e008c30b878b1b1a5ce42d9881f0b2a0ce249cc3b50b321e9425b95f4920f008c483852d00a9241e0118337120e177c4a989279c5a2bd2483c5df0c02254430088ff25ee23f6b338ae491630a9c0f197ea911f13a4425433780aa0cdc30a8931004521163228fa2903719d4c904801877a4e2219bc33700a91c7e07580ef005102660a98098861b1f445869715061916563018885110e223c92587d1105e4cb42ca894b247116561248c37309a0d9c958433986aa211219bc8010e3e008c30b8337103621143c58fa301961654b3897cd067210444584595866e1c7c40d85db0c0222344428887111e49143e8882f0b2a611c18648458672429240dc023066e1c7c400881b1f46032c05b86030bb62114b3897cd082222c44468885110e492c3e897cf031a06ca458d09d2126125484b48458046259c55a909d2fda424c24a8b449037008c30b878b214a211440d8884908b180c265481b8492492c922984d2f9e38ac0ca818d03220a148708fc51d12371c37348018e3e0cdc1aa471f80460cdc38f81370c2e5ce43c58d8d214a1de640f892a8e3f04dc30b97390f1636342e1c81f06ad04de3ae83bd04920e7c7d18013019603140778029026e042a2d9c357125642922cfd66715dd14163019666866f008c19b85050a1718041dc85db0492132c4428887248a1f44a9a850b0b2a5f1488a958915fd1656ac48ade8a175f5c47f8aee8a0b008c30183b90492132cc2688848997176c446433780460e5c2cc894d0bb6597218ccc5900510b0e3c283990ede097cbf1825a8577165430c41bd8c0233f43bc412f82ce0cec6dc40df866e0f5a02fc37325b5008e02f802301be04bc5e78bd7302e2b4c3c285ff2aea2eb46bf9667173904be06f805f004604bcc0b95d90b66312a097c3b3037a1e1415d8601163655d40978c44837b329c25c8b20825f35fcb338c1081bf017c01180df179e17fc2ee87630b321874aed8885110e2eb4925924524a206f4be796652b72058439188ef1739037e02f80df2bb20ecc2ee812f04a738b462240df8046017c06f41318daa133c98f40df8766177406f8b1b025f1b543d240df8766177425c85992aea270cc8395cb188a221c391816124a223bcadc8c1080bf037c02f871f099604bc5ef40df80be1c7c01184cb0bb604bc06f95d91c5a314a06fc60116521664b3380df3176641c3048c1e825f166430085db04a6187202fc05f00a9037ec8e8c5280bf017c38f8023025e037c2cc8130837b4944aec92410b9904c62ed86010c3e22243e581bd24820b0a097c5990c42)) (q (ReplayFast.packedGroup 6 0xac41df96792e16092c1f2864d039607ac7ee872d29661a8418e41cb80be004c1df81ab073e0ac4b8583e50c9a1c4c387875d2cf2092cbe6825d01961cb419287af0a5628840e5945922321b8a404cbc30f522f8a3d7c6970f5d0c9615882e302ae52cc192831c87cb1d741cf967904960efc15897cd252616ec2dc83e503d61cb40e880ed13d60b7c4dd831c87cb0974a9580cb2662073213dcc352d6e2112009c2c300265ba402f801304f63e8cbe680b707ca2022422c7c118a90f96aba8c352d8e2232009c05f0026490413d432580320c92009c75d0026207c07787bc84f7017cbe696fd101209ec4c680b707ca21124c6c05f2f9a0974a668256908b275c5e1480996162cb43d4c3a90f810f961d4897a84f731bc1f28a1a80bf09ecbeb805e8f0317a4bf5405f84f61e044f4981700be2e945fa8c2315da0ecc19d85930292059c3078db880bf1e143b789e930320564c0b87a91012605c0a3898f00be175c57e898d2a69017e395805f1fc520264e78ada8f030b6c13d45e1801a055213dc27b04922114786835111ee277a13dc5e110122f0c6018c35071e0aa41d5832d0e5631dc30586d50f02236c407827b13266192404c5e1101230542f48bf506660e7c3ae95751b9223c45148aed184e02dc2fa81ab0c2a13c4a974995aa5a1752404c5e12d6e28dc19e8389132a60422f0cf0d101226e45e18c0318de2c2c63b838f028e17a41d9860b0daa282c0dc80b72bb2097464081e30e5217843c08c7d11b617d440798232525282e36a860b07661f3c92287810e5260fa4dcc3a9146e26e459d8825010a30724dcc3a9146e0ea4c088825248a54dc4e38ca4901320245e18c0318de0e3c0a385e9141606d2404c3a7146e26e47868a2f101128de5ea89c7174928be1d389c6901306ec6528c1517aa0e244044a2998462e941d287c094371f0465449df82b2277cc378fb4911b25ec6244845802603bc42287bd111923de2fa88f685871e1404f805f80be0b0a50ac0cd025528361d48dac8da3181c3684339986a320430397cd0671282e3e7924b265631da3b9c3b50e521dca503d1372b76464a4fdd76f07d527962f28ccc935326a4bfb49e198b21ec24efc159028e3ed24e9cdc917211d463d884068b5f0efc28881c913a6049a0d1c147034616bc3a849dd97862c2c4ebc4b918ed1ea619687a88a73287c3be433998fa320429c84eb067126ae2c489aa8b5f16bc3e349d382e61ec24e7cbb519d62e923d4c34317e90d6e1ad87a8925f16244974407894e12a4203848900512736a0f8326938f17a470549b9897230724c6cdb118a120266e8898c84f7203c404824304f526ae394951d2ee5269e39d97190005265641292452a6e61124c9c38f303d09ee1cf827a924f0a5c493498d9a160f1c1d28ada83b313ac2bf8da083af075c0ec88188bc3120436a85e092ff181c39495c72b3917862f087292a3125b62a484c6919f17c43c3862e8b6b120430583b512d9144e27585128a9f105436a85550a9e05842da88cf290d25f63228975a80e04aa493c347078909be137882491af557446b892692db17844a5459f8356167a4b4c1412a4d1dde30a877690df17b429b470b8e1621ba4a9c3931b6521a6434842892a34c64374494b89d633e24a1c3a91bc12506be39846927b5c7cac849398e52181cbb988772b392296452882692631f3c48d49278afe606a486c2b105e1241e39589b891fb432c8418237212d23de1cf87752f9a5f92479c2d72fc923be8ec921308a23b9a454d2fb05e66282449c35710020d52434cd8710d1223612483bd13bd21a634d92f3051d217e0b081228ea31d44a9a46098c1254d22d7c5af24dd1cc62c28601075e1cc419c85af2215200e2ef826c89b306149db44cb9a7e097219cd50f02da1362129c59910bd04de1f685df017604dc4018339004621a43ae990d110a491426582532ee60ac47ae8bba8997008c30b8585099521a619c8617321a221492288690f1621f4439c6cb0dc921a6c868887110a491492887d12a1e1ca4aae977306b206d40a08869189623fc5eb4869a4d21bf46928958867321a4c8688870fa2605c19c4869b21a221444392450fa254d460b977307262feca9a81b7173a02dc9624803826e02ec0118c6d004602ec30085992bb6599c30e8c471826221c158834d072a5554c0b8cae8c13051c1a19796826f177c43486090b0a008c30080bb0c2e200c09b84cb8f0a132a434c6090176177c09b886904da249a434c0bb0c02177c401839510d2348a09bc26d026d21a6158990d110e185c3c58395069a55541368b2090076434442924b119223f2304c0230c0202ec2ef8c6d004602ec58e83b50b32576cb33910b2b96311c3048c128ea3051cbcb46d182da1cc4ace46cd87e63f9213dc25b04f61dd231ac39b2cf1186604396a48bb705b40b48a2a8b9b093c40045b3873609244d58f5c8a171e5c433448b8eba207c24585c12e6d02ee1f680ba899721fc19543e7839a0efc53b40bb804602ec1f382c50bb618042c286170c3a2214922950f110e1f44b9c850b099606ac2c28a772a6a0efc3948a6724ee286a285c5db0c020b142c2861d110e1f44442924504da132c51644d98e62562a1f3c0bb07ce0eec96d850b0fe2161430085db0c3a221c26c85f916ad142e3f8802306360f9c1dd839707a6) (q (ReplayFast.packedGroup 6 0x221400e8c52841f094405d80150b32008c0af85df041e0eccc838d0d0e4e1c94367875c841f083c5944251826e0aec7cf825088bb038c06b8aac873b02ac01442bb84a202ec1d885df05761664afa80d505450aee2cc83b13122214a128c0bb002a0944584845d074a0e742ef838b0792209c41687d11046633405b96e1162a0aec592439d965662f41ce445d852e2b1a1cec5d9164a224447c42c18256419c093425180aa0e6caa180cf0496049caa3812a846709b43f8417f82be04da05dc0bb002a2b340bf9771174505fe05d8015159a05fc09b815f174e270c44387d1110a492c2cc85dd0c0624ec29f83b50f4a442cbe796230e4a05940b18b9f01ba12ec44c887b1c8e13bc0a2879a82ff02ec00a8acd1f3e2e62085c19b032a4dda05dc0150176166409b815f0bbe042c301991d0c3a2214443924b248a1f44928801d176e24fcb1197cf24b25994b238e4724d25534051816502c61ad43928727006a1c0c3e6410b8bbe16641ca8add0c0238b430e88f5159d02ee00a823307da185c56880bb0b320b045e285dd138664744438ba90fa24944a91964724d2391c5df80b70dfa05042f987af2dc24c44255957d0216121c2028407142205fc12895e3084e1172160c05f017508ce00a823321224354c4c8f9f058108ce00a84af073a185c3f8859900aa5f342d28621110a491407e8f511ec608ca1cec2c11f3e289c2698ad48583295c2698bbc84670fbc52b40bb81762eea00ac2c10c2e00541199817073a2e9c09b86010bba21ec5d085991c5a18745cb88872bb21eba1cec137248219fc25f423385820fb45cc813704662f042ef8601321a221c4358517178a0e74bbb8ce30dfa5afc5df45178bbe2f04c8688870c2e21ec3d78bbe8467177c2cc95db0c3500561608617002a08cc09b860102be2e9c2ee887b174201545d18809321908ce119813685cb35fc39d922c846706ac30b815f00aa08cc1728a630b0a1cc45db834d0bbe372c2b4888711120d643e887cb0d8606dc0da8d4b17ca02dc0a085172dc219342d4809d0c320d2c7cb42e58bba185c0af805504666434443970f069a12fa00ac2c107da295c5cc8055058a1ca41728bc52f9a0052172c137058a1ca42cc86170ec61774501878b0ad2643437e870506b2221c5df87d105ca154a00acbbf177a134c00a484f88fe185498342c181820b041058136908b62243e448098f5e221a3bbc77718f11ebe2f987d124a2391cb239269028202dc37e87578952172c3ab4777ad5e31ca3b5c1f3140d1d5e2f988a70a751c3639489b48bff1ec409544cf8bbe1d5a1bdc33b2b0d0b063b582c085cb17ccb4a83fb2dc2172c4b4853a857717fc26782ba8583030417283b3026e177c16042e5826e030430b82e50f161c32172c0c10c02177c920837b0b3218744428887248a1f444f3966305c90dee0678d1f024e0dec2a8476b8daa0ecc42740c1818216143f840c18fe2177c060475d8c02177c30e888724a24c741c987690ece029449046c58cc61b123abc58301811c4e05d8c168037033cc63801a897f1cec25f80028e1b0e6c37295430de71ba412693ea86f70064b70837a8da305cc7b542c1841a5f341ce80cf28d2006caa194712d520b0438782e1049a103c5c186af0b321bca33fc39b2a8608341b9824b0eed19361bc839b2aaa2d1a07cc58301f117de2fb990c81f317f407c45f7910a49147b14569b21a609c44245538c2e16642d490e08a571ad444f42758e0e1d5c45f88c110e249442a941c38762070a11ec1f704ea19fc11e445d894e4c44202845c85af0b5c083c52b020e23ba295c44908aa115c76543e5a1b23a040cc8fbe867301cc986963c864b3ef47d081931ca10bb677398a908863b5a16bcec91dc909ee028840c83bf01ec0c1413b8126024401440138026057c00985f728d2033c09d81df04ba0de41b9824b05ae5f3410682e105ce5bf4abe84a90b9609ec192872d05d90b5e009820b819e0974bf694708277004c02fc39f019e4a6c00d9543049651c4bf697cd0256049ca6480910201004e1cf875d00be004c0d5813b049203c41e0811125360a2cb8080cb0c8a01e438688f30b7263b209dc013302e04ea0e5c6d110ee5ed209dc01300be0e7c3ae96fd027621fc3b789b105ae16ec2dc820d03960d5410582ed064a0dcc12f80c50d0604fc42a43258356264413d824b0d050bb639d85a5125e0ce462b8729238109ee09f855103a1082ea6a93312266096a0e5c20d2cf2092c0e5820a841b032cb48420b84960efc2dc85bb0e5a27ac07681d083970efca6a825d01961cb4192413badfa017cbe681cb06aa09ec09d876b05ae082c0f594d505da559c2b4820c85db004c19c861500be0b5c1cf82ed06e6097c06286832b6e2152176c339002606ac4c8824b0d060bb219cc73b0e56169449791c085db1ddc176420b802606ac02f839f0eba096c12e82e92a5a032c0ab8139266200642ea820b0c2a0bb639d85a5125e44ea09dc0132dfa017cbe68809039609ec1aa839f252654a42dc85d703d60f94176837106f20acc12f8551016e03140e888630a5604ec19c912f052e274a1f2c05f2dfa5f3440481cb06aa54a40f592930bae09ec1cf81572662006410583e506e6097c05b852b2dfa41aa295c1f311e22db21f2d2930b72073400941cb802606ac02f839f0eba) (ReplayFast.packedGroup 6 0x59a45e287cf2fee301440f9575186d14060038c79190a541c2ee8c830b4257640038c79178a54dc46e87a1190a17bc63884810c16175c46d881d0daa30dc39585ed18fe05242c9837b0a02177c95689d11fee47a402886328bbf37348f593871ff117760038c850bde31c42f685b58b2a31fa2aac1690aa916cebb88c828b2f132463c4595800e181c64285b5161a184ca838bc507661b540e58c37077e07340b087292a4256722c6c75f0ec20772057d07d015e3c422c2c3672675071e00381c68b07001c4d34517852e41f2252c5ef0949144ead295368a0b191409544d38c1e59f225dc4bb15d21c1457744bb8e0e1e9a258d0850e9a421a1f6c74700050cfe0038a731472250454142d7800e303458b89411881041e16b8107067e23bc22691e4867f11648eb42c7800e3c32084c109021a04547244271800e319419f8c0c84db09b45c78707169d09b6382870916a909660038a6114725e04555425398be2ee44238c5c8467182c48741bd800e27720bfc57f26ae144a09bd79d0ecd0386197984281bb15fc28940a5800e31da02ac3dd117e2304922880f004f567c3be401584920e6c2d9803b04b1001e02a8015004e04dc0bf8027002a001c6bd852d014a0fb460040078bbe03742ca8d7b004e180406e887b0726005409b80a5037a177c081826515c22ff45ff861f03c206d4b238bf9028a050c2cb80072cb503761f68015004e04dc6bd80dd01c106f65758f9f180105fe06792c4804f009c0bf8d7b004e0054beb85df0fe21c4c136873115de2fdc08ecd4b0261009e11985df0b2a1fc41198027023a0e4c2ef81bc804f1fc46bd8a670b0a0b1c01342338bbe35ec00a87f1026e17dc2ef8c0504da26bc25841bd9af625745fe85830e52134c3b48a03115606f20bfc7f10b0a05fa003d24524960ed4b1197cf24b259940eb800682ff00543f88397129a5962098c1ab077a09241cb92c5070a034406482b70e221f1401440c7af7661b4bd940c184920ef44db8701017709241de92b90132096a02fd29304925f9200ac601002900761a19754802b0074b338014803b00746bd80ba803b031c060801d026e017c0bf85dd0466029457581e1026108ce129817f818e00741198aef02fe0fb45704233818e08cc50982708467031c09b815f04662ca2138cb05046722d4af3413195c604c4573405f8c02031c00e805f046621ec57442338b1a00943e781d9a48a54dc591405f818e030400e81370bbe076402f8aee83b30ecc30095e71c161f444438e1f160e057c59740c7818e141405d40c78c06007409b83b103b2177425c839304da21ec11985051836078460385970a2e4c7430e991d320e57d40a18885110e09c406342338972180c00e966718310766301801d026e12e40ec9667183d07667cf860302be599c5fe40c1818208cc0ec8add04a602ea0ecc2330182289c05d87f11a362b444f4815f11020762258cfc915c1094e2ee860104a509a634282688467177c11940d79476035c56e445d896211721f7c3ef0975035e06d80d71651152e1a9809e88bb117453144ef8fa61f2c4c144eb80da060a0ecc1d917a112ee52b87db14590f861dd94e483470d0c0d141c9885653ac03b81c881f313ac38540e180aa301206ec0cf1f45029606e85850bfa03842ee861d110e494402a81370a7e123c30b87af10f60e4c934954d07c21c0c05240e19f92037402a80e102fe200c57740e19f92037402a80f910062b8206ec1371f921e9400a4007800e12ec07080dd10961e6c2a586ef09dd202631e863f27591e9610580cf28e507f601881fc880f17cc20347518be61d423aec37911e5144e2f185128e730e94493472f8c1a36ba392c5e52d7d1bee30395c8820f15e408341118356044236dc0bb1749007615f801c89f306b427c467f82be1e1440d84088cef04a43dc812a8a2f180c28b861c87c30f84574464d911e254a098c3b30261188692592450ed9187e3e787d124964914443876d0c3d186e34f94448b9b411490b854323fd1666386800286370c6c16444d9abb20b12257c0b50b3112160d785cc841f46bc2a691ca814f0c6c1624055826e0e6c15f801d0492083c30b95430fe2015433b929b247e352c24284af0f16029a257d67104920ee4be288ff2e02240417082d50e7634ac2e786fb0e011216124923f07365ddc671848b05c20b9c2d284d8814f12bc6c68800814b1874442924b110e0ed498e910b2c465f3c05286b50d0a1cbc2a58865113212ec05384848bb30ef41028a208a17081c51040c78d0a1c9492883932a9a49a405288190cc61ad428540b5849e03ac24480c70169166609d8129025603bc3d84219895e26220fec05b04325a740fe45698f62129a2a9d3691e55145ebf7888689e711049014095812a61fcbb044cf878206ac1249671073613cc32943e387c62492257c53f063512ae821854d23e9082636d8208866f420c11690ca8577240482d42518e7215ba107c137057e1e7c00e407f9a8e39aa011d3b900fd007600e84cf01750076011801501760944300817f041e007409b420f82fe177c599820f026d0076247801c841f21ec59586170b321ebc9a440238046123c19b402381760944107802302be00762cc83b10c0600742ee861d110e49449348d0d320e1bac36786d30eb900762ef83b10c0657d430e991d01c6)))) (q (q (ReplayFast.packedGroup 6 0xea41d986ee8d9b1cac49f467f829221c22d5c0071242164c0af89530bbe16ac33f86cc8aeb15d489b426f9a0e0e341374a7d817e31aa0a7c14f0bca243a0a7c38b2e5606d4440814f121d29d64d88969131a0a5c3ed4a1b874a286a539d04b1dfa062c7ff4a71a06a3aec0c991b094df1adc2544a6794ca10fc7794a6585da13cc22a843d1db513ce22c845709e50bb617698a908b611148fb4a61a1b63a0c0c990188f3b16ec3ce48eb86ae23aa52fc34914ab2afc59c84b916cd294e1a48aa891d724ac475490b9442242a486c39b1219293e294943c949b51b4030840e908321048d645b382b216ca51cd01714723a0251fc52731e928e60c58fbe946f2da4b5780cc945f1cec514c219000515562aa930094370e9c55d4a13833a404a192c3251426062c0cc9012942739f40c78e6094231544a43499586fe26522dec5bd2935283e2de948c941717bcbf0958286b7164c1ad4a078686621a280cd570a0119362f588250c9a209a37dc6fb2ab924f61d4893c84eb0d0c13a4a03904a13c42ce966893ff1cb4c19802893c7557463a49ddae1e209a14fc729053d152e2a3854a9187575445fc04d02550d6e19d835a89df051c2778e4684eb181c394858904e9178e38285e3118521de2ce8a0e86b71cac1d7870506f655cc1ad88be8df721dc37d48ff8c221e246b44839828e60844ee471f9f6a39d431cd7e72fe5174ec1681c70db51726b4a85c50e410f762c483dc86db23ac73081971f4101fe1b6807f033a066c727436d9cca40dc0cc8fa680eb0dfc0d6836d03560ee41e1807502061c7c07796312a2600acaf883d30092013425181830b925d941a6831313c61edc14685c10b9e578429a859d13fd17266c08cc91a7a142c69d44a39a5a333c0c58d4c80eb0db41dc83d306fe06b41b683b9112a57c412d80d10f665f8c3b88d2b00e601d403b863911fe07b4bf184a30b921ba43c4850d107117262e485cf0d2252bc380856f0e760ad2251c5d30b82128a31cd5f101a20dfc1b6825b035a173c13298072fda07bc0aa89e31a1e19643db8d311a8233246708638907306ac41c96391059278e6ca89e3001a1dc24ffd4e104ca359c6b18d710d1e01a436f95f91aea1d843e284d1283927ae3c4951293cf1dc4b1449e39b2a60041becdc319e2335c1108cda85d30df40a982e892e3427474081971f7d16962d2892f136e25c24efc39704b5277615481473091275e170835684c319c4374403b87360e146a9803b01960da413049d3871a55c24dcc46f008e103a285c44d1371004e1de87350a15001e0038012926f001c49b483f800e20fa4e7c0071b39272e0038df49387001c6fe4669800e19a24ddc007169926e60039620936f001cc2d49b5800e5ba24d8c0072d3d269e00396fc9333001cb634993800e4f424c8c007150526360038a609313001c56d4983800e2faa26fc00709bd25ce0038cb092d3001c548495d800e278a4a9c0071545139e00384e689cb001c272494d800e2ed24a5c00717e925060038c48927f001c620493b800e30d2493c00718b524960038c969243001c558490f800e32a247cc007165923d60038cc291e7001c65c48ef800e326a46bc007190122d60038cc49157001c58b48a7800e2c7a44fc00715f922660038aec9123001c585488f800e28e2446c007190922260038c6e910f001c6324885800e25ca440c007182921ee0038a7290e3001c6114865800e309a431c0071805217e0038c2a90ab001c5c84853800e2d4a41cc007159120b60038b609047001c5b6481b800e2e52401c00717191fc60038b808fb7001c52747c5800e2de2271c00709c5137600384dc8f5f001c65e47a7800e27fa3cdc00719691da60038c508ec3001c5c3475f800e2aaa398c00715711c4e0038bd48e23001c5f3470b800e2f72377c0071785187e0038b268c3b001c60e4617800e2cd2301c007193d18060038c928bfb001c4e545f7800e322a2efc007153517760038c0c8b73001c5e541bf876a183c6ab88db0fba59940df872310bd16d605f8c708b670d5c41c87b71f69165e03d806d08ed165623d855508ed16462c087ea8b1f4dec5e990008aab168ca66454f83163f12280c827167512161d48998819b31e40038d4b190a14042a78c830b3a31fc2f28149019a2c342aa9575097254d436181b3186e2f146028387016e0ef498196c5090a0262066c0070a0232142a78c830b3a31fc0668c67029215e4a8395d9178a30dc36a953706761cac46e80030f961e8495681a90eb211648674555800e3214280854f1906167463f80cd18ce05243e987cb0b1e2dba2a7c007190a15545869507178a14042bc80cd18ce181c394977311ba237c63c92c90f46153a280c591161a1404641855598f203346338415076a161caae88dd259215522c8c00718f214046418c850c26560c63885b5000e321430986368b1f0d2c2c84501800e03346338c850c22560c638850118fe163c2cb90c88a03001c9de8c84839716843089582819b001c63c8501190a16cc58686132732541c39085a1178a31fc2f2814919061b5430383b31296165446b81cb08fe31c41f88c3725ae033448945b38b66001c2808061190914060038c79190a17bc2f68c7118fe14042ca8c82825f164c0974501800e32142808b0d0b4217b463f85c10b7e16e42dd8c790972) (q (ReplayFast.packedGroup 6 0x60419f84f1262e18f46d292cf27da19ec6d38683141202d420843638a5a027219fc52f27da0d8c23d833f06260f16aa8895886c70c4c03c96c11b4a0614bf397ab0ca50cfe9f683130866210c17642ff838e037a13eca991131026612483b7072e277c96280c9013104ce13e8133059b1b6cc16898284fb226430b9861114d04ce38b87dd0fa24944099885f123625ca099c5eb257604ca0f0c12b02520314b0e41c38e561daa099c89905222202070c0df038e03840e1894a81c3038400e87630f16269c06f81c7156d038607080df038606ac0e3801d07265abc438827d0c2a13c430e950b11b61f4496e9647110202dc0f085f3258a352c41f85d50266174a13ec1c72d5e21c41c985eb06760ebc432955d02da162409b88db1bd61bf43e8814125ba591c44080b70be61d5a0e1d82d0039038606f81c70386226444f801d075e0e3c94798131196224439583af065e0aa4922881301c220643bd82ff1312090cade41c381be071c1da81c312961da4b4987dd24a24a3c00e41c3af0e037c00e80d9038e55dc947861c81bf037c44781c32aea26420e1c27d038633fa13ec0df111e269c4b483eb104a492c92281c30ebe1db486a41c381be223c0e18969134e0e9c1c582cd04fa21ec0e180df111e25a43c589070916264213ec1c301be25a415f833f0386269c06f888f12d20e9c1c5827d059b2634b0d875e84fb0ef40e189a701be223c4b483a707160f1c4d188248387070c13e887a8387070c920899084fb1e14c1687308387037caba888e81bf04c406f89690716269c0e1893d0e521362098c2cd01bf0eec95080df10f60eec96d87310bd64aec465924503860f14a84898d132209242cf89df02a604c206fd241003a070c4c8950911b649441c985eb0ece1bf406f85ab2a56054c1eb40df877626341d983c511ba237c40a87ff2eda0ca41a6899113861f6c0f980df2aa65d140b0836305925d2c06a875f0daa09f22d5d76d038605041a68991138600741d7877d0bd60e4c46d87d1037202dc49143d79eba0b54be243c5aa6e1d7a1d5c783142d00ee3de803a8527063c2bd40ff87260a4c1e240c7871e0e2c431401d803a031c07f8007059b25a41c58991066625a44e1893d0387182c3af40ff859a031c00e81c30756071c1eb894b01fe18721ebc1c7067a4a1a166c0c7003a070c1d5829d07ae0b3441643d7838e214a166c3a3073e0f5c0f182cc87af0e8c12e80b706410eae1cf81c712762244431838f028e0cb415483d70dde0eac16681e304b6097412180b70fad0b36154832d071e0b34bf8883887af26bc4b3888903c61e02059c0b30709031e00e8927018e2234199893710be0e243d7860b111a0966395893c818f007444680c71b9222d2126c61501da5d0a063c1c30c2e14b44c1801d111a0e2c3d78927066608ca00ec1c3018e1e1430b8927075e1cac00e87af0c161df446e88150676160c29683e1130605841eb881a803b1cac19d83af0e6224dc42f8147071e0aa478588b50f5e182c3be88db11ba287c3e8880f0f9600744d68972818f070c12698310c2d007642f89b7003a031c301424d8386001c12c8d27038e24844478149077606ac00381c71322349c3b796992fae0f5404f870f1386263412682e303ba272c37085ab0d5e07ccab586991f9d09660e1876f131e1bf42eb8259306222643f0d2c3100d09660038399013e0ca44f481590ede1bf40af97d704b225044a5894d1236051c1c787d310220b4c0f1825d1bda1da49cf80db1e6909660af80071322254c43d82a9065a051c1c785e932161f4c40882d10dfa1dba0e1c999134a070c40b82590c1e1f844c8887b13861f923f0d7d704b2057c3f08ceb0e561b6cbc0861c8fc325044a687170fc21e8ca8d876884b35f5c0dd81c71386096240bc92703861cc40e38a648387001c4938a65000e206c1ca892702ce544c4c1872b01be205c3f181c2934b27b400389a494cb33ac42f49edaaea266449d8991038e252c19e8ab6933306ec4f68a652aea24ec4c88999038e252cc08882524965c843b44a65800e1e2c4f6c785134b55d449341c383861eba496c72d13da00a231cce730c723eca419c93b1e16235a2bfc7050afe56a224ec481099a1272279c78907210bb61768a6509e6299c76c4575a5f24bea28ec16902da2bda1c8c0270772152a185c1590a3a5412075c6413289009e419802680eb5fbc46d4027861a03ac920802706c22262013d24104160c3407580750e46009c68c88a6804f03acc3980eb07220c3418580750e46232c46892451022599430f8707028e182c013430ba4820c261a1834b10a503ae00380eb10350c1e69a89a5043e3352075c397248201d41dc83d3062a0c2c0758153300e57e499c40ebb00e4d0a03ac2492ab251ac1e8830700ea0ef40758309121103aea3583d1060e03ac07783bd01760a1c4968326860f51ac2ba8a9b060d2a8eb8b92688aeb0c4c5be45718aea3a6410a8570856f0adc322422582b21c7411243078f7a0c1a54dd46b248256b407789cc953360b430b4231953208c48878237225508c6118822923112a668b191c3045a446a54bc3bd2ac52a56b7c881a939b0ef44e64497892e3d84a4584e695232a5c6d68a86922f014448b4a8f8cda079a028c91900a2494a2c7c71d02b2163a542c71d02b22f4c9bd8fe09507) (ReplayFast.packedGroup 6 0x32721c4c3d307121f7428283951afe1cf40f883d7115514161e985dd305a17740a38603000e057c2ef85f70f8a027405f80871c82397c280d8510df10e263e885010bba051c012990b0c0617a41c4450187a635fc0f883950e7a55d445543d38f0a180cc1696af0bba20fc49283950a021f449288e4724d2050437e8d2503e21b34aba88ab07760f4c2c180030f8a14b427883e110ae27449978e1d26861fd4b6a45018f0a180cc1685dd11b64904300950b03e10f5e2f2932c8713057c2fb433f800e0382190c611067d09c640f8bf8834f55d432a81f082c70c8428081a70752058c60782711632183c1c58ddb179a241c2898b7a84e3069c0b18271191a14041d4972f053a2dea138c321034e058c60785010f3e0e2c5e688e5104a4914a9b8c9482c70e240f885eb071a058c1d4827107860cd43aa868d12aa625cbdf86070dfa05041629253191d0e262808163075209c41e1838907360ac459d8825104e49143e892512aba591c7239269058a02dc0a086fd1aae0bc4c63850487130e34190850107522d2c14e83c902c60ea413883c3104a209c92292512aba49a41628d572a910c8619083a930260e240d3816304e22c642ab833d13ca3262190d81507526044412833d034e09c41c4850102c60f0c7058321138e1f042eb85ad07ae02dc64c893d0e46517468f827f058a1a0c0914557875260444129245067a0f0c30789292cca155c2bd45018be6058c0d38a9d075209c41e18501152117ce0b181a7153a0e341e185d384fe0b122dcc81f03e106d66e482c482c7058c0d3d56104e1058e13881630752069ca368dad1931069e2dc8163071a09c41d48349312e0f1c41387d128da174c5898c890bce069c0da45d384e251b400d45b98b7209c40b181bf07520d246d689bf006916e60b182710c220ea46d68b3b140632620b1c1630b725dc45bb45b984e216e41c68dc9162a541c1a48bc9046632422dccdc9193909c62e985df038e20fc1e185f30c060ea413898471bc220942fb924b248a1804b499537115626bc2dc45f38752174cc09883e8bcb183430045d3800e180c300860b0ba61d540f845d38bca57642e945e5800e180c1c6827f11dd174e0038603115617f41e189a700690dee19d872b06f6569c46085ad1ad5171eaa881850e763d9482645ab8b8e48c42d592368b8f171c3a0874d2459171e9198743245116ae3a3922a86071e24a81425384a60b5eaba81f084a70b5c181856d104a123c1298a8715422912129c2650c1e261412943038b562ee41818a588b570b5c2b687cf1a9616ac2e3972b17f2207c5b1809d2749171e17a83b514d22a1c2898a448b570b5c2b688250b56611c54345ab85ae24c42b6c60f076a492c92297cf0efa56142abc1610e46048c16242d78c1e06ec41f85df057e155c4438b7507120b5c6ed882525ee16e22abc5df107e183c4f486030bce4aec465924b248a588cb81925901aa36ec2dc4513868e0fac412851325ee07c2289c1f11a960e2c124863507360d141e387c1104e2c4cbe692b116311416b9585f72ac25cac0818513104e20bc4718c8d24a21414b248c888a273234bb3829d16e1141664685f707520f0c6ab84c1aaba0b121ebc5f7020649141e185ad0bca3224ac887230e521cac16281f10c2213c42ce81232cd205f458743d58b020524b9186c282cb38441394163868e0f0c1d483d5058a32744e2838d078e209492283d7162a00d61c683a9078e209492292590c1e492cb3e857b104e49443e88e472a9a49a4b2386630dfe00d44fd816502c6028c39386b50f990f5e4779507179254dc64843d58e52181c1a38556834f05242f581a70fee322426083d511e1069e309946d0c6e0f142bc83bf0a22073492a816102e603a401483490a0a02040228845034d0f5605b825682cf05a40b38b5e87a3051c33f430387160e9cb968875178d0bae79d90332072264c81a42bda9920baa13fc6070e520d2449e41f1878a24fc13f8c2d03e22bcc1d382bd188651b49a59897187907c661d827f185a0af462181f1127e541c5d5838d078a51b42898c3c84ff24fc3c48303188617c413f4303927e1e241e29503060507c649f81f12ac2310a1b1c4810e5d07c61c981f1185a29e449f836318724b743e787d9249623543c483d117560ee43cc928f17de09241ea43d183e230b449f802115e64cac61d436386c62bcc0f88c2d187612e41b08baa86c724fc3099583078a1674181d6af187907c61d4830306c607c45794363857a310c181893f0c260e341e1934b312e0f1c61e8825248a557461f833f8b3a560a181c3c314f230e41d4934b1bc10af649f87830be224fc13fd59b078907c661d84b9175607c43d28a7883e312e45d5893f07525a4c3ee924b104a55846218cdf256249cc1cd8bee83033184b578c6681430c4c03c80a1280104c62069935081502d63fb8e47181d0286050833f27da0c4c03c81f106525f0c35186a10d3a0bb405a861502ea15b42dd84f1030209fcb94879d0262032e2a880cb025509fe373810307761854b9483d10f3a38ecb7a827f05fe0af20c0c6150c5624fc1d788870f82249205ac1610652060409e856d0bf61844455893f265a1f7c40a86cd0605028619f83131b4a02d405085c70c2a5e341a9835507725c0205ac31300f20cfc6d2813d03020d8c1898079027a))) (q (ReplayFast.packedGroup 6 0x1f1a069c0bb0106051c043815f02b62a52041c0bb028e096cc8587d30f96046c0d58397076e071c081808302e20a9c0b0811d049606a42bc85890b26034c49789e90009034e08186150b16568cbd380fb01a6055403b806b1c72555c05f890e84b7175c2f585e904b50a9e05d8147059e067c3e487d13216246c2eb825b931e25ca0b8c3430175020e0448087010606ec17a80bb071e051c0e383090fe217a405f891b0faa1f4c428881110da056c16882d3055605c49ef849d0ec105c61c7814712f20c0471081712c6d056e3838709103627a4401411d9a96096c4588384823706ac1cb83b70176051c0e3810304925f5c184811d1a96096c08d838503c6021c15397eb0bd6206a08dc249072e4b146a5825b02b61b1cc28804b13f2055472a40bb838e0e2405d811b07621b6c4298087076a226408e81c70c3a0c2408188810b3e133496286c71d750ec61d980ba823702ec0e383af129502ee0e3861d038e0e2405d885f10a6057c44080bf099a27a4beb83d10db626b406d8299023502ee0e380bb0db60e4c1e288990356187430580db0daa34144408d4b0762236c46f87d10f46591c72380b707a25b8401284d1098a130c427886481770e240e383c51132040c30e860b04920e5c95888db0efe1b2ca8880f3017603821e2c1c70c3a0e24b4987dd0fc61f4447081c7078a22044d692ab07a227a442f43c582be217cb2380b7258a0ec6a9b86da8713071c0638863071222644d398670c390e260e3810310c603846e495d910c905ee1e092f90aea21a4179817a865f0cbc215437b8dbe408c16b43658e520b22197d0232de24b8a190d82d0c390c36793811323750c165258a510422290a176c8fb04b90b6e1a58a52820b041408681131e110236046802485af11ec176802484e30984207425380f6408a078c30d099e374c078825302f205cc2914253aa0e00741e080f124aa17ec29685eb04a60ea470587551295094e419886283e306ac2ea80b103a106fe23b8181990e00920b7c3f30049059605889c882c7277498740558b3600960b18025110e060402a8bf919ee319c0df816502de317a0b2c163004a221c0c0805517f233dc63381bf0bda05940f880b72c8e1f3c2b69399160107c60b18025037e385444341bf804a058c44381810b3a318c303805517f2352cbb88b01035606fc0128163110e06042ce8c6302ca5dc4580956118ce17ac1c986070af201545fc85ed150e236c46e88df11c21f443e587a325ba591c62e80b70f3e317c2548bb916c611fc06d86d50c3225b442441bfaaba54242dc92bc80ab058c0128887030201542bc859d18c6181c39481a302c205b40b481f1120a2c0202ac02502c6221c0df8c6700aa184c0b18025110e06042f68df680ab00940b18165037e319c02a86fd03022c04129946918b906fe383805482df182c2f580550dfa058c0128887030217b40b28a8718ba4c2c95584810faa1f642db885109d2560424e4055804a058c0df8c67110e06040b780550b3a07fcbe695c517f206040b7805502c60094443859d03fe07c41c787e10b5a0ebc29c41ff82fa568c4c5884d27a90156012816318c61624394860703fe2fe41c78147068601520ffc02502c606fc63381810e2a43740128163037e319c63188870f06058c0128887030215e40df8c670e52181c0b7861310fe2fe40d1816102da0c140f8416f82c600940df816f18cd06fe0df8163004a221c0c081ff0642318a0ffc02524d2232c9228d4b0bd60e4c0b1813703fe5dcc0f88b01177206acc168270837f058c0128165150e4c2c5514181804a058c0c0802502c6558444341a7875e0dea0b2c1a702ca0f120d3c16503e2058c0128887034e2c0417b946d18ce3184a9188cb248a542c62f41a785ae05960b18025110e059458081a718ce0b6c63181bf03010b6e0b1802502ca5dc4580423b896a43020d3c02502c605940b7cb0102de5dc4631416f804a058c443878302c60094481888682cb058c01288870c26541c1df95d924aa4af49d98c6301d21fe4012816318ce5fec1068bf8804b0e2401083892ac2009205ac147140d00960b280b5071e00940a381b1016e05bc9628bcc82df059405a80252a6a17a464697f719320d0c0a3816f07120ec4c438c9d0f1216743089660816b069c0b78165071202d460782db14d213cc5cd8c0701c608ea16dc1a702ca303c05a816f0712301c06c823baa761ca40df8c0a834f05bcaba924103e105be0b2816f1632598c589802515c60e243c49503065d05960b2816faac20e220b2c3890f120e2416d950302de059416d823b034e2b8c197cd7f0b8d069e0b287cf24961f441c488c9037e069c60542db82de05943e8823b2d5e2c4c0d38c08847705bc0b287d1181e069c58c416f8712184c11d862f0c6217b40b7423b8f120e220b7c3893252169caec8565047607c20b2d7f902ca0afc0b787f702b20b6c38e89331f8105be1c49561071217b43c487d30f961f3c9258147068605bc30999291d6218b20b7cb1907121e24464950319390596bfc81f105520e3c15f87d310220e24197899f02de1fdc0b28c9882df5fe40f883890f120afc3e988110f961f3c40985ed02de051c40383650dfa09cc64e86110b3a2464278925300a2245c3388dbf0ade055431f85ab26c613e20b7c78902be15f4a818b1902de) (q (ReplayFast.packedGroup 6 0x2ba104c9b50206003c0069881002a0d3cc2b4105820617dc08282092f220c32104c355041112ae2e684ab0a8a150482044f78c0213dc2a2854d1f2113de79f8f3c841317dc0358103020a0b1416d8614820b17dc2f281030b4218441aa81f304124bc416d81052f2201b432580710ae617cc12897a309ee4852104c6110bca16842fb860300d601b4104807104a1180e2fb810330fe5e4412e45f78bca180c2d083550d7617dc08e81890f7238ea301c3550bee040c16282db0c05186616d85f7212d185639d87291f1a04348dd46038e761ca48dd430d85b60d5408182c50e761ca418645f385b60d542f985f68c033e4c7cc85431e8117f608182ff069d17de08a85f585b639d22f9c10d30ae1ecc7a445e586aa179416d80891ce91796081809c8bc309246fd45dfa52e42843a590dc8a63000c6ef874b0e92435a1b9d82f072e0dcc29845dd9da610d477045c7a3c247fc21d8eee8af7432c22990a88a733b7c21a8eec8a0b040c39f44df886a3d2a26ec6f70e6d1066081850505360a745a041658bda13c4aab81650ba90e965ff829d169d0cd619a845707e63aa219acead004a45b213cc2790835053e03184b5029e1062157d263113a139a13cd36f09b908f62598084829f4dbc26f4145801a103a08dd0ad0a72435a061d4831b0e04a2051d0d5216e112c21a857b21d1017e02f80a31282030c19a83a3071a0f0c45283c681870e8c06140a380be046c06f814f0146030ec09888081471fc402f811b01be171c38983a507360afc2f5814f05ea0e344ae8347119a34444e98825104e20ac38186ff0ffa1f443fd80ff31f2391c0f180b7028a050c12f8243103208f415787970f76219c06186b5014609e22e3c11b01be257407888a70fe20d1c01a43a5852e1fc20a7c3a7074a229c078871282371fc414e810325460bfc440405f92e600741e1811b11020a9c06f839f0cd2611c412882724961f440a785f52bb2229c38b805f0e2516e62b688248b6f427c7418191203105fe0a4817e8b6b20dc2da91a30a9a47022dac543108116ae73a90990326402a03fc07f1ede041a2cfd7710009166e2c486188b0f4d1420e41f183e203ea06ec14901b912ee1f98ebc8757015475743318b42027473941c38662078451a8ac503862c1c14e84ba8663558447c41f38b420eaa0e1c8f90f120e5c56281e1146a266c4f583b715ae2be414c81c283c323e40ec8b0709e61e244cd8ad7076e2be456281f30e5607848ac873b13a238dc997848b22ad0786b4b81e083b323e4ab08b2f0752161c25d8b2f03b22be41988485016e51cc562829715ad0cc61988ac489772cbc2f5838d075249c41e48825104e49143e89647164602dca9b8ad728e612ea2c3d81315d10766597838d07520e6c2f581d9146a2b1414e83c9104a209c92287d116466334a9b80b725362b5a0ecc39b03b22b5c1248a970f7a352c40041d9958a2a840ec882482ff05fca92457bb222431a2bac58525d1155e06f8613145a1844bb882c8889f155c225844f2191155e8558455215114e61f990ca8a5b011c0984523813242ea289c9fb1485142e2f688048a0b2efc546829916d113e63038729127913a68bb914b042a449a219d14722e2085489040e182060382047c433011d139e21986ac89bf10cc26f44e58866139a26ec43309c90fd621983f487f310cc1fc43f788660fda20ec4330839106e219841a883310cc20c445188661372012c4510049114e2298024889f113c012408b8116009226bc4d700491346268802489931324012444d889a0092225c44b0049115e22b802489c3161c0124447888e0092222c4450049110e221802488831104012443f887e009221ec43d004910ee21d8024887310e40124437886e009221ac4350049116e22d802488b31164012445588aa0092245c6ab0049017e245805e81a74be40694085887e0212267c3bf12590e061c08994898b0efc4ff449d8b6a117224bc44b092d11fea688cbe88fb00cc285447b87521bea1b4c3690eb911deaaf800688bb033454942e986de0ba2224c67113710bde17b8006852716343a9410b8c1e17ac085829312a91056338827a87f700642f040d788ba035a1f9c4490049047608e8a70867f0cfc3c543df8d721752044c08900490f5e81c91bf03263afa1e9c63314990f16351807d0c224b8a084c10920f90ec63dc818886db0d24544417180da5b04872818280ff01fc0b8836c871301cc66c43438c8a154409343098022006404d43018ef20b6a0ced5d725f501fe03f8f97031e064c72a411d823a067437a425b87be096c0c781991cd10b4e23a84e100490b4668e8024859f007c00c81008557001c3c3809e854f5584003425b9fde3ea40c98e58820f041c23e8024844b3d7c16d4171831a06540c88e5a82b7426c099d0951e92425c4c9907c823b3b940ca8e688237001c17f40d38a5e51141454099882a0092042c4dd139e2174000964081070edc05d8147038e021412d808332161f3c96d827d134604ca042c15f076e02ec0a381c70206021413e982d1036021c31c829913060264b62408582be02ec0e38085136e0892042c11b02be02ecc16898306860edc1c78147038e040c3d78085004a0fecb708ab30c9e27cc05b80c903621cb43e980d303a21f2c0d4985f0af20554973408581760d0c0a39755010a) (ReplayFast.packedGroup 6 0x16241c781470bd2120446d88dd11be20743e887cb0f4606e405b81270256035404084c70a920692105d24104150c1e429881b060e2152344c3bf254116961d9984b2a6e1df439488f286570cac34487632bb21692195c689248257643b1878b125e0caa344c68901be0bdc350888d141a23d2350c68901be0bdcaec92410b491a26081808307a117fe3c1868908ed16be1df85110b5e25bc0748173027617fa344c5bd204a11ac37443d181be071c4d383d102b20d5c7da467f80ee06fa33dc705038518e627283dfa9160fda0bbd4a302ed02ce05983de89d313a431c466fa9964712163c78b058e61ea250c4a113c119a6018822b011d195632a8669241610d490d4669889610e48fc4655a3da473c21f91da804b465c8d880251d7518d631a90a88ba7174c77546538ca63a7a325c64b22d90a6614c91e28877465c8d0843b1d7509ae35a826b0d121b5a26dc06909b518e631c91da8ca7451421d91488ba7174c8ee455d8aba10a2325cead087645d2322c63d115118e68fc843b1dd118d673d843b2171126e1c1849b12f518b673b8441214d18662268e808c2b42bc21a90be89d313a421a84411d9913a68e7844d1db910ce219843509d1180e0908f8a8c0312dc2598f4c8a4309ec29084058c7a101400b92fa8bfb1174b578c6a8bef382422c8e188af7179476191bd088211648d793ff238d113e227857b1cee112c73f457b88b215ea2f9ce5d087e395a2f2cec3233e11348de45d3887611348fd457ba15a11342bd45cd886214bc18f45918e760a7c001453983862afc563821115951496292843508823b52292cee3089a4752265c4cb23fa3bb421d91de8a03113477d40b38166175227fc44d08ae479a277d7c105de626c35944d98cce19b48ed44cfa0b2641401f8ec68997132c8e884411da1132e2268538898b041ca1e8188893b1cec0018e1304310a8693082a088eb111c73d44058c7e1014246442f88be5314098842e889f15ec73d4419a452116490c4403937a0e921f5c0551cf90f561ea90b6821731ac0858caa87ab43840128e888763254485b43a5a16e435421a90c6868f004c08043358d2a22a2085c3a90716042a17fc12107610a7619a916f22fa1134757411b889e046a125c29d049642b421a90bc8497112c21f90a683d7426c84985251e21058e4d3973a81ff0d1c3d780ff302a187207fc2ff07520efc0d5838b01e21c2c3b08297068a058c3e080ff0f3624040f586d104961cb427c85512e9623ca1a3c7af0c3e1e9c01a83470ec10e7eb4683ea86d3001c06f434f828e02ea1a0c825134e342a190c2cf19b10c368d9919708724682183c7071355069e2c981a685db0c843d7429da17242a421c90ca85333bc421d920083ff0ce409441f1860e251449a41d1a4d21b14aa641b1896612d47c4405f80be0bfc06f80bf0176051c0e884cd014a02ec19e81b083a33eec2808f16836313344a180a480bf017c44441a990c61c1c3f041799382187a08ac11508f9046634384b304f104461de8249274d043e1a4803481a70444043829d021e034c07c81ab020a04646a5881f2ac230141a0838f0619044608780d301f204140bc811116de06c40e8839b0351074612483bf035624220d8c2b103534acc5a441118be204441cf83690ee90466b5780d2821f040c17f80d309fe0b1c1ab983481a7040c087829d01a60bfc1638863010e06a2069c0f9020a06ac08c80d31a9617ac40f94f30749034e069810501f20744081809d12560d5cb9340d3820a576408280f904920efc06985a304920efc08181b103a224ac0f884031a3e19ec23a86c7099507c6081987d02061b040579397021107460d586c8836309241df81ab09aa0d5a0d4c35703e10466087829d01f204140d5956118fe1b240438c0506820e3c0a3811925ba06c463880b7033f0bb4253411998f230140a38613077e1f543e987c30f9606a40cf857902c2074406a80f501e6046468f8357098a133c02a905f2da219bc371411998e21274266811883e3051c38f410f821e07c40bc956116dd05e61c5810302f2174a0f8c10f01f2200c40d824911ed043e0828103021e13620bcd5d90209043e6cd810501f206acc1686c9169103e608180f90716174c07c829d1362040cab0829b168e041408796af083103e6082810301f21362087c17d2b46184c1df85ed0b3a555c27880771a9607c207cc9b12ac203e45b78b3902f2043ca77964682f326c40828613077e49544d8956101f22dbc06a817916ca02fc95587d50f8604642668b6682f326c4082956101f22dbc1c98613077e05e40e640f99362041408195610532021c5e280f9177602fc95587d50f8607fc16292ab0fa61e843e792450b120d2c43e8729306e1d620ffd5a301aa04642668bbc81f326c408281032ac20a645e28393010e03e4162834b03fe1064186c5930fd507fe2ce88b903fd03e64d881052ac20a645e28393010e184c1df817903a203e420c8d1f061903e61c985810b2203e4194928b17310c364d88613020a0efc08180872ac20a645e2839302f20744baf8d4b30be2ef42c484ef173218d466c80770d8202642688ed682f304140b0817902e60f5420c8d1f080e1cb40558a0084130e6cb3880c0820b04144da82090bfa4f1c7a44209820a17f410487b30c31082608289b5020629d4104975f0bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2d7c5af000d16f62ff80068a5b14b400343318662001a0f9c1f3000d16e667780068a17142c00345b5a042001a0b2c165000d0f161e280068397072c00345a991fe001a0b8c171000d15b62b680068b4b409400345a390de001a028c051000d04c609880068b43245c003430b8616001a279c4f3000d1676acd80068b2b1724003458f9422001a1e9c3d3000d160e71b80068afb16f400345558f3a001a2a4ca0f000d150e40680068a7725bc00345338b2a001a291cec5000d129625280068a27233c00340218042001a27ac57d000d13b64cd800689a7244c00344c79a26001a25cc7f9000d12066ab80068247048c0034443ab06001a030c061000d0a5614a8006886f385400341cf839e001a1fdcddd000d0fce6b4800687c3376400343d19a6e001a1dcc637000d0eb69298006873364a4003427384e6001a1cbd651000d0e56ab08006871f3d9c0034385aa06001a1b6d487000d0da6880800686c751b400343618c66001a1add399000d0d469d98006869f1c8400343418c22001a19fc625000d0cf62ce80068677168c00343338b42001a196c5ed000d0cae3c18006860f184c00343038f12001a176c631000d0b3e3178006859b18ac00342c78c52001a15bc627000d0a5e2f8800684fb17bc003420d841a42e421b90a8841b10f41f990a6838f071c85c84552179071e21e8443219506f61c589c08373001c34e85ef14de07720d4c69525e60bcc14741a5800e17bc25441a3800e04ac238846f141505e667d800681ff031c0df40df800e01243dc813502e251b499840a585c614ccbbe4083a6f6472202fd0992016150c84a405780e2408a013c2c5030a1cec2da401d8e52176c81d4007804e029400e800700ae227c30f950b11b61f44928928f1132591c05b95f10346009c00e8057000e227c30f950b11b61cac4c486d524a2001c934867b0fa2591c05b805f01be000c093812b255a0b3c03590cf0ea217e44534057804e0074052800706c203fcaba8056804f020c02f800706d2009c0bc878b1b1a1b240de4179a482009e003805f06d205e413e80df004e0b3425c82ec82f3020c02f836908ba60b443140838786269c041838d00be0da43c583a9000e06941e380d5104a492c269887302f10696041805f01be049c05b89a7090902960528007112255d449d40a581060294305838d03520d0404180a50c1606a40d2833f21a906a60038755113d02960528083071a001c0dc41a581060e3400386210371058e45d80af801a40a2041c05f06d2037c066808310be0cf4b9d83570107017c1b4801d0f5e017c1b480df000e185c25c898304921b2454b87bc800f020c02f80df000e02bc2c183e119ce05d4106855081c3630c063c047117d02be057800706a902be041976d00be0da40b1408380be037c003801d01e20da42f580af01060b340d28297035224ea057c08300be0da41634083800e0eec1a992a080af015c44f405f80be020c070405f838e0d5c1a789a71f6a017c0248043015d017e0e38103056e269c1a78fb507f6031c9da900b2e760c0c02f82c502d209fc448405f82060f4432b805e8607040c0448dce856f001c00e8763038e0d440b142a98b12265a14cc0810b56064450942938e12461208fc11f2c8d09d696c8896843b1ac436f821d052509c622b83f31d1a085474d4259809a09c2121c513144908ce11982431c1a116c674424388ae115467842338bee33b2105c5250531051e0a380df0f120e4c105823304b21cac19d95730486540c0e142438486037a12cc0df0f1228ac121c3bb2a06151c2c7423381be08cc0108a2a84670b2439d836501be1e240b6904d00420612105c0df0f12037caba96af2ee20adc53f414781be0edc4cd4137826e28c40a3957514f5051e0a38a6b04164904544420b87860db409b8a3107160f0c06f8d0b104a209c2b687d10d862a7a0a3c1471512082c4d48a9e8417037c09b8a31028e090c5444147826e28c46758a7b076e60b41198aa4826f051c53d95d9059204dc53580df04b22a24c948161075a09d45524147826e29ac19682a904b22a240a380df075a556c552413784b22a2406f924114f60e541d68aa50bd60e4cb35992900e605841ad8a9f041617b429f8137030e1bf427a8151157a14dc2aa853a84b30f0c0da95d914f60c0c12c8a6a86070ea41818aa51b5a5f3454f430387861d8c1b68aa50bd60ea41c580df12aa1f043468141153e1bf492984f90009096619983a30716382c2d68258856f540c164428b948264a212fc38b2531090e2dc984684670e64ad880de84170c0c16441c9948e292451e88d306c506e60528769106a187a0d2c823302a214a0d1c39704925f141dc8901260503fe4a69575131102ee12489f10515015e25c8768800f001c02b808301bd015e00380df06560efc05d95d9058a181c6e485890e52068c0b081cd0b8a029402b969500bd015e0e485a90a45001eaec80f1034a2a0c003878b134e001c078805711ae1c4407f838b0465015e4d380570d4e1ba20d2c0f1000e490416685112bb20efc17a81ab0d120ca4183820b034a17ac1c983970372220444288650c3a26ac24086070766169438186ff00ae236c47186a924a22074aa684ed0d7a352c31d87b51042090c1c282b704bd06e695285a4834b001c45a87af10be25ccc2585a50daa) (q (ReplayFast.packedGroup 6 0x26ca7b804104b913b6063840e89d3466c21f919486e708d41148e8c86a7113473c4231846210d42268eaa84633aa4220916a829b00f4236847108ce08c4199833b0dd20cac181871d06ae24ac0a68353155e09b41b98c2518421d946db865d03c203c45d043738e0a372461443538206459c8ce91b9238a46ac24b89930c063c920a6c92b06ae1c741a9814d0e1205647f043538e3a0d4c55787071b9233021a9c103233a46e4332849509ca522c1fa41e5845600c201ec33b020600f4274812906a6117c23586e90dc60cac1818372806300c40f287e90cd10dce38e97ed20be0d5c495924304da46ac337911c86a713a4118810306e611f41a983691256424a1a9c35706a60edc276437386e613fe1ab892b212d13a61b98278885f125414e427986ae24ac73a403d867605641188103007a394c7ea847d1fa2117c2358fd31fae532c828956d0a6500f6118810304f21ba4235803d20fe11f4841442b86ae24ac8af403d82063ab475484950cca00f431c42799ce60c0c0cb835720f9086e0818465043508c613c823106e70c0c1b986e8846308c41ab897084f30cec0ac4231854e0cec238846d085e13a4233871d08560244049833309fe486c9058f9b00c612d490d826d1b02040c13c86e90cfa1a2c347830321da45541ab80eb144608c227fc71d085609b411b86e906060d5c8da91a713263e1a274c47108ce040c8c4918122f226ec7bd442f824210bc08191732312460424b8f20885f1c7421790e304da08dc11086e30dd2417c1818357227d10be0819221245e47c424b8f30885748848c5920f245e264c7ce441580ba046210dd56d217e01740178141006e086c0479089147225c410f93ed20e9086e01b821b066601740a087ab24c604a48448a3912e243346c193ed023241d4875821f29ce2d0c9f7826505ea0ce418381c514320adc204d83106a9086e0a083e4806f00dc7408441219900de01b90be833b00dc0ce8edd1dd210fc77d419d833a1164220920a833b486c22391f8828b051c51d4131882a062201bc0370c32433201bc131006e086c0ce92f3081210ac8aa8145043e46220a2d2f322aa360421799592772412487681db0fe64bfc0a283410ab20cf40c5940529923ff4797912b1e6e00b432c863d03ce4bec15f815c828b10bccac9049028a14a40c58ffc885f489c22b921a88571024c8887ef001a0d8cc614409806e06748f694bb207e10240c58fe6881300dc8f687ef322206748ed84ff067a5f4a098c037043636048578965068210bc098800f001a4bec665863d0812147c2d0421b9c4a37bc3388794833b00dc76693ff1df500de2748ecd006e3bd422a8ee8806f10ac2b18037298a28e201bc42b067a532474a86610ac639b42b090ed0ab20d0467a86a71b02501471f92f3006e3a9410d81db0fe64bfc0f382bf0e823bfc9f1819c88570514293842b1dfd13a622c90cc885f14843c9442ba77265ea0a2c42b085218f40a24227844e14a419e833b09d21954a4190cd085e42ba274c33b044e14a419e85c7322213a22e3c33d0676177486642279f7e171c19d833d147243342ee90e30c0e112c11390ae8bbb4ccc81586148b8f405c0c790d8844f01c40238226888b17cc72c443d867e184a21cc5c70bba113422091d2886f10e48bf420d888e10fc72c41c7a41a1164771411b841a10f4a41811b038e083421e9483023642ec86b843f219106365b58b9307521a3203ac5eb07264efc92c818d00e908ce1ab8a2106a9046e17684450c52083408d902b086e189c312843d0a464ccc19582328c530c0c1764627841a046c02394a112c5189608d820d2056011ca50828f086f048421b44458dbe0bb221ec20d02360d041b1844313790836106812884d709ac2228ee3087a3bc2222c457088a4802135d2191df2110490442338466253c5e08ad9021e2fa2119c2331b922ef2091c84d0245083608d82ed018e04ac055820d06b6189416b9029091e1b7c313826b21761104864426b82063b947578ef51dee3b6435a86870966138c42d88af04d61b5c75082652c39189e313811b025608343128e7b088a42e2313c11b025608343128457087a39e2106c32d04fa534208dc11b066a0832312c2cd0682030a05dd2f30175187e85890a7097a3d2a30bd0110c2e403a30ec3b1128e435230bc4352019184e17683850676028e06190d50146431c220843f1d1243a4a0b86118d221b92280c081208e1164539442f88961402113c227085d181e87190cd087e42fa2ffc01112f9156e2ea855b027a17de0b8855109d5010eb368e4d008617c61df817311d917be6e48a428ae745b48b8843f22d5142e84b909b0896424a1d3ca2714ae298c52e83a7198d10e68ba843922d910160d5836d039a01dc6c383c128a6531a13dd6af08b908ce2708a1d0ae502be11980af0fdd08ce20589651a9613c41a0832d04661754202840d04f60034285440ba63210244de840b0c7a58fc16b44d189a2132409b457389c202648fa42a5a6660a9409442518ae61a4c1a08250853b1394a4597ca84e30a7448a82711d2117b633883d28a170cb42858233001e281225dc481104d0e8e13e81af25290dae1d18d9e804b00941b5844d09750dae75b84572331090e1b58242841b083485590bb086a4322003c877000d0a2e1458006885f10bc00345c9a5aa) (ReplayFast.packedGroup 6 0x63440ff41df83be11ac20b41ff86660cf414941df8092077c2d381ff0cea09543dc812884ab24340c241df809a06ac1838129015601cc3dc85511aaa077c09e9405147e54aa0ffc18505621d6c19d84112662077c374833f03fe12bc0d6813d2809077e1b782a480f7012409585a700f6033c299407b82a60614158807b03be4ea400f82a704aa00ec18798ad31364b8a152c9a105e10a4e2d38563037e1034a68429186061ba2134c4b71f05096625984bd1f0907ce788909b212e125c84940d781ae0fbc6db85e3038506ee12e9473300106d603b832e828f0a9421c412f86a618d2089c73b0d321cdc37b831c821b134404f40ada42248942208f0480a3040c04f832b078604bc0568b1b015a0ea4081809f0656329cc098c11078601440da40ad8206027c195899d0bd617a465340518376014404f832b021a02b452d8137155a0e2c2fc8a49104e1ce2028c051028d02b6028809f065602b408683a903e60a6c0898bdf069212120f9c38b2e5e0f2465084bb194d04361e0824928e65bdc6f695a32f5902b6aec8051013e0cac05683c1049251ccb7b85e0815b02b46228875175d02b6474829b06d62f7a028c09f06060cac0978b05060e06ac6348c79305a5abc95585f917fa31cc3ec88db11aa49a437e832d1a96043427883ad00a20e042ea815124da02b46f68028821b0b144f1950f2ee60e8461892771779027e12c810d028e09a404f96af072a31e204fc09f1636135c05f89112d5e1f4c594886d04e607cc37e87251649027e1cc83bb013e0bb40b083d9065215e41c3992c84d3043412c814704d231a458d8ca1065a0e5a0a3ca331516605c0a342698bd2096408684d704d22c146398307052909a60868269060e0e641dd829505da151c0b085790c123062134c1c3065a0e1419d8269131e2ca2134cb250e521624c1682e515cd096612c83a91b5a37245538385059109666d483a9078636b46e48ca1070a0b120b5c3a9194205ac626410d872a043421f812f825e2754634810f194d04be1da80bf025e31e4b9588751bc21d143e78bdf065253ec629412f8bd20ed4307839325560a444af85f90f9e1f6435e84910d7e236c0eb88d510961dfc3be92690dda09a2086c43f0586043426b8ca7305a30446bf85b0821b10fc1619771000a096419985bb070a0ed43078445194e32dc05f85930292244409787cf18a6492c6bf96230e3a307c0868292888b0d04b57966919421f3c955443f887e0b0c0a3c147155910fe09b8a8b0bd20ed4705843f076a2a2c556838d0692625c6858aa70ada209221fca6d07520d246e48dad0bd20b2455389550e2a05041d6443ba402483422591d4854b0a942208459217910e685c8475219510de76a845923dd109e1df85f103990d961dd8184861b121c24481dd084e00a2133c32d02a2099a12cc34106660b1a106c20d06ca515420b8563061908361b29455082e158c527820d011a096402480890292292a106c445041a3fb42208ff08867290c23d8a4a841b111410684591fd510ae1818354882f01242d3425986ca5154024812b009a103c320938129a204a46a580732c2a501419f8258881b127c1a081291a9601cc250422dad9608b4219844b087e447a1b2d959049508be02489f506a906061a5933e8093012419e833b045e0604001822781120d920c0c2270676012404e833d28364ee40c0422f8676012404e82271cee0cf419d8e7b06a6112cc888e7e844f012419e8227132e08bc19d82270092027419e89970606101c73d941b2a720a92203c08d011217ba186ce7b054b39fc21f8e7884630d5416d857a844f089c37441c7854a071c11884411df90a9690f9201088e3bc2118c43f038d089e19d86710c221aca0e9c35505b613a418640ff8462192a024c0ff0546012207fc0ff0092074c090806b080d07a6294843683a755b402440ff8676012400880cf0581030e19e80c280930cf419d80c300910196094812700e22582024c33b0ae603fc19d824b054a184c18180ff00ca0cec6a5843d067a1b7ca0d842b057e089c006802b0082012402580370ba610e482c86850d6a074c26c81e90fce1e3c37584cb0a36580425142278676184c03280ff060610ac15286df081a19cc3598697082e04849e58227219e41bc84181032172185c3df8f4e882f0cec081864b0ba6194c3528e7a881b0cec6a5843d067a58a428d84172a550a96309830301fe019419d82a5081a10ae21d980306ae24ac21581210082528482c919722723e14c9b91a0881b0cec152843d0b960cb42068381247d1036056867316ba1aca152d3210dc503fe19d80c705824c046a5832d087a146407f40658676352c21e832d0b42019428c9301018e03fe206863f2c5235842ea406580ca0c0c3094065867a0cec2d080ff054a184c9e582270b8e506c09086df013601bc14780710006258c25f8323046659544eb8065086a12547a685072181171e04d807104950a9619d833d01860cec1a940ff8b420cec19e804101fe0a941a9c62d086a0d4a07fc33b067a030c07f45a1867615ce4ba82c089d30d5416d84e88a5315cc21a844b22ed08b6116843288770d5c495843a8a4349943f6451f96d605a455f44e989d210d422591a480cb42cc0328129296218b2032d0af0cc642c435a851f00da01bc035906d12c6019403886168a3f))) (q (ReplayFast.packedGroup 6 0x626206bc7290696035a0afc2c502be00120ecc4ab09ee12d43948589240d05ce0b980d0821b3df47b98f77047a3dd2042c417010901be13e834100de0b32068c6af0d620342037c06f009211c400d809c820b20249aa406f820a012419980b50496532446c806f268504161a08442810b046c04e40418f4a0102022c1532e025fb2020c041008e0274504975f07fa1c041474041808a010418183e2808351c402280b5021a11cc199848f094e01043d9979107c228241478597010a51644e6408586aa0b6c082916122b645747b8915f096a0212082c2c5020a176c17541d3819a5abc0f0977118f504461c9838b0199011604e8309008a01bc2b44045816a04340f4822d008a026c04e84f30222074a086c10d02e711bc224809d02d7012408d410d84fa27cc25387b3021a01bc14786df059d0436020809b08e2110a064c28f077a0a341bc824f2522226a05ac0c9021a02d423084a6816b0324086817307fa05ac35180b482d709f40ee8487095102d60b980b502d6384a0b9c0c9094d034613e8cdc8193043406480d108ca05ca068c0cf01a201c4bc8417393e6110a068c0c902d60434083833303b1032605a816b021a118413e80d10192117c1fe849f02e607662978e1282e70d04be184230b1a0c620b5c16b021a05cc05a82030a1905ae086817302d6076431e8421084a36d425385a50c9e012c68a848903de00a416a896b027e07b6187836506a90766086817302d607640ee81ed05220d5a0ecc27d0c4505ce13e869508c219cc66e416f8e523b020b5c10d02d6119c199852f21f505ae2218549078a43ec0388463094a61fa087d4b503b90436979810f021a37cc286410d821e4bcc0b5810d02de05cc04e848b011a194474941738ab265649dc834125e6085c1aa8357046657641bb83a300ca0bcc03b834682df043c2d4816a821b046c04e810d021e041a0b5c41729064bcc02a9128821f1a543598673021a52ec97e991125e609c49dc85a91a065954119410da7fe1b8c97980b521f607c434d810d0c7e19e4669826106060d541ab881f0db90436a31800d003251bc1a092f3016a07c4207830d06fa4c1a05ac071013f118c46c4097a012064c8424051978a31e4638884708b900d6bf6849c8013014401a830700120b3c13e809f21a900d60048035012e2c943948dc9160a0e54594982d15ce35fc0c2873b021d00d602880970b3e025c1da805105860b146e480b5006a05ca04bc09706660d040288009059e435413e810c80a300240b5816f07f607cc0ec805112ee32ea0f9c00902de09f42ce416f83e605ac04b8009042605bc6398cb719420e445ec83b304be32ccaae88e130621f8c46481c284bf0ccc30e416f842607cc0b5809704be0ccc0b7832906d21dda12fc149042607ccb57800918f232ec39487732f2615f41e88b2918a606ac183828b1afe0c2c801416f812e15e4004825f194e05bc1d8425f82921c14a91891d11a221b428a844b237a488ca9f8ff484270ea46d683a9069207cc0b58097196e32846e48383093625ec6598499066611fc85441f380120a5c2ce81d9852e002416785fb012e15e40ec836925b609cc19483a1076e1bf414f95a683b30a5c004816b05ee0b3c2fd817321aa0d241c584f90f52097a0b9cb0518e61dcc63a416b8012184a087c51d2099025e00482ec80a30144bb881c280a35abc3b98b28806b5f345fe4009865607cc01a80091b9232ea004c03506560c0c0878035060e16441df838f268e07340b9800900061ca44cb85ff0aa100260f9838d04fe00d42c883bf071e186c18381cd062e05cc0f989970692040c2a89097212a031c2428009212500d601a832b0a7e025c50681f2806b07cc1d48cc703e60ea41b18341065601445ec803503b2576407881fb189a09d439580030aca110c0b5403586c60d244f7803480a307cc1b1834913de014401a81c280a309940f9838d07520d8c1a483c7104a491441389ef06825764626872b0eaa09bc001877b0b5a0ab495686d30d9e22dc0288703154e21e41268861042622b42fc84e285270ea46634275954e331c556405183e60a6c29f832b00a223a404b40518536595c412924b0e2e49141a483a906c65b0c0ec95d9189a1cac3aa826f0ef616b415686d3116e370438189ef0a56123c028908283e70c0c1958777065a0d8c087804906b5043e0f989f718ea32ec0878b2483e707ccbb88b0483e70d24bb884f9071a2ca204bccb706c632ea02fc27505520a4c2d58055276e025c29f805e812f0bb42aa8997068215bc04b84691166615c0f94275855216ac02a80910aaa09d41a080610ade4bf42df85c10842118c08193b720fa425c849909b02b207cc0908f4929ae20c48354275a76e16ac13a909700aa040c152427585da0aa42d58055201609d484b810308d2425403381190dbe427a13ac47701d609d2154c5ab00aa0aa4081809105da0d8c9db900b212e0a94972909500ce046484f86df1582225a152c0031bbe177c23794d521264274217905280bf402c02f854525fa0be415242a985da0d8c15442a59016000a149c05508861714b4a805508860c1c2fd82ed03960aa48059097052616040b481e085270da42c9825f83c232cc63d839f096e097a12ac34110d102be08380af05ad07fe2d3811a814b0cb423780a50a69077e0ef8333067a) (q (ReplayFast.packedGroup 6 0x1b7c2b9812100120fa406e809919e501c6032801b025d019619a80138186018c00d824b00ca01c46f9812101364bcc00793430606006c12592fb0cfa019408d820d082e012407081010b66004c16d83550a15038600d811b082e576411782db03d6425a061c44f0037006c08d94c5018614b420b401b81c2046c28c801a81c3046c6a580c302aa031c070816b0b4e0414160849f280a12841ba837f274d030e06180e1028d055608d8341087a07fa061c11b0186191427640e182d603820a8c00902a2468412c91b682a306c413491a881a31cec9a18a28814b15aca0940a382ae02940aa406385da018c23684710146048486a80d11e3d02b6056820081a343a485b8103092d028e0518f5b21aa030625a80088147018c23390c680c700dc051806307e2435421a81510875018e0688037014643540af815d020647547c78063096a138c42d9345018214fc2b2841f0d1647ca0afd0d509920022051c5630145057630989fd0afa0694201415187e20bb423883a4826f0b4c16b867100a60d8408d94c12fda0b8429b883b16fd02b60b6841c806f00dc056807128c64bf437340ad874a00dc05680d181460d041c283f3137902b604e803782c600dc35381c7015a0544778844b1daa1a9c0e381370b4e158478292fb27c603420a8c45308b2478c9dc92250e82515c9114137870a10a2056c0370d4e071c0b1869f026e114c22c91e3244a02b418841378d4e071c34f8ef11e0a112c76a80ad01a31d0478140ad8c7a192429395d70b921c6201bc163203a05747788efd006e1a54056852500924c6201bc15d1dfa0344778815f1dc6054476a8037092a1b94a709853025204da0afc41300de14941c2931881a3057477e8ef101a24ff429240d182c609f40b940ad9de2192434b86910d2a1a4c0208ea71e023b8c05682fd09661534068415d82c6057c90f815d27d2411a0aec16304164ee49129911070a4bcc8a887ef23c600cc80e808d0322411c0ed85e502ba1fcca6082bf25fe2a3c82c415fa03a057c0b8820b089a1fbcc88838503165f4c7f441738aba0b3a0b8d01d02c64fa42a7415f889a10dc0b1901d02be511c280415f838e0e142b094c9246644b4979815f0339058e13583d502c605c40b9921f08ae3bf20b9c45b08aa3bc20b8c26b07aa058c20c8ef882c764441a08385058e09f498c415fa2ae199c399406b80d619fa0a8d319070a058a088c56725c9043e2b1840481bb3d3c26f8f4c80df03040378395000903469f793dd09b50316143961c818305ac0ff40998826092c36f80090c3e10d41f4406f81320022027c477018218a40378b0901ba046c02783af15e20ecc568835f019a092454b87bd06c60784abc8ae100c216fc40f406f8c52030406680c51606179c08d804f075e2bc41d98ad106b205fc58380d115c20e6c287806e81bb18a4060834b157d034638392bb29fa0f72062c6290182046c0278359019a0314584817f11722c1a062c1cb0235013e31480c1019a013c58480c52d5e0782062c3410771013e08d86290182557446d925110d61f4406685550bd65fec06e926915c22c1c37e832d0a6e05040a88d01016e04ac1cd804e818303041d4838b04fe36b4599836303850306060829303c103061c683a902360cb41a4827f078e209c2f588b931f2261c2408b1d0926193405ac60b0011013e048804e80df51cc12480c5152e1ef40604047925609e40438a848083011c13e82cd016a0104023806f05ae03441768693023600241a089970132000c1138e7881a30b5c9fe82d280df010402380b505ae1abc169867105da1b7c0874047808202d403781bf008e01bc148404780de01040238e1300de1b8c02380d107fa0ccc03780490e0206e446389d9003213f43749629067e5012023c111008e03441fe833300de0124020815302be05c438081b9118e006403c97d30dd213f419f84a3280905c603786e282bf01bc371839506660b1403780490af2010438080fd01ae3912088c0d107fa010403780b507fe01bc020827d0dc61c0408890fb06aa134ca2e84b88223417c34e96f306d9011e068806f052204442d786e306aa011a088c0d100de0a4400483fd066616f43718701022103fe183842681a301bc02080b5028d01be06884170b52034402080b500de1b7c34893fd041501be068806f009263440af825c80df034420b83410012057c02080b501fe05c401b864f00de0d5418a93ed0aed05c607f891502e21104226821f228505c60b88e8f042a3a720b8c4b3086a3b3a037c2d100de0dcc1149059086a3a3a0afc041016a19cc024800901a2105ca64932f0d660d0425385a50c9e1a4402584890aee1a0c00d929106a60fa2068c46b01a101be115823520b2045488b4047808202d40df90fb07fa033c0dc404184fa01bc023809d2fce0104978806102e20db2086c5f70b1d011e13e806f06b604341848417049a026c3d88047094d043613e835b08da51c2042c1030f5209ea037c06f010a0434048804104fa057c3d9945d0201057e151810c8223044402481d3068a0ea40af81e11292586c5f0415f868a1ea2086c04100de02140b992f102be5f9c2758009016a04342368d5d03b10436020806f010a05cc97886e906560a440af97e709d602d424784730af2012406b81dd1eea3ce42a68f791efe516408641ddaee2) (ReplayFast.packedGroup 6 0x41fc836805d043e139442d926300e24fbc462900c8087040c23e4033802611c4095812908d611940818032807f004c232802b08e204ac094846b029a0ccc081803d007e00ce857908920ea42fc10d8033043e01a47df808f0f721eac0389016807f00ac0098103092a429c83f906d00ba087c0189055009600fc8498191032e40341318fb6807f35b4a60896b1f6e07b40c5900c807b3a0424a8e7680770dc41de98b2803f3a2484890b7022a43ba00dc01b0026072c00f80ff0e76000c394801b002600ec06781a30dc500ee00d83fb065600ec29180130396007c07f857901e2150c2af804107860b6c5c98b8b0432178a01dc01b0026072c00f80ff0e76166427a801a803f004c0498a148037008400d801f056e018c094803d038a03b407480130b7e03c40a6803b0de61b9201ec53b077e0d5400d801f056e018c00983330a760efc39d812901aa03c416d85f52df6000c83e821f0431007e01e801f007e0d5414c82db00be3af201fc01f06da14ec0908584803f007c01ec0130a2203fcaec80931185007e009801f02ea09341aa802d01260d0a016c12905fe04aa00fc0f10e760d5400184bf05b61c3428b821880370d6c009814d003600b418381ab1a96175409e803e803700b4008801f007a0e6c09480ff0566004c0308543060e06ac2e585d1091a2d0ca9680b3247e18fc32396ef0776071400d944505b616dc015909d001212cc75c915d022a465201ec02d003e0d6c0098471007a123435b86e2807b00f401fc01101fe0acc0098543060e06ac29d839906ce0ddc1aa85d5027213ec15396ec807b0d6c0098061002203fc078969708e20c1c0d5855b02a60342016c01300c200b4049810c805b032c094402b805639ec00980630656024c01686292172155401e9083219200fc84b835501fe013c02185b9202205a40c780851f760b7c171905921a21d0c3a6800321960c5423780a320de099c10a8b8a8087425c864855506560c5c0508179000641bc2a0874321a206341ed95ee807f004c04982db0336065407f8fbb202259b41b19330807b18a427f402d805639ec0168063007a010c01f833f00260cec199909720220d540b383990a26070c5638acb043215fa01fc03d007e010e00983330e76000c1a58218807b004c031833f08e2024c0168333084e00f418190112106432c11b83490a3d00f6009806301260cfc213846d08e200b419d8333217200f401f90112152432c033865f0d020cac2738539113a05a42c3403f8026425c23883372196276c82c946107b64d4201ec30300c500b60169097002600b401f833300c60cfc021803d00a60da416d405380260cec02982ab24820192029c01306760a9c1a48a36807f19dc4c0403d805a00ac009803d20b20bec2388d08807b00b4015802f11fa004c1998471044601e471195f301e21d6a016c013066600ac01790b9005a11c49f681ed007a00fc48a403d80260ccc0f68471005e00f401fc12b12d6600a01ec013066607b423893ed1d3e01a42358ec71d5a4164267812b02521ee472c803d0fe64fbc9eb82f51dd61b7c061403d8cda4b4497f961107f100b600990b9005a416419d8333007a018c049846d0bee0cfc09a8053030a0bd418996cb01320d5c84190a920de432c15f803f0a424fba04cc513069a01963db826d0e3a3fca029c2b701fe0e5c1aa403d805639ea016c01302a60ccc015802f03da00b409580630122024c23685f7067e0adc88484a7027a053416c80b2805b004c19981ed005900be00981af035a04ec674402d802625ac0a6402ba172004c040809b005600b4094812b005e014c0df807b0356071401e896b03bd014e040812900e604ac009833327da014cc01877112d60f3ca524053810204ac094906f0d1e075403980b701aa01740098103320a245404780990f5a1eac17a9263268a061ca73841d083604b4302879109060914054885909861b2c456402f80ca4042016c0652022026c04082d705a600ac85c842b0142020417a830f062e014c0569905005a00bca608e3d1a7a25acbf64053862e0c3c0508671122a5fb402994c101ca03742e7813d12d624041c4812481bb168c15a8041082100ae01582ec815b040c04c914d19ca453a015c09b00ca42e405680e1010204ac0949011038a41bc06182f501fe00ac02589150131030e2a58354815b004c056846b0136019485c80dd01c204141aa82f5023640f481780c30066026208dc35505ea0d5c009846b01020c3c8a8811b0132245410f8dbd12d5026602e80130206026208dd9050066379c4b5410580260ccc040901102520e4419c40e180ca026c05693ed20390376040812a818740c410f902e815b004c199809b00ca42e402e8081020606fc056901d2306487c0c2807b04720bd41898f2d22a200b404c40ad860e031c213840880f7004c01e833300f6077a04dc06520220204094812b0f72256a032c64300ca420a04cd4dd27dd0196009809b0676019411590590316026204dc065045641640b08081015901960b0808100ca6414017809b015b0b5ca60825a8137004c19d8099a9be3eea032c19300ca4322038d34524c61a3c0564065831642e47dd801306760174081808f0f5a4bfc0ac8013057e0b8c16f90590fda079c336866b243a11ac8ef401b85aa0b7c09f40138026006c032807100c6)))) (q (q (ReplayFast.packedGroup 6 0x3f4004802d1e8e424436f8033210e004c24580d706660b12017c32b2121006e0009899076a0e54004860d000a012407e80331e9e3d540e087dd005e14147218a81022a3d2c00d94c9311100be000809d00370ccc0184005800203f400482ed06060cac01786df005a62640028443077200cc7a78f571eaa1344300846908c2390c08a8f4a800b000401c82ed0606002407e802f0dbe00b4c4c83b506560d0400281690036594c3ef924b0f9620942cd80011502337c2ab403980760bb2017c039005d00ee181834b14bd00e600082ed06560c0c2aa80fd001262641da860d00620d041b1817700663d4c0e08f45249608844128b3b14a900ce00080e301b20e9a018c0010b3e6262017c2ed06560c0c004800101fa42148418f47005a12d42af90810b1212c434d82c5211a1b741b19794805b420c7a384b7211500ae0008029808e16ca00ec00106aa0b6c39d818502de021c00e401b80025dc4c4c95c1157d006600081c314760844516401383862b2c55f8a1b2d85002e026839c800710c4298400180020064094812b000639f4005805900b6404c83887b901420622005c0030002002c01580191cfa436408a90ab018e04ac09480ab0036004c08181e520b619e41e9802900e658f40c28183077a0112014c0030002002c01580191cfa436408a90ab018e19e41b082cd07a604a42aa8299036a04da001c01900160004009810300060c9401481930532405c01682d7201e530402e81e5200900b600180190052064c005802b202e04548068001064a04ac09480ab0036004c03b846102024054132865b047200b42979445200e19f415784ac805b004c0e5836302b25334b394029803204ac0008003064a04a4055801b1cc203dc73a802900ee04040da836302b20b7cb394029803200040018e6100560bb4009810305ae39e403381190dbe2982001c019005604ac094800105da1ee4016807307ca00a40cc802f018e000c00482d71cf212cc2f6837b1d0500be00c8001005a04ac09487b907ca00a40cc802b00e60bb42a485550036004caea803d0b4a39dc2da80610a120a5c181810b009d000e00c8001005a04ac09487b907ca00a40cc801b014a000c00984610e8e39fa014c019025204ac055801b2c7a000405080730f7200ac00585550026040c7288fb1022a087c02d8fb70062031c7d780290cf20f4c01d80448057006409581290002432473d8193033240443dc8fba803300042a48013010202440198127003200ac0178d77219211a48658039212e00fc808818f1f76222c972811106c60a5ca9f874d21a100fe009802b08d2432c00d80a507d900e60ca819b2022037c7dd401980260004176801b003211a41958303009e1b8c3658039069201d406640398026024400c832f00c2175c00084690dc61b2c00d804f001200cc09380b7007218849df87cf031e06ca01cc0130122006419780610b8211a4371800105da0c0c04f8033020642ac281909921b210bca51828505020aec1ab40198032002425b84b500020bb486086df217a42ec00d804f00664efc181818f032a3ee409994110e9a430a00cc0330002006c00c8f4c806700cc00080d500361b8c02786cb249100ce00981210126024400d825d1a7e51cc190926c801700040098103210642240059087006611bc234907f092a199401f8f4702423c3c01c8638807f420484290830026040c2c4814e806700048428129025639cc04b81990f723eca005c001210a004c3538033025204ac73980ab16b6025c0cc800b1f6500ce844865b210600048428013020602440199081013e41fc24a84e510ba4b442c983f48067420c000801b020626ec00cc00911ce013a000c013020600040218033003239cc843846d08ce41fc840849713763c3c0908f468033010c01980010026040c02580191cfe11b423390ad217a125433284e510ba4b441fb80391e3204840608f528067004c01584671cf50066025865b0002010c009801b00a604a40958033007e006422f807b20c239e47308e631ce21434a4f80711139014e025865b00260534081846d08ce014c853842f092e125482b8f1509ca048442e92d107ee0fd40a58fb905ce0b7c861874f0265014e009814d00c6119c236804b06760ccc08180530242129c12b800906560c0c25985fd069206f2029c6811326196c00981031e9610bc24a80e709ca217443092d111460fdc1fa84e7029608dc79982df0265012e00080430026040c8668e8121c611b423390af217e125c4c98f1b02423d52021c081003200040408129025602ac00d803f018a14340098333145d00660008129025602ac00d803f018a14340199477002601ec0a6833b06661ba419f832b056e010c00c80ef0abe516427e8a2106ea63f2021c2b12482006c06280d502020a2429c9733064d00fe00086e2806704a40008013066606fc035832e8003004c081847108ca11ac0158033000200fc02190eb082a42fa01fc02b0026040c853841521610006015801302063a0473c8e77007a3a0c08c86650966114400083de8067004c2388129025602ac232802b08d6006c08180c5007e00cc7408e791cee39c4739866509ca0a7442e885b1cde4b4493183f707ea052c72887b9298239844418e748067004c2388129025602ac00d80c5007e1194015846b0666040c0198043214e) (q (ReplayFast.packedGroup 6 0x11ac003800f0dbe007c86a400780020034003800b004a0ccc00e80490d621abc2c6800531024da42a9815711d6128c40f400b8002001c00686b10012001417686df0016003cbd2988126d20b4c1e982491a560ef4009400f87d2180411d8f568017001c17686df000a15d40008005310206ea003c00d0d621abc2c680050356001c2e18354800f003c36f8011060e0034004800500160ccc01281fb0036034c71d80070f7242044ad84b32115002e0008005002203d4291800b002e61fc12e40178022001407a85230016005c0d582d31c4e0972005c0010f66614400582d2802f003c36f800507824ae2007c001001a1ac4002800f0e0200441418287078206ac357858d002e0d541ab890111260bd415f85c905ba0ae416282ed00020c1c0068295000a09940128571060a034c739918d226e0084828401780020014008800f050e0c1c006829507820bb41998025058a0f3400b81610866034c848401780020b1480e80170226083a010c66703f9003e0068307052a00141e081ab0d621abc2c6800906a200bc069802d001e26cc93a401786520894495401187c20012007c3570e3a0082006c001001a0274002800f05ae02bc12a8442801f000400682ed0aaa027400286df03520b4c9fe86930d2e05e400783070772110c205400f800200140648012801b003400794630fde1b8a007c001001a105c04e8023025e003c0089309009a0972006c001082e027400680170047051c2f6812e802f00040068017000a092420b809d01764bcc2b1817b00ee0dc41de8023004e042473a906b20fa087c1214031800200141de852f0062154c129883d0b9900c62978005077a242c9d5869f09b9004e0008012805f460c8c784b322f5008e20b800506aa0d5c59880230bb1009e00283292b2e0b6a00ec001058a0074517402580024f02010c0010105004e1aa82db004d001e7568eab09663aca002c005004200141838025098e004c07c8007005e63fc0198013000a03e40128307098e001c0178031001100ce59c8b4711d25cbc5a088b9167900c630588472a6e036c36a88db11c610b43e8882f06ba1b0c59d8b6f16d222e45b2402f804a004c0008089013a0faa003c001004a001400980f9010e001c04e83aa800f00041a58013010e001407c803111d20684413882b0fa249443fd80330b120b1400398152c8e391c9348481017202f40a081430dfa1d3411f824103aa078c16587e70f1a07e40fa8bb1121a2e82003c001006616241628013006206844129245000a03e44748307004a131c017872b001254dc5f28007176d00ce00980310342209c3e8972b10521f2c41292450716001407c88e906960c1c01284c72ec605040198009054254dc5f297bb17ad00ce00980310342209c3e8972b24a220941c592692a9a1c0c37f8009248a0ea4305877f03ae247a018c0130066164c01840338026021c0028307004a131c07c803711b6237c3e187ff001200cc06d9687022e02dc13b95c303aa07dc123803b18fe5b84028403ba4a249a437f81d0806f004c0438005060e009426380f9001254dc019cbc5177e22e45dd80bf099a047a003c001000a0c1c19682c7077e06ac278803902fa568c00385b90e6a048c03b858b2f4e03ec0b280b10b1a08742008106805f02d4ac84025804a01240178b692d5e0e545b7402f800200940248579000a004c07c808700622efc1d98033005e31fc01b803b18d629f496e811f0f9e135c9228333098100ee02080090abe1b547414037800217ac024809d08da0ccc162955d11b61f4496e81b7322a31aa017c013000a03e4017403387260e5463f403182925abcbb187c7248a0e540188bc4804b00040248013000a0d2407c88a10796209492280331b920b141998024806700c45a040258002105c045833080270004002801300660ccc01282c502c205b46e48001060e0f9a019c001000a0c1c2638037000a0c1c1dc80328073000419684f10db100ce000838b075200b41e38825248a1f04019403788ba0e4c01b8a8d029205fc38281a7058a576453b4037860e0ee2019ca5d006354dc004402d80020602012c00100260ccc16280491b92000452b89391519006e00082c500920cac00d81611b9211744bf8a8c8037000418381cd077e0c6a009c001000a0c1c04e8d4b00260cac00d80250092105c15b81cd2bb2043c1b8836706aa0b6c16882bd15090096000801b013a00b401282c500de138420399111db10096000809d000a00ccad1835505b600c40124033800202740029909006600dc16d825127fe009201bc3230e361cd449593fd004900ce000809d06aa0d5c1df8a210e6a4ff417982d2805b006c002802d2bb2000404e835505b60f5c08e805508b23af2016c001013a0b5c16284e1080e3b94004946f1b0e3bdc25b8e4a8037000404e8005003600b4162806f09c2101ca758ed8805b0004002801b013a0c1c0be835505b600b401240318dbe4ffc0a8402d88860ee409884c480370004195809d0092105c2b1820d2bb205d41aa82db05a22a149c394c909dd004e000809d02c600dc20b817d0461001600982c30002004c00d800501fa105c1818049005a1aec23886e8805b000418d8d7f1179006e0008005002603f400483410b520ccc289809d09a21aec73d8145011a0722009c001003600bc00280490af2) (ReplayFast.packedGroup 4 0xaa000c0010012004400397e72f4a000c275800f0062002c495815a801f000400180a68017000400283bd28fe37947af943f0de20252001c0012fce0024003800d06820ccc01c977d276e01b4001800a80130004008832b001a0024002801303960b1400a80172fce5e94275800f0036165480881690031003e007828e803700040048011001a004c0e580172fce13ac00a82c506561b2c02b85950032006c25a9248803705a4807401786ae0d5400297110002005c00a800d0022004c0e582c5000a0d541de83570656001c12484d50b2a35f411c92a8802f0d5c1aa800519a2333c40f4015800a0d541de8357049213544f38d751ace4e9cc71400f8a5e003a009c00106ae0d5400288950d910046195800d000a0c1c0e783e1069e0044009802d0002001407983c10356092400b8a852ce20e6c00a96b30e325eba00bc0170009004e00283e101e606ac009801786aa08241ab4013800a034c0d58d4b060241f2008c32b00020034183834f000a073c0cf879f2f220d5c014400b8002001c006937d05ad001e008800500160f0436f8007002614f495c400b8002001c0058077000a62049ca81ba8027001c00595d91bfd0046003800b1bfe160c006400b801a001c234846108ca001417686df051e01f423c92e8800f0034004800b004a))) (q (ReplayFast.packedGroup 2 0x56251895705dd004e0058005001e081400080070022002401882d700920ef4001875b2662060c1749700801f000400380110012002c01882d70092000c1588005077a0cac9d5831f0eb64cc407592d93159002e00080110039000e00080090022001c00182d7020e00c429e803480070004004832b0092) (q (ReplayFast.packedGroup 1 0x4001833303960d8c262807f112d000e000800900220cac00380050006002c01882d7037e01240078205040e004ca3f80eb33024b6400a8d91103d) (ReplayFast.packedGroup 0 0x1400083032ab1000600080070dd10006003800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37737 : (runProg 6 (evenMask 217) (s37737,get4 s37737 0) p37737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h60 h63 h64 h76 h78 h80 h84 h86 h88 h103 h104 h118 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R Z7291 u64 64),(R u1 Z3 1)⟩,⟨Z960,(R Z4631 u103 103),(R (R Z7775 u64 64) u104 104),Z960⟩,⟨Z1752,Z5602,Z1752,Z1752⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6588,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z141,Z3741,(R (R (R Z7425 u16 16) u80 80) u88 88),Z141⟩,⟨Z1187,Z4843,Z1187,Z1187⟩,⟨(R u45 Z1873 45),Z5738,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),(R (R (R Z6788 u16 16) u80 80) u118 118),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4042,Z7495,(R Z352 u103 103)⟩,⟨Z1383,Z5258,Z1383,Z1383⟩,⟨Z2144,(R (R Z6044 u16 16) u80 80),Z2144,Z2144⟩,⟨Z2952,(R Z6880 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R Z559 u76 76),(R Z4484 u103 103),(R (R (R Z7662 u88 88) u104 104) u118 118),(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),(R Z5385 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2246 12),(R (R (R Z6330 u16 16) u80 80) u118 118),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7117 u64 64) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7308 u88 88),(R u65 Z29 65)⟩,⟨Z996,Z4703,(R (R Z7809 u104 104) u118 118),Z996⟩,⟨Z1799,Z5632,Z1799,Z1799⟩,⟨(R (R Z2460 u16 16) u64 64),Z6644,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3795,(R (R Z7441 u16 16) u80 80),Z194⟩,⟨(R (R Z1225 u22 22) u56 56),Z4870,(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z1968,(R Z5789 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2616 113),Z6811,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z4235,Z7525,Z380⟩,⟨Z1409,Z5283,Z1409,Z1409⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨(R Z2998 u124 124),(R (R Z6977 u88 88) u118 118),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4524 u103 103),(R Z7697 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨Z1553,Z5514,Z1553,Z1553⟩,⟨Z2273,Z6412,Z2273,Z2273⟩,⟨Z3333,(R (R Z7173 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R Z7362 u104 104),(R u65 Z62 65)⟩,⟨Z1015,(R Z4787 u84 84),Z1015,Z1015⟩,⟨Z1825,Z5667,Z1825,Z1825⟩,⟨(R u113 Z2508 113),(R Z6730 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3859,(R (R Z7457 u16 16) u80 80),(R u14 Z265 14)⟩,⟨Z1311,(R Z5198 u84 84),Z1311,Z1311⟩,⟨Z1999,Z5841,Z1999,Z1999⟩,⟨(R Z2755 u56 56),Z6837,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z459,Z4375,(R Z7587 u64 64),Z459⟩,⟨(R u12 Z1427 12),(R Z5333 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2197,Z6210,Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z7066,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4563,Z7716,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2317 109),(R Z6468 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3393,(R (R Z7199 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R (R Z7407 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R (R u86 Z1146 86) u118 118),Z4821,(R (R u86 Z1146 86) u118 118),(R (R u86 Z1146 86) u118 118)⟩,⟨Z1847,Z5710,Z1847,Z1847⟩,⟨(R u49 Z2526 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z3885,(R (R (R Z7473 u16 16) u64 64) u80 80),Z318⟩,⟨Z1348,Z5236,Z1348,Z1348⟩,⟨(R Z2053 u56 56),Z5990,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R (R Z2888 u88 88) u118 118) 120),Z6854,(R u120 (R (R Z2888 u88 88) u118 118) 120),(R u120 (R (R Z2888 u88 88) u118 118) 120)⟩⟩,⟨⟨Z512,Z4428,(R Z7637 u88 88),Z512⟩,⟨(R u29 Z1474 29),(R Z5358 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2223,(R (R Z6296 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7085,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4600,(R Z7746 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2334 45),Z6528,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,Z7245,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z8 1)⟩,⟨Z981,Z4651,(R Z7781 u64 64),Z981⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨(R u45 Z2395 45),(R Z6602 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u12 Z159 12),Z3760,(R (R (R (R Z7429 u16 16) u80 80) u88 88) u118 118),(R u12 Z159 12)⟩,⟨Z1194,Z4850,Z1194,Z1194⟩,⟨(R u109 Z1906 109),Z5754,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z359,Z4207,(R Z7502 u88 88),Z359⟩,⟨Z1389,Z5262,Z1389,Z1389⟩,⟨Z2151,Z6064,Z2151,Z2151⟩,⟨(R u60 Z2962 60),Z6890,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4491,(R (R Z7673 u88 88) u118 118),(R Z563 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z5395 u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z6342 u16 16) u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u120 Z3310 120),Z7124,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7316,(R u65 Z34 65)⟩,⟨Z1000,Z4771,(R Z7822 u64 64),Z1000⟩,⟨(R Z1812 u103 103),Z5641,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2482 u104 104),Z6664,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R Z218 u13 13),Z3811,(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z218 u13 13)⟩,⟨(R u29 Z1255 29),(R Z4877 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5797,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u60 Z2637 60),(R Z6819 u88 88),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4248,Z7546,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R Z5290 u103 103),Z1413,Z1413⟩,⟨Z2177,Z6164,Z2177,Z2177⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7000 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4531,Z7701,(R (R u12 Z591 12) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5521,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6426,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3341,(R Z7180 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z7383 u118 118),(R u65 Z66 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R (R Z4791 u84 84) u103 103),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1829,Z5675,Z1829,Z1829⟩,⟨(R u113 Z2512 113),Z6737,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3868,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u86 Z283 86)⟩,⟨Z1323,(R Z5203 u84 84),Z1323,Z1323⟩,⟨Z2031,Z5962,Z2031,Z2031⟩,⟨(R (R Z2760 u22 22) u56 56),Z6841,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4388,(R Z7597 u104 104),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5341 u84 84),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2204,Z6224,Z2204,Z2204⟩,⟨(R u60 Z3061 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4568,(R Z7731 u64 64),(R Z771 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5545,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),(R Z6480 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,Z7212,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨Z1154,Z4828,Z1154,Z1154⟩,⟨Z1854,(R Z5717 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2530 49),(R Z6771 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3983,(R (R (R Z7478 u16 16) u64 64) u80 80),Z328⟩,⟨Z1354,Z5240,Z1354,Z1354⟩,⟨Z2083,(R Z5998 u104 104),Z2083,Z2083⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u118 118) 120),(R (R Z6858 u104 104) u118 118),(R u120 (R (R (R Z2892 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4443,(R (R Z7642 u64 64) u88 88),(R u12 Z519 12)⟩,⟨(R u93 Z1485 93),(R Z5366 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2232,Z2232⟩,⟨(R (R Z3182 u61 61) u64 64),Z7092,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z908 u22 22),Z4604,Z7750,(R Z908 u22 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5575,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6540 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3489,(R Z7256 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R Z986 u84 84),Z4667,(R Z7796 u64 64),(R Z986 u84 84)⟩,⟨Z1763,(R Z5617 u103 103),Z1763,Z1763⟩,⟨(R u109 Z2409 109),(R (R Z6612 u104 104) u118 118),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z174,Z3765,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z174⟩,⟨(R Z1198 u88 88),Z4854,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1927,(R Z5762 u103 103),Z1927,Z1927⟩,⟨(R u113 Z2602 113),Z6799,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z4216,(R Z7509 u88 88),Z366⟩,⟨Z1393,(R Z5269 u103 103),Z1393,Z1393⟩,⟨Z2158,Z6108,Z2158,Z2158⟩,⟨Z2989,(R (R Z6935 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z573 12),Z4506,(R (R Z7686 u64 64) u88 88),(R u12 Z573 12)⟩,⟨(R u29 Z1507 29),(R Z5403 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2257 12),Z6350,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3319,Z7138,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R (R Z7335 u88 88) u104 104),(R u1 Z38 1)⟩,⟨Z1004,Z4775,(R Z7841 u64 64),Z1004⟩,⟨(R Z1817 u103 103),(R Z5655 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6688 u64 64) u118 118),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R (R Z7449 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z4884,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1982,Z5809,Z1982,Z1982⟩,⟨(R u120 Z2666 120),(R Z6823 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4280 u84 84),(R (R Z7570 u88 88) u104 104),(R u1 Z415 1)⟩,⟨Z1418,Z5298,Z1418,Z1418⟩,⟨Z2182,Z6182,Z2182,Z2182⟩,⟨(R u63 Z3018 63),(R Z7028 u118 118),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4536,(R Z7705 u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),Z5525,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,(R (R Z7189 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z4797 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R Z5682 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3876,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u86 Z292 86)⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨Z2037,(R (R Z5972 u16 16) u80 80),Z2037,Z2037⟩,⟨(R u63 Z2804 63),Z6845,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z495,Z4399,(R (R Z7611 u64 64) u104 104),Z495⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5346 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2211,Z6244,Z2211,Z2211⟩,⟨(R u60 Z3068 60),(R (R Z7075 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z776,Z4583,Z7738,Z776⟩,⟨Z1645,Z5552,Z1645,Z1645⟩,⟨(R u109 Z2325 109),Z6496,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R Z7228 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R (R Z7416 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1164,Z4832,Z1164,Z1164⟩,⟨Z1864,Z5723,Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z334,Z4016,(R (R Z7484 u16 16) u80 80),Z334⟩,⟨Z1358,Z5247,Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z6006,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z538,Z4447,(R Z7646 u88 88),Z538⟩,⟨(R u93 Z1489 93),(R Z5373 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2238,(R (R Z6314 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3207,(R Z7107 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z936,(R Z4622 u103 103),(R Z7760 u118 118),Z936⟩,⟨Z1712,(R Z5590 u103 103),Z1712,Z1712⟩,⟨(R u109 Z2358 109),Z6556,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3498,(R Z7266 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7303 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z992,Z4686,(R (R Z7802 u64 64) u104 104),Z992⟩,⟨Z1787,(R Z5625 u103 103),Z1787,Z1787⟩,⟨(R Z2456 u64 64),Z6630,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3773,(R (R Z7437 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1207,Z4862,Z1207,Z1207⟩,⟨Z1940,Z5772,Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R Z6806 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4224 u103 103),Z7516,(R Z375 u16 16)⟩,⟨Z1400,Z5275,Z1400,Z1400⟩,⟨Z2164,Z6128,Z2164,Z2164⟩,⟨(R Z2993 u124 124),(R (R Z6940 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4516,Z7690,(R u12 Z580 12)⟩,⟨(R u93 Z1530 93),Z5510,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6378,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7347,(R u1 Z42 1)⟩,⟨Z1008,Z4779,Z1008,Z1008⟩,⟨Z1821,Z5663,Z1821,Z1821⟩,⟨(R u49 Z2495 49),Z6714,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3825,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u14 Z249 14)⟩,⟨(R u93 Z1293 93),Z4896,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1989,(R Z5823 u103 103),Z1989,Z1989⟩,⟨(R u113 Z2726 113),Z6830,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4308 u84 84),(R Z7580 u104 104),(R u65 Z441 65)⟩,⟨(R u60 Z1422 60),(R Z5329 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2186,Z6192,Z2186,Z2186⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7056 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4555,(R Z7709 u104 104),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1581 93),Z5532,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),(R Z6456 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R (R Z7193 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u1 Z90 1)⟩,⟨(R (R u86 Z1142 86) u88 88),Z4816,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨Z2522,(R Z6756 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z309,Z3881,(R (R (R Z7469 u16 16) u80 80) u118 118),Z309⟩,⟨Z1344,Z5229,Z1344,Z1344⟩,⟨Z2045,Z5980,Z2045,Z2045⟩,⟨(R u120 Z2817 120),Z6849,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4415,(R Z7632 u64 64),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),(R Z5353 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2217,(R Z6264 u104 104),Z2217,Z2217⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4592 u103 103),(R Z7742 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5559 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,(R Z7235 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R (R Z7421 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1172,Z4839,Z1172,Z1172⟩,⟨Z1868,(R Z5730 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2558 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4027,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z348 u103 103)⟩,⟨Z1369,Z5251,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R Z6868 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,Z4452,(R (R Z7655 u88 88) u118 118),Z555⟩,⟨(R u93 Z1493 93),(R Z5377 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2242,(R (R Z6322 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7112 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z944,(R Z4626 u103 103),(R (R Z7771 u104 104) u118 118),Z944⟩,⟨Z1736,Z5598,Z1736,Z1736⟩,⟨(R Z2381 u78 78),(R Z6572 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3506,Z7276,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R Z7292 u64 64),(R u1 Z4 1)⟩,⟨Z962,(R Z4632 u103 103),Z7776,Z962⟩,⟨Z1753,Z5603,Z1753,Z1753⟩,⟨(R u45 Z2386 45),Z6592,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u12 Z146 12),Z3756,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u12 Z146 12)⟩,⟨Z1190,Z4844,Z1190,Z1190⟩,⟨(R u45 Z1886 45),Z5741,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2579 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z4043,(R Z7496 u118 118),Z353⟩,⟨Z1384,Z5259,Z1384,Z1384⟩,⟨Z2145,Z6052,Z2145,Z2145⟩,⟨(R u60 Z2957 60),(R Z6882 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4486,(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5388 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2248 60),(R (R (R Z6332 u16 16) u80 80) u118 118),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u120 Z3304 120),Z7119,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7310,(R u65 Z30 65)⟩,⟨Z997,Z4704,(R (R Z7816 u64 64) u104 104),Z997⟩,⟨Z1800,Z5633,Z1800,Z1800⟩,⟨(R (R Z2461 u16 16) u64 64),Z6648,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R (R Z7442 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1226 u56 56),Z4871,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5790 u103 103),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4236,Z7528,(R (R Z401 u80 80) u104 104)⟩,⟨Z1410,(R Z5285 u103 103),Z1410,Z1410⟩,⟨Z2174,(R Z6152 u118 118),Z2174,Z2174⟩,⟨Z2999,(R Z6984 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4527,Z7698,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5515,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2279,Z6416,Z2279,Z2279⟩,⟨Z3335,Z7175,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7370 u104 104),(R u65 Z63 65)⟩,⟨Z1042,(R Z4788 u84 84),Z1042,Z1042⟩,⟨Z1826,Z5670,Z1826,Z1826⟩,⟨(R u113 Z2509 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3860,(R (R Z7458 u16 16) u80 80),(R Z270 u22 22)⟩,⟨Z1317,(R (R Z5200 u84 84) u103 103),Z1317,Z1317⟩,⟨Z2001,Z5845,Z2001,Z2001⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z6838 u64 64),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4377,Z7588,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5334 u84 84),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨(R u60 Z3055 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z750 u13 13),Z4564,(R Z7718 u118 118),(R Z750 u13 13)⟩,⟨Z1606,Z5537,Z1606,Z1606⟩,⟨(R u109 Z2318 109),(R Z6470 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R Z7200 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,(R (R Z7408 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R (R (R u86 Z1147 86) u88 88) u118 118),Z4824,(R (R (R u86 Z1147 86) u88 88) u118 118),(R (R (R u86 Z1147 86) u88 88) u118 118)⟩,⟨Z1848,Z5711,Z1848,Z1848⟩,⟨(R u49 Z2527 49),Z6766,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z320,Z3886,(R (R (R Z7474 u16 16) u80 80) u118 118),Z320⟩,⟨Z1349,Z5237,Z1349,Z1349⟩,⟨(R Z2054 u56 56),Z5992,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120),(R Z6855 u64 64),(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u12 Z513 12),Z4432,(R (R Z7638 u88 88) u118 118),(R u12 Z513 12)⟩,⟨(R u29 Z1477 29),(R Z5363 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,(R (R Z6298 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3158,Z7086,Z3158,Z3158⟩⟩,⟨⟨Z883,Z4601,(R (R Z7747 u64 64) u104 104),Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5567,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2335 45),Z6534,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3465,Z7246,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R (R Z7296 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z983 u84 84),Z4655,(R Z7782 u118 118),(R Z983 u84 84)⟩,⟨Z1760,Z5611,Z1760,Z1760⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6604 u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨Z160,Z3762,(R (R (R Z7430 u16 16) u80 80) u88 88),Z160⟩,⟨(R Z1195 u88 88),(R Z4851 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1917 109),Z5756,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),(R Z6794 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z360,Z4211,(R Z7505 u88 88),Z360⟩,⟨Z1390,Z5263,Z1390,Z1390⟩,⟨Z2152,(R Z6070 u104 104),Z2152,Z2152⟩,⟨Z2965,Z6906,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z567 12),Z4492,(R (R Z7679 u88 88) u118 118),(R u12 Z567 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5397 u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u60 Z2254 60),(R (R Z6344 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7125,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z7318,Z35⟩,⟨Z1001,Z4772,(R Z7831 u64 64),Z1001⟩,⟨(R Z1813 u103 103),Z5645,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6668,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R (R Z7446 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1260 29),(R Z4878 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1975 u118 118),Z5800,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u60 Z2648 60),(R Z6820 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4264 u84 84),(R Z7552 u118 118),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1414,Z5292,Z1414,Z1414⟩,⟨Z2178,(R Z6168 u64 64),Z2178,Z2178⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7009 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4532,Z7702,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5522,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6428,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R Z7387 u64 64),(R u65 Z67 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R Z4792 u84 84),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1830,Z5678,Z1830,Z1830⟩,⟨(R u113 Z2513 113),Z6741,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3873,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u86 Z285 86)⟩,⟨Z1327,(R Z5206 u84 84),Z1327,Z1327⟩,⟨Z2032,Z5964,Z2032,Z2032⟩,⟨Z2787,Z6842,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z474 12),(R Z4392 u103 103),Z7599,(R u12 Z474 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5342 u84 84),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2205,Z6228,Z2205,Z2205⟩,⟨(R u60 Z3062 60),(R (R Z7072 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4569,(R Z7732 u64 64),(R Z772 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5546,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R Z6484 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7216,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R (R Z7412 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1155,Z4829,Z1155,Z1155⟩,⟨Z1858,Z5718,Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z6772,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,Z3984,(R (R (R Z7479 u16 16) u80 80) u118 118),Z329⟩,⟨Z1355,Z5241,Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R Z6000 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z6859 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z521 12),Z4444,(R Z7643 u88 88),(R u12 Z521 12)⟩,⟨(R u93 Z1486 93),(R Z5367 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2235,(R (R Z6306 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3196,Z7093,Z3196,Z3196⟩⟩,⟨⟨(R u86 Z926 86),Z4615,Z7752,(R u86 Z926 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5579,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6544,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3491,(R Z7257 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R (R Z7300 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z988,Z4668,(R Z7797 u104 104),Z988⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R u109 Z2412 109),(R Z6616 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z180,Z3767,(R (R Z7434 u16 16) u80 80),Z180⟩,⟨(R Z1199 u88 88),Z4857,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1934,(R Z5763 u103 103),Z1934,Z1934⟩,⟨(R u113 Z2603 113),Z6800,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,Z4219,(R Z7510 u88 88),Z369⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨Z2159,(R (R Z6112 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2990,(R (R Z6936 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z574 12),Z4507,(R (R Z7687 u64 64) u88 88),(R u12 Z574 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5406 u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6352,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3320,Z7143,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z7344,(R u1 Z39 1)⟩,⟨Z1005,(R Z4776 u103 103),(R Z7842 u64 64),Z1005⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨(R (R Z2487 u80 80) u104 104),Z6692,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3821,(R (R Z7450 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),Z4887,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,(R Z5817 u103 103),Z1983,Z1983⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6825 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4288 u84 84),(R Z7571 u88 88),(R u1 Z421 1)⟩,⟨(R u12 Z1419 12),Z5301,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2183,Z6184,Z2183,Z2183⟩,⟨Z3041,(R (R Z7038 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4546,(R Z7706 u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5526,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2302 45),Z6444,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3359,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R (R Z7400 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),Z4813,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,(R Z5685 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2518 113),(R Z6752 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3878,(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z295 u78 78)⟩,⟨Z1333,Z5226,Z1333,Z1333⟩,⟨Z2039,Z5974,Z2039,Z2039⟩,⟨(R u63 Z2805 63),Z6846,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z505,Z4403,Z7612,Z505⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5347 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2212,(R Z6248 u88 88),Z2212,Z2212⟩,⟨(R u60 Z3072 60),(R (R Z7076 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4584,Z7739,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5553,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2326 109),Z6500,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R Z7229 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R (R Z7417 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1167,Z4833,Z1167,Z1167⟩,⟨(R Z1865 u104 104),(R Z5725 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2552 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,(R Z4020 u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),Z340⟩,⟨Z1359,Z5248,Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z6008,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),Z6863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,Z4449,(R (R Z7647 u88 88) u118 118),Z550⟩,⟨(R u93 Z1490 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2239,(R (R Z6316 u16 16) u80 80),Z2239,Z2239⟩,⟨(R Z3208 u118 118),(R Z7108 u88 88),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z941,(R Z4623 u103 103),(R Z7768 u64 64),Z941⟩,⟨Z1723,Z5592,Z1723,Z1723⟩,⟨(R u109 Z2360 109),Z6560,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3500,(R Z7269 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7305 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z993,Z4687,(R (R Z7803 u104 104) u118 118),Z993⟩,⟨Z1788,(R Z5626 u103 103),Z1788,Z1788⟩,⟨(R Z2457 u16 16),Z6632,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3774,(R (R Z7438 u16 16) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨Z1209,Z4863,Z1209,Z1209⟩,⟨Z1943,Z5774,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6808,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4226,(R Z7517 u118 118),(R Z377 u16 16)⟩,⟨Z1406,(R Z5277 u103 103),Z1406,Z1406⟩,⟨Z2165,Z6132,Z2165,Z2165⟩,⟨(R Z2994 u124 124),(R (R (R Z6941 u16 16) u80 80) u118 118),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4519,Z7691,(R u12 Z581 12)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5511,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6402 u88 88),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3327,(R Z7158 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7351,(R u1 Z43 1)⟩,⟨Z1009,Z4782,Z1009,Z1009⟩,⟨Z1822,(R Z5664 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2505 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3830,(R (R Z7454 u16 16) u80 80),(R u14 Z256 14)⟩,⟨(R u93 Z1299 93),(R Z5194 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1993,(R Z5826 u103 103),Z1993,Z1993⟩,⟨(R Z2731 u118 118),(R Z6831 u104 104),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4369,Z7581,(R u65 Z446 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5330 u84 84),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2187,Z6194,Z2187,Z2187⟩,⟨(R (R Z3048 u124 124) u127 127),Z7057,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z724,Z4556,(R Z7710 u104 104),Z724⟩,⟨(R u93 Z1582 93),Z5533,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2314 109),(R Z6460 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R (R Z7404 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R (R (R u86 Z1143 86) u88 88) u118 118),(R Z4818 u103 103),(R (R (R u86 Z1143 86) u88 88) u118 118),(R (R (R u86 Z1143 86) u88 88) u118 118)⟩,⟨Z1838,Z5700,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z6757,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z310,Z3882,(R (R Z7470 u16 16) u80 80),Z310⟩,⟨Z1345,Z5230,Z1345,Z1345⟩,⟨Z2048,(R Z5982 u88 88),Z2048,Z2048⟩,⟨(R u120 Z2820 120),Z6850,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4416,(R Z7633 u88 88),(R Z509 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5354 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2219,Z6280,Z2219,Z2219⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4595,(R (R Z7743 u104 104) u118 118),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5560 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 Z2331 45),(R Z6516 u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,Z7238,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1173,Z4840,Z1173,Z1173⟩,⟨(R Z1869 u104 104),Z5732,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2574 u118 118),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z349 u103 103),Z4028,(R Z7489 u88 88),(R Z349 u103 103)⟩,⟨Z1370,Z5252,Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z6024,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z6869 u118 118),Z2942,Z2942⟩⟩,⟨⟨Z556,Z4462,(R (R Z7659 u64 64) u88 88),Z556⟩,⟨(R u93 Z1494 93),(R Z5380 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2243,(R (R Z6324 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7113 u88 88) u118 118),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z946,(R Z4627 u103 103),(R Z7772 u104 104),Z946⟩,⟨Z1749,Z5599,Z1749,Z1749⟩,⟨Z2382,Z6576,Z2382,Z2382⟩,⟨Z3512,(R Z7277 u64 64),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R (R Z7293 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z979,(R Z4643 u103 103),Z7778,Z979⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u45 Z2393 45),Z6596,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u12 Z149 12),Z3758,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u12 Z149 12)⟩,⟨Z1192,Z4847,Z1192,Z1192⟩,⟨Z1894,Z5745,Z1894,Z1894⟩,⟨(R u49 Z2586 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z356,Z4044,(R Z7500 u64 64),Z356⟩,⟨Z1385,(R Z5260 u103 103),Z1385,Z1385⟩,⟨Z2146,(R Z6056 u88 88),Z2146,Z2146⟩,⟨(R u60 Z2958 60),(R Z6883 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4487,(R Z7670 u88 88),(R Z561 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2249 12),(R (R Z6336 u16 16) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u120 Z3305 120),(R Z7120 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7311,(R u65 Z31 65)⟩,⟨Z998,(R Z4768 u84 84),(R (R Z7817 u64 64) u104 104),Z998⟩,⟨Z1801,Z5636,Z1801,Z1801⟩,⟨Z2467,(R Z6656 u118 118),Z2467,Z2467⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z201 1)⟩,⟨(R (R Z1227 u22 22) u56 56),Z4874,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R Z1972 u104 104),(R Z5791 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2626,(R Z6813 u118 118),Z2626,Z2626⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4246,Z7529,(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,(R Z5286 u103 103),Z1411,Z1411⟩,⟨Z2175,Z6156,Z2175,Z2175⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6989,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u12 Z589 12),Z4528,Z7699,(R u12 Z589 12)⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6420 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3337,(R Z7176 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R Z7375 u104 104),(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),(R Z4789 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,(R Z5672 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z6735,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3861,(R (R Z7459 u16 16) u80 80),(R u86 Z276 86)⟩,⟨Z1321,(R Z5201 u84 84),Z1321,Z1321⟩,⟨Z2002,Z5855,Z2002,Z2002⟩,⟨(R (R Z2757 u22 22) u56 56),Z6839,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4380,(R Z7589 u104 104),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u12 Z1430 12),(R Z5335 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2199,(R Z6216 u118 118),Z2199,Z2199⟩,⟨(R u60 Z3056 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z767,Z4565,Z7720,Z767⟩,⟨(R Z1628 u64 64),Z5540,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2319 109),(R Z6472 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,(R (R Z7409 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1148,Z4826,Z1148,Z1148⟩,⟨Z1852,Z5712,Z1852,Z1852⟩,⟨(R u49 Z2528 49),Z6768,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z323,Z3934,(R (R Z7476 u16 16) u80 80),Z323⟩,⟨Z1352,Z5238,Z1352,Z1352⟩,⟨(R Z2055 u56 56),Z5994,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R (R (R Z2890 u88 88) u104 104) u118 118) 120),(R Z6856 u104 104),(R u120 (R (R (R Z2890 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2890 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u12 Z517 12),Z4436,(R Z7639 u88 88),(R u12 Z517 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5364 u84 84),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2225,(R (R Z6300 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3176,Z7089,Z3176,Z3176⟩⟩,⟨⟨(R Z906 u22 22),Z4602,Z7748,(R Z906 u22 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5570,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6536,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3467,Z7250,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R (R Z7297 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z984 u84 84),Z4656,(R Z7786 u64 64),(R Z984 u84 84)⟩,⟨Z1761,Z5612,Z1761,Z1761⟩,⟨(R u45 Z2397 45),(R Z6606 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3763,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u12 Z161 12)⟩,⟨(R Z1196 u88 88),Z4852,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1920 u103 103),Z5759,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z6796,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z363,Z4212,(R Z7506 u88 88),Z363⟩,⟨Z1391,Z5266,Z1391,Z1391⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨Z2978,(R Z6909 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z568 12),Z4495,(R (R (R Z7681 u64 64) u88 88) u118 118),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),(R Z5398 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2255 12),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3317,Z7126,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,Z7323,(R u1 Z36 1)⟩,⟨Z1002,Z4773,(R Z7832 u64 64),Z1002⟩,⟨(R Z1814 u103 103),Z5653,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2484 u80 80),(R Z6676 u118 118),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R (R Z7447 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u29 Z1267 29),(R Z4881 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5802,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2651 u56 56),(R (R Z6821 u88 88) u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z406,(R Z4270 u84 84),(R Z7556 u64 64),Z406⟩,⟨(R u12 Z1416 12),Z5293,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2179,(R (R Z6174 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u60 Z3009 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4534,Z7703,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5523,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2297 45),(R Z6432 u118 118),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,Z7182,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R Z7397 u64 64),(R u65 Z68 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R Z4793 u84 84),(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1831,(R Z5680 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2514 113),Z6742,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z286,Z3874,(R (R (R (R Z7463 u16 16) u80 80) u104 104) u118 118),Z286⟩,⟨Z1328,Z5222,Z1328,Z1328⟩,⟨Z2034,Z5968,Z2034,Z2034⟩,⟨(R u63 Z2801 63),(R Z6843 u118 118),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u12 Z475 12),Z4395,(R Z7605 u104 104),(R u12 Z475 12)⟩,⟨Z1440,(R Z5343 u84 84),Z1440,Z1440⟩,⟨Z2209,(R (R Z6234 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3066 60),(R (R Z7073 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4571,(R Z7733 u104 104),(R Z773 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5549,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),(R Z6488 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,Z7224,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R (R Z7413 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1158,(R Z4830 u103 103),Z1158,Z1158⟩,⟨Z1859,Z5719,Z1859,Z1859⟩,⟨(R u49 Z2532 49),(R Z6774 u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z4008,(R (R (R Z7481 u16 16) u80 80) u118 118),Z331⟩,⟨Z1356,Z5242,Z1356,Z1356⟩,⟨(R u45 Z2096 45),Z6002,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2901 49),(R Z6860 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4445,(R (R Z7644 u88 88) u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1487 93),(R Z5368 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2236,(R (R Z6310 u16 16) u80 80),Z2236,Z2236⟩,⟨(R Z3205 u118 118),(R Z7095 u88 88),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u86 Z927 86),Z4616,(R Z7754 u118 118),(R u86 Z927 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2356 109),Z6548,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,Z7259,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z7301 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z990,Z4675,(R Z7800 u104 104),Z990⟩,⟨Z1770,Z5620,Z1770,Z1770⟩,⟨(R u109 Z2421 109),(R Z6620 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3769,(R (R Z7435 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1200,(R Z4860 u103 103),Z1200,Z1200⟩,⟨Z1936,(R Z5766 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R Z6801 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z4220,(R (R Z7511 u64 64) u88 88),Z372⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨Z2160,Z6120,Z2160,Z2160⟩,⟨Z2991,(R (R Z6937 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z575 12),Z4508,Z7688,(R u12 Z575 12)⟩,⟨(R u93 Z1527 93),(R Z5410 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2259 60),(R Z6354 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3321,(R (R Z7151 u64 64) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R Z7345 u104 104),(R u1 Z40 1)⟩,⟨Z1006,Z4777,(R Z7851 u64 64),Z1006⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨(R u49 Z2490 49),Z6696,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3823,(R (R Z7451 u16 16) u80 80),Z244⟩,⟨(R u93 Z1287 93),Z4889,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,(R Z5818 u103 103),Z1984,Z1984⟩,⟨(R u49 Z2682 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4296 u84 84),(R Z7572 u88 88),(R u65 Z434 65)⟩,⟨(R u60 Z1420 60),Z5305,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2184,(R Z6188 u88 88),Z2184,Z2184⟩,⟨Z3045,(R Z7052 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4547,(R (R Z7707 u104 104) u118 118),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5527,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2306 45),(R Z6448 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3370,(R (R Z7191 u16 16) u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R (R Z7401 u16 16) u80 80),Z88⟩,⟨(R u86 Z1127 86),Z4814,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1835,Z5688,Z1835,Z1835⟩,⟨(R u113 Z2519 113),Z6753,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3879,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z300⟩,⟨Z1335,(R Z5227 u103 103),Z1335,Z1335⟩,⟨Z2041,Z5976,Z2041,Z2041⟩,⟨(R u63 Z2807 63),(R Z6847 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4404,(R Z7618 u118 118),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5350 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2214,Z6256,Z2214,Z2214⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7077 u16 16) u80 80) u118 118),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4589 u103 103),(R Z7740 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z5554,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2328 109),(R Z6504 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R (R Z7230 u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R (R (R Z7418 u16 16) u80 80) u118 118),(R u65 Z126 65)⟩,⟨Z1170,Z4836,Z1170,Z1170⟩,⟨(R Z1866 u104 104),(R Z5726 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2556 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z4023,(R (R Z7486 u16 16) u80 80),Z343⟩,⟨Z1360,Z5249,Z1360,Z1360⟩,⟨(R u109 Z2116 109),(R Z6012 u118 118),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R Z6864 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z4450,(R (R Z7652 u88 88) u104 104),Z551⟩,⟨(R u93 Z1491 93),(R Z5375 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2240,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2240,Z2240⟩,⟨(R Z3209 u118 118),(R Z7109 u88 88),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z942,(R Z4624 u103 103),(R Z7769 u104 104),Z942⟩,⟨Z1733,Z5593,Z1733,Z1733⟩,⟨(R u109 Z2361 109),Z6564,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3501,(R (R Z7271 u64 64) u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z994,Z4688,(R Z7805 u104 104),Z994⟩,⟨Z1789,(R Z5627 u103 103),Z1789,Z1789⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6636 u118 118),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3793,(R (R (R Z7439 u16 16) u80 80) u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨Z1218,Z4866,Z1218,Z1218⟩,⟨Z1946,Z5777,Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4227,Z7519,(R Z378 u16 16)⟩,⟨Z1407,Z5279,Z1407,Z1407⟩,⟨Z2166,Z6136,Z2166,Z2166⟩,⟨(R Z2995 u124 124),(R (R Z6944 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z585 12),Z4520,Z7694,(R u12 Z585 12)⟩,⟨(R u93 Z1533 93),Z5512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2269,(R Z6404 u88 88),Z2269,Z2269⟩,⟨Z3328,(R Z7164 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7354 u104 104),(R u1 Z44 1)⟩,⟨Z1011,(R Z4785 u84 84),Z1011,Z1011⟩,⟨Z1823,Z5665,Z1823,Z1823⟩,⟨(R u113 Z2506 113),(R Z6723 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3854,(R (R Z7455 u16 16) u80 80),(R u14 Z258 14)⟩,⟨Z1304,(R Z5196 u84 84),Z1304,Z1304⟩,⟨Z1996,(R Z5830 u103 103),Z1996,Z1996⟩,⟨Z2742,Z6832,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z447 65),Z4372,Z7582,(R u65 Z447 65)⟩,⟨(R u12 Z1425 12),(R Z5331 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2188,(R Z6202 u104 104),Z2188,Z2188⟩,⟨(R Z3049 u124 124),Z7059,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4560 u103 103),(R (R Z7711 u64 64) u104 104),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R Z5534 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,(R (R Z7195 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R (R Z7405 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R (R (R u86 Z1144 86) u88 88) u118 118),Z4819,(R (R (R u86 Z1144 86) u88 88) u118 118),(R (R (R u86 Z1144 86) u88 88) u118 118)⟩,⟨Z1840,Z5708,Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z315,Z3883,(R (R Z7471 u16 16) u80 80),Z315⟩,⟨Z1346,Z5233,Z1346,Z1346⟩,⟨(R Z2051 u56 56),(R Z5984 u88 88),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6851 u118 118),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4425,(R Z7634 u88 88),(R Z510 u78 78)⟩,⟨(R u29 Z1470 29),(R (R Z5355 u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2220,Z6288,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7082,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4596,(R Z7744 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5561 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 Z2332 45),Z6520,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3462,Z7241,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z1174,(R Z4841 u103 103),Z1174,Z1174⟩,⟨(R Z1870 u104 104),Z5733,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2575,(R (R Z6786 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z350 u103 103),Z4031,Z7490,(R Z350 u103 103)⟩,⟨Z1380,Z5253,Z1380,Z1380⟩,⟨Z2133,(R Z6028 u64 64),Z2133,Z2133⟩,⟨Z2946,(R Z6873 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z557,Z4472,(R (R Z7660 u88 88) u104 104),Z557⟩,⟨(R u93 Z1495 93),(R Z5383 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2244,(R (R Z6326 u16 16) u80 80),Z2244,Z2244⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7114 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z957,(R Z4628 u103 103),(R Z7773 u104 104),Z957⟩,⟨Z1750,(R Z5600 u103 103),Z1750,Z1750⟩,⟨(R u45 Z2383 45),Z6580,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3536,(R Z7278 u118 118),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R (R Z7294 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z980,(R Z4644 u103 103),Z7780,Z980⟩,⟨Z1756,(R Z5609 u103 103),Z1756,Z1756⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6600 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u12 Z158 12),Z3759,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u12 Z158 12)⟩,⟨Z1193,Z4849,Z1193,Z1193⟩,⟨(R u109 Z1905 109),(R Z5753 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z357,Z4203,(R Z7501 u88 88),Z357⟩,⟨Z1388,Z5261,Z1388,Z1388⟩,⟨Z2150,Z6062,Z2150,Z2150⟩,⟨(R u60 Z2959 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4490,(R (R Z7672 u64 64) u88 88),(R Z562 u76 76)⟩,⟨Z1500,(R (R Z5392 u84 84) u103 103),Z1500,Z1500⟩,⟨(R u60 Z2250 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3306,(R Z7123 u118 118),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7314,(R u65 Z32 65)⟩,⟨Z999,Z4770,(R Z7818 u118 118),Z999⟩,⟨Z1811,Z5638,Z1811,Z1811⟩,⟨Z2473,Z6660,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z207 1),Z3810,(R (R Z7444 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1254,(R Z4876 u103 103),Z1254,Z1254⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5794 u103 103),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2628,(R Z6817 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4247,Z7533,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1412,(R Z5287 u103 103),Z1412,Z1412⟩,⟨Z2176,Z6160,Z2176,Z2176⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6990,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4529,(R Z7700 u118 118),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1556 29),Z5519,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6424,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3339,Z7177,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R (R Z7376 u64 64) u104 104),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),(R Z4790 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z5674,Z1828,Z1828⟩,⟨(R u113 Z2511 113),(R Z6736 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z3866,(R (R (R Z7460 u16 16) u64 64) u80 80),Z277⟩,⟨Z1322,(R Z5202 u84 84),Z1322,Z1322⟩,⟨Z2003,Z5960,Z2003,Z2003⟩,⟨(R (R Z2758 u22 22) u56 56),(R Z6840 u104 104),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4384,Z7591,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u60 Z1431 60),(R Z5338 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2203,Z6220,Z2203,Z2203⟩,⟨(R u60 Z3060 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z768,Z4567,(R Z7722 u64 64),Z768⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5543 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2320 109),(R (R Z6476 u88 88) u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,(R Z7203 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z1149,Z4827,Z1149,Z1149⟩,⟨Z1853,Z5715,Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z6770,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z325,Z3938,(R (R Z7477 u16 16) u80 80),Z325⟩,⟨Z1353,(R Z5239 u103 103),Z1353,Z1353⟩,⟨(R Z2056 u56 56),Z5996,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6857 u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z518 12),Z4442,(R Z7640 u88 88),(R u12 Z518 12)⟩,⟨(R u93 Z1484 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2229,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2229,Z2229⟩,⟨(R (R Z3181 u61 61) u64 64),Z7091,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z907,Z4603,(R Z7749 u118 118),Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2337 45),(R Z6538 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,(R Z7252 u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R (R Z7298 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z985 u84 84),Z4666,(R Z7788 u118 118),(R Z985 u84 84)⟩,⟨Z1762,Z5615,Z1762,Z1762⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6608 u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z164,Z3764,(R (R (R Z7432 u16 16) u80 80) u88 88),Z164⟩,⟨(R Z1197 u88 88),Z4853,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1924,(R Z5761 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z6797,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z365,Z4215,(R (R Z7507 u88 88) u118 118),Z365⟩,⟨Z1392,Z5268,Z1392,Z1392⟩,⟨Z2157,(R Z6084 u118 118),Z2157,Z2157⟩,⟨Z2979,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z569 12),Z4496,(R (R Z7684 u64 64) u88 88),(R u12 Z569 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5401 u84 84),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u60 Z2256 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3318,(R Z7136 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7324 u104 104),(R u1 Z37 1)⟩,⟨Z1003,Z4774,(R Z7834 u118 118),Z1003⟩,⟨Z1815,Z5654,Z1815,Z1815⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6680 u118 118),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R (R (R Z7448 u16 16) u80 80) u118 118),(R u65 Z232 65)⟩,⟨Z1278,Z4883,Z1278,Z1278⟩,⟨Z1978,Z5805,Z1978,Z1978⟩,⟨(R u120 Z2660 120),(R Z6822 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4276 u84 84),(R Z7567 u88 88),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),Z5296,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2180,(R (R Z6176 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u63 Z3011 63),(R Z7022 u118 118),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4535,(R Z7704 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5524 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2298 45),Z6436,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3353,(R (R Z7188 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R (R Z7398 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z4794 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,(R Z5681 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z6748,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3875,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u86 Z289 86)⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨Z2035,(R (R Z5970 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u63 Z2802 63),Z6844,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u14 Z478 14),Z4397,(R Z7610 u104 104),(R u14 Z478 14)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5345 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2210,(R (R Z6236 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3067 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4572,(R Z7736 u118 118),(R Z774 u80 80)⟩,⟨Z1639,(R Z5551 u103 103),Z1639,Z1639⟩,⟨(R u109 Z2324 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,Z7225,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z117 65)⟩,⟨Z1161,Z4831,Z1161,Z1161⟩,⟨Z1860,Z5720,Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,Z4012,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u118 118),Z332⟩,⟨Z1357,Z5245,Z1357,Z1357⟩,⟨Z2107,Z6004,Z2107,Z2107⟩,⟨(R u49 Z2907 49),(R Z6861 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z531,Z4446,(R Z7645 u88 88),Z531⟩,⟨(R u93 Z1488 93),(R Z5371 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2237,(R (R Z6312 u16 16) u80 80),Z2237,Z2237⟩,⟨(R Z3206 u118 118),Z7101,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4621 u103 103),(R Z7758 u64 64),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2357 109),(R Z6552 u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3496,(R Z7265 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R (R (R Z7302 u16 16) u80 80) u118 118),(R u65 Z24 65)⟩,⟨Z991,Z4676,(R Z7801 u104 104),Z991⟩,⟨Z1786,Z5623,Z1786,Z1786⟩,⟨Z2435,(R Z6624 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R Z189 u76 76),Z3771,(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z189 u76 76)⟩,⟨Z1206,Z4861,Z1206,Z1206⟩,⟨Z1937,Z5769,Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R Z6805 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4223 u103 103),Z7512,(R Z374 u16 16)⟩,⟨Z1396,Z5272,Z1396,Z1396⟩,⟨Z2162,(R Z6124 u88 88),Z2162,Z2162⟩,⟨Z2992,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z579 12),Z4515,(R Z7689 u104 104),(R u12 Z579 12)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5509,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u12 Z2260 12),(R Z6356 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3323,Z7154,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,Z7346,(R u1 Z41 1)⟩,⟨Z1007,Z4778,(R Z7852 u64 64),Z1007⟩,⟨Z1820,Z5661,Z1820,Z1820⟩,⟨(R u49 Z2491 49),Z6704,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3824,(R (R (R Z7452 u16 16) u64 64) u80 80),Z247⟩,⟨(R u93 Z1292 93),Z4892,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,(R Z5821 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6829,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u84 84),(R (R Z7577 u64 64) u88 88),(R u65 Z440 65)⟩,⟨(R u12 Z1421 12),(R Z5328 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2185,Z6190,Z2185,Z2185⟩,⟨(R (R Z3046 u124 124) u127 127),Z7054,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4548,(R Z7708 u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z5530,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6452 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3373,(R (R Z7192 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R (R Z7402 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u86 Z1138 86),Z4815,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1836,Z5693,Z1836,Z1836⟩,⟨(R u113 Z2521 113),Z6755,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z308,Z3880,(R (R Z7468 u16 16) u80 80),Z308⟩,⟨Z1342,Z5228,Z1342,Z1342⟩,⟨Z2043,Z5978,Z2043,Z2043⟩,⟨(R Z2810 u56 56),(R Z6848 u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4414,(R Z7622 u64 64),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5352 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2215,Z6260,Z2215,Z2215⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4591 u103 103),(R Z7741 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z5557,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2329,Z6508,Z2329,Z2329⟩,⟨Z3456,(R Z7232 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R (R Z7419 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1171,Z4838,Z1171,Z1171⟩,⟨(R Z1867 u104 104),(R Z5727 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2557 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z4024,(R (R (R Z7487 u16 16) u64 64) u80 80),Z347⟩,⟨Z1368,(R Z5250 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),Z6865,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z4451,(R Z7654 u88 88),Z554⟩,⟨(R u93 Z1492 93),(R Z5376 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2241,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3229 63),(R (R Z7110 u88 88) u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z943,(R Z4625 u103 103),(R Z7770 u104 104),Z943⟩,⟨Z1735,Z5596,Z1735,Z1735⟩,⟨(R u109 Z2363 109),(R Z6568 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3505,Z7274,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,Z7307,(R u65 Z28 65)⟩,⟨Z995,Z4702,(R (R Z7807 u64 64) u104 104),Z995⟩,⟨Z1791,(R Z5630 u103 103),Z1791,Z1791⟩,⟨(R (R Z2459 u16 16) u64 64),Z6640,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3794,(R (R Z7440 u16 16) u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1224 u22 22) u56 56),Z4869,(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨(R u113 Z2615 113),(R Z6810 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4231,Z7522,(R Z379 u16 16)⟩,⟨Z1408,Z5280,Z1408,Z1408⟩,⟨Z2170,Z6144,Z2170,Z2170⟩,⟨(R Z2996 u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4523 u103 103),(R Z7696 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 (R u86 Z1535 86) 93),(R Z5513 u103 103),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨Z2270,Z6408,Z2270,Z2270⟩,⟨Z3331,(R Z7172 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7357 u118 118),(R u1 Z45 1)⟩,⟨Z1014,(R Z4786 u84 84),Z1014,Z1014⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R u113 Z2507 113),(R Z6726 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3858,(R (R (R Z7456 u16 16) u80 80) u118 118),(R u14 Z262 14)⟩,⟨Z1307,(R Z5197 u84 84),Z1307,Z1307⟩,⟨Z1998,Z5838,Z1998,Z1998⟩,⟨Z2751,Z6833,Z2751,Z2751⟩⟩,⟨⟨Z455,Z4373,(R Z7583 u118 118),Z455⟩,⟨(R u60 Z1426 60),(R (R Z5332 u84 84) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2189,(R Z6204 u104 104),Z2189,Z2189⟩,⟨(R (R Z3050 u124 124) u127 127),Z7061,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4561,Z7712,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z5535,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2316 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3390,(R (R (R Z7197 u16 16) u80 80) u118 118),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R (R (R Z7406 u16 16) u80 80) u118 118),(R u1 Z99 1)⟩,⟨(R (R (R u86 Z1145 86) u88 88) u118 118),Z4820,(R (R (R u86 Z1145 86) u88 88) u118 118),(R (R (R u86 Z1145 86) u88 88) u118 118)⟩,⟨Z1846,(R Z5709 u103 103),Z1846,Z1846⟩,⟨(R u49 Z2525 49),(R Z6763 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z317,Z3884,(R (R Z7472 u16 16) u80 80),Z317⟩,⟨Z1347,Z5235,Z1347,Z1347⟩,⟨Z2052,Z5988,Z2052,Z2052⟩,⟨(R u120 Z2871 120),Z6853,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4426,(R (R Z7635 u88 88) u104 104),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1473 29),(R Z5357 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2222,(R (R Z6294 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7083 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4599,(R Z7745 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R Z5564 u103 103),Z1659,Z1659⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6524,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3463,(R Z7243 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R (R (R Z7424 u16 16) u80 80) u88 88),Z139⟩,⟨Z1186,Z4842,Z1186,Z1186⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u49 Z2576 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4032,Z7494,(R Z351 u103 103)⟩,⟨Z1382,Z5256,Z1382,Z1382⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨(R u60 Z2947 60),(R Z6875 u118 118),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z558,(R Z4481 u103 103),(R (R Z7661 u88 88) u104 104),Z558⟩,⟨(R u93 Z1496 93),(R Z5384 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2245 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7116 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z959,(R Z4629 u103 103),(R Z7774 u104 104),Z959⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨(R u45 Z2384 45),(R Z6584 u118 118),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3540,(R Z7282 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37737 ok37737)
