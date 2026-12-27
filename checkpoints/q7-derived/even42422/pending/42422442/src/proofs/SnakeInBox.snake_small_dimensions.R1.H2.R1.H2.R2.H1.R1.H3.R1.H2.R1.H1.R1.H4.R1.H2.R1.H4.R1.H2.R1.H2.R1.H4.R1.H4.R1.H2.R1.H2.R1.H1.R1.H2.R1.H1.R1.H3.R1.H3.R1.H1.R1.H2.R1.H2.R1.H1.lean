import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s33173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 138553498501216) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 1130511269615927332) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957436268718) (lf 134148203610144) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1188989885655097350) (lf 107212987547678) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 101716973625493) (lf 774706002963824670) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159665246360) (lf 1130537662458789992) (lf 123159665246360) (lf 123159665246360)) (node (lf 1693418338862825528) (lf 140750776483878) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12147925139) (lf 963882476215304259) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 1135001672419541036) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 8707745983091911983112) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 1153051260133146692) (lf 3178789) (lf 3178789))) (node (node (lf 86441664234464075638292494) (lf 95669054717996) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 47834057990151) (lf 882780298318929928) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161865) (lf 1153052356020912142) (lf 7584161865) (lf 7584161865)) (lf 3490133))) (node (node (node (lf 1597579) (lf 12080144436) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 1080956279747117080) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644899552838074382) (lf 138004547862566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363537) (lf 129756331606048) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9597722763) (lf 138551552704636) (lf 9597722763) (lf 9597722763)) (node (lf 135252682408114) (lf 864777995511398430) (lf 135252682408114) (lf 135252682408114)) (node (lf 2056413) (lf 5460875831733246869512) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 140749836845104) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671562903) (lf 138546787287107) (lf 10671562903) (lf 10671562903)) (node (lf 516143) (lf 1008901980485697582) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1153051256106614792) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 1153055658313941062) (lf 3457327) (lf 3457327))) (node (node (lf 352291) (lf 11677630510) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 1130531059214909452) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 8707754996888236507156) (lf 16040960235) (lf 16040960235)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 1597524) (lf 11074084997) (lf 11074084997)) (node (lf 62125695688749) (lf 8264925054926368129048) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 1130512370469748792) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 140748494602276) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 900815593925050414) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 900815594260594734) (lf 12416524441) (lf 12416524441)) (node (lf 16980386013) (lf 8707538817509052563464) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 140753863868464) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301653) (lf 112160387203096) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806208974138999439392) (lf 918839882334961728) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906709733) (lf 8707908114877520871436) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 9076861061328427384936) (lf 3408193) (lf 3408193))) (node (node (lf 125906229469349) (lf 12885540928) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 1130512368053829652) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873069) (lf 114359275929622) (lf 132507057873069) (lf 132507057873069)) (lf 3244397))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579237) (lf 963853888912998424) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650899) (lf 140754334285892) (lf 16577650899) (lf 16577650899)) (node (lf 134706416615604) (lf 8707908128071660404772) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 783713206178758790) (lf 1135006070465912884) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548467) (lf 1080973873006903368) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 9002749773083725561864) (lf 15101321431) (lf 15101321431)) (node (lf 3162383) (lf 1153051259327840312) (lf 3162383) (lf 3162383))) (node (node (lf 12416393367) (lf 117658348077086) (lf 12416393367) (lf 12416393367)) (node (lf 1613893) (lf 1008918473160163404) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 140747018125326) (lf 7986864231) (lf 7986864231)) (lf 3408201)) (node (node (lf 128105521160329) (lf 123158993305676) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710789) (lf 140754333909014) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007367613317292) (lf 1153049058022850582) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10940039198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 7084261376612771282968) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117504253868195217548) (lf 1130531060825522212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 1098979471933243424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 110512261111943) (lf 963877533244899358) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702322458773) (lf 7527055295275178770462) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034024088) (lf 1130534364192292972) (lf 15034024088) (lf 15034024088)) (node (lf 2056435) (lf 134154378182694) (lf 2056435) (lf 2056435))) (node (node (lf 810731505810817156) (lf 1080976073842098252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980123837) (lf 864786791604420654) (lf 16980123837) (lf 16980123837)) (node (lf 843843) (lf 9002902895471056437256) (lf 843843) (lf 843843)) (node (lf 3309861) (lf 1044949476047650886) (lf 3309861) (lf 3309861))) (node (node (lf 104464276177038) (lf 112161729380396) (lf 104464276177038) (lf 104464276177038)) (node (lf 118210990497927) (lf 138002669043720) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 1062930883167911956) (lf 132506789388489) (lf 132506789388489)) (lf 3424599))) (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 7527046284777389129752) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353737) (lf 17181925414) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 1062977062656868384) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 909820592747806859) (lf 900814494413422636) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135252682358934) (lf 7527172388865490616350) (lf 135252682358934) (lf 135252682358934)) (node (lf 1728715) (lf 9002650693891923230728) (lf 1728715) (lf 1728715)) (node (lf 210014640521278) (lf 140750776483888) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14429659287) (lf 1135024766928781398) (lf 14429659287) (lf 14429659287)) (node (lf 12953575583) (lf 8855446057362144362542) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1153056753664835592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211569) (lf 1099005866386817128) (lf 3211569) (lf 3211569))) (node (node (lf 1466531) (lf 138550143057966) (lf 1466531) (lf 1466531)) (node (lf 1477237857281671176) (lf 1130538755796418572) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15772246187) (lf 1107999867475509268) (lf 15772246187) (lf 15772246187)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333678124) (lf 7379508360984463310872) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308438262509879364) (lf 1130534360702631992) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679221) (lf 1153029267752779812) (lf 7852679221) (lf 7852679221))) (node (node (lf 43433863667727) (lf 107214061289518) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115288604825) (lf 864790095776448564) (lf 106115288604825) (lf 106115288604825)) (node (lf 2072797) (lf 74769341087752) (lf 2072797) (lf 2072797)) (node (lf 3449251) (lf 1153029269094957112) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231151800) (lf 963875879145603136) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 8707538820807587446798) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 9076870070726705397868) (lf 3522881) (lf 3522881))) (node (node (lf 8412526040113757855906) (lf 131954281152576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638077641) (lf 1130534358286712852) (lf 15638077641) (lf 15638077641)) (node (lf 132507057823917) (lf 140747555078166) (lf 132507057823917) (lf 132507057823917)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 963853888912908312) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 1134990677303263256) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650887) (lf 1130534361642156102) (lf 16577650887) (lf 16577650887)) (node (lf 7986896983) (lf 1153052357497307172) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659219) (lf 963877535526600768) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 131952670539860) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1062924286098194440) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 8707755023276515573828) (lf 3162391) (lf 3162391))) (node (node (lf 12416393353) (lf 11544100908) (lf 12416393353) (lf 12416393353)) (node (lf 55531042021381) (lf 1135024762163740750) (lf 55531042021381) (lf 55531042021381)) (node (lf 7986798631) (lf 936849887092736014) (lf 7986798631) (lf 7986798631)) (lf 3440973)) (node (node (lf 1044936279962452104) (lf 14362001486) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124504285601153036) (lf 108856349032475) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584210991) (lf 1153052356557783062) (lf 7584210991) (lf 7584210991)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 1597608) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 7895918115857467949080) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130538757407031332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662171752) (lf 1044942872669356064) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 900803497552822404) (lf 1135014319085289502) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002839869819446395028) (lf 8855220868584682405918) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761883) (lf 140754334613612) (lf 761883) (lf 761883)) (node (lf 1711436585663037500) (lf 140753058463782) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47830836387863) (lf 117653516173379) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548461) (lf 8265042160611307880494) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 1071971069651173384) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 1107999870830952518) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552427150) (lf 123156845821996) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 963880284776317062) (lf 1130537656016338952) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110461640) (lf 114359141711892) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 8855211858086892765208) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 16846028848) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 140753326932000) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887797121270128132100) (lf 107213927071788) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825639449) (lf 9298077834343338311710) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 7305577260705321746440) (lf 1810525) (lf 1810525)) (node (lf 141304224686273) (lf 134154378182704) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10671546503) (lf 1135039060579942512) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 864790090139303988) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 936838891842076684) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 1099008065410072684) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927599370608674) (lf 12080234548) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 110514274869385) (lf 138002669092878) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 9076861015148939018260) (lf 68726792478797) (lf 68726792478797)) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 16107044931) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466419) (lf 7527136356769936703512) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 891820483057057819) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852564533) (lf 9002902910864219226148) (lf 7852564533) (lf 7852564533))) (node (node (lf 9961593105864873598982) (lf 900827139937992756) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 499755) (lf 1135006073419169844) (lf 499755) (lf 499755)) (node (lf 794719) (lf 1044909887320227848) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 1044949475108126776) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598996) (lf 94568603549726) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 918844280381472840) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 114358739009550) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 1153056760375722092) (lf 3227973) (lf 3227973))) (node (node (lf 1324083581831888902) (lf 13422461000) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8560226109437932765320) (lf 137998776008726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 8707745990788493377558) (lf 139104127590605) (lf 139104127590605)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 1134990677303123992) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593222676) (lf 9298167903037351002136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976533143) (lf 138004280246376) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 114361557778470) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 918844288233209928) (lf 14161207443) (lf 14161207443)) (node (lf 2056363) (lf 783720898397323308) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348640) (lf 114358336487432) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3490073) (lf 1071971073677705284) (lf 3490073) (lf 3490073))) (node (node (lf 14832279693) (lf 13423149128) (lf 14832279693) (lf 14832279693)) (node (lf 112713432342661) (lf 138005084799003) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 1062963870799069198) (lf 15638257863) (lf 15638257863)) (lf 3408207)) (node (node (lf 11745468587) (lf 14362001492) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 138004682096672) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 1098968476816801824) (lf 7449927759) (lf 7449927759)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674276) (lf 864783497632940056) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 138001863180326) (lf 61028197523471) (lf 61028197523471)) (node (lf 141303419363565) (lf 1044943972181000224) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 900812294652502148) (lf 109962438402120) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819308695) (lf 9297969747952281223198) (lf 12819308695) (lf 12819308695)) (node (lf 12765570287955020955674) (lf 1130538762775740532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304224719085) (lf 140753461166118) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87421443301523) (lf 117653516222531) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592303) (lf 918829987132964910) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 8707908112678497615880) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 9003074066341757288518) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293657) (lf 105564793733166) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 137998104838156) (lf 1646665) (lf 1646665)) (node (lf 1080992019110232232) (lf 1153022669609173012) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 639043) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 7527055291976643887128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 138005084799024) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1062939679260983332) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472325) (lf 1135001675037114412) (lf 13758472325) (lf 13758472325)) (node (lf 12416622761) (lf 1134993975838146590) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 1153002877594271752) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569216) (lf 1108015258624950320) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 7895918115861830975622) (lf 95667712540696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806208975238779568176) (lf 918833285265195060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 1044949472155336716) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 140753461969006) (lf 3391803) (lf 3391803))) (node (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 1130493676355878932) (lf 15638012103) (lf 15638012103)) (node (lf 62129722466349) (lf 140747554947094) (lf 62129722466349) (lf 62129722466349)) (lf 3228009))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 918817892102406168) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672326) (lf 1130533261996294212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664461493) (lf 1071971071530221604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86871016292486) (lf 963869282075697204) (lf 86871016292486) (lf 86871016292486)) (node (lf 516123) (lf 1135012670488936512) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 7305649318299359805448) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 1107999869891428408) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 109961766567966) (lf 101715094462613) (lf 101715094462613)) (node (lf 1614019) (lf 1135017065582329928) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 936838891976294414) (lf 7449944167) (lf 7449944167)) (lf 3211591)) (node (node (lf 10847144907794593103878) (lf 138551887888456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772262603) (lf 1130533258909286422) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167084) (lf 1071971070590697494) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424633))) (node (node (node (lf 40133852209159) (lf 810734798842003486) (lf 40133852209159) (lf 40133852209159)) (node (lf 134702322573477) (lf 6420241643651337650206) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101255833) (lf 138005219770486) (lf 15101255833) (lf 15101255833)) (node (lf 7986815033) (lf 140750642249766) (lf 7986815033) (lf 7986815033))) (node (node (lf 83418980840614172431630340) (lf 1080973874818842696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 17248821471) (lf 936849886690082824) (lf 17248821471) (lf 17248821471)) (node (lf 3473695) (lf 8707908145663846449220) (lf 3473695) (lf 3473695))) (node (node (lf 14765490316) (lf 14362673238) (lf 14765490316) (lf 14765490316)) (node (lf 1026930679425286276) (lf 1130493675550572552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365787996358) (lf 140751448162318) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3375445)) (node (node (lf 15772016811) (lf 123159664394326) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301381) (lf 17181925408) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058031) (lf 129749620146208) (lf 132507192058031) (lf 132507192058031)) (lf 3408255))))) (node (node (node (node (node (lf 90119) (lf 10939990040) (lf 90119) (lf 90119)) (node (lf 59926672416805) (lf 138554572243056) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 1130512369127571492) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 17180262432) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1188989885655097348) (lf 86867056287774) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 134702591025317) (lf 9297933719155262193694) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034138776) (lf 1130538761970434152) (lf 15034138776) (lf 15034138776)) (node (lf 206716105719864) (lf 127557308317734) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10268876933) (lf 1008918473160097859) (lf 10268876933) (lf 10268876933)) (node (lf 12953559221) (lf 7527082325669036064814) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1153029265873731592) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 1153052359644790852) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798358) (lf 98967589650476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 98531217785703672605851654) (lf 1130511267736879112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 1153055654555844622) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539285))) (node (node (node (lf 1335443) (lf 13087703092) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1134999475275661336) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 138004682096678) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 130855843250208) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476770955) (lf 783720896249823267) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974287270038) (lf 7896071241543333707806) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1827027) (lf 6051171642093026263048) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 114362363183152) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171548823) (lf 138551552344148) (lf 118208171548823) (lf 118208171548823)) (node (lf 516127) (lf 1135002771931119662) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 9003083039456151584776) (lf 1925283) (lf 1925283)) (node (lf 3506479) (lf 1153056757825585222) (lf 3506479) (lf 3506479))) (node (node (lf 417827) (lf 117659421818926) (lf 417827) (lf 417827)) (node (lf 1477237857281687620) (lf 1130533258238197772) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906726091) (lf 1153030366190682132) (lf 15906726091) (lf 15906726091)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 14362632278) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446959) (lf 8855220865286147522584) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045637) (lf 138002669436984) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 936849888569131044) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750411) (lf 900827139535339566) (lf 25840603750411) (lf 25840603750411)) (node (lf 106115288703145) (lf 1008901985317683246) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843421) (lf 9002686722688942260232) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 7305793459875714990136) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 10201186328) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197744825) (lf 918839882737614912) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 9076861010750892507148) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 1153051262549065832) (lf 3440961) (lf 3440961))) (node (node (lf 99517413499013) (lf 12885590080) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 138002669142036) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1062931982679588886) (lf 139104127639725) (lf 139104127639725)) (lf 3309933))) (node (node (node (lf 2617434119) (lf 918817891968114712) (lf 2617434119) (lf 2617434119)) (node (lf 64324987412517) (lf 1080947480969461784) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134423) (lf 138002669551686) (lf 14430134423) (lf 14430134423)) (node (lf 138554908639412) (lf 1153049058962374692) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1204243) (lf 1135014320561684532) (lf 1204243) (lf 1204243)) (node (lf 1548459) (lf 1135017068535447624) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 1153011673687425032) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 1153052358839484472) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 123155906297886) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412161093) (lf 1135019264605585484) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 114358739140622) (lf 7449927751) (lf 7449927751)) (lf 3457353)) (node (node (lf 101166412497032) (lf 131955086458956) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551661581) (lf 16844636192) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9003074039953478221846) (lf 1957999) (lf 1957999)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 10603749406) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 7526983234382605828120) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 1130533259848810532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946225) (lf 140749836845088) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 110512261111941) (lf 1080950779504255006) (lf 110512261111941) (lf 110512261111941)) (node (lf 6936804533563976614036) (lf 783713201815928862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 1130537662727225452) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 135253889826854) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 1135019267223158860) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 8855301942174068244526) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1153030365385375752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 1062963874557165638) (lf 3326245) (lf 3326245))) (node (node (lf 122056462221454) (lf 11543363628) (lf 122056462221454) (lf 122056462221454)) (node (lf 127007083520135) (lf 1130531058946473992) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789388457) (lf 140747420729364) (lf 132506789388457) (lf 132506789388457)) (lf 3473751))) (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 774702704026288152) (lf 61026049777679) (lf 61026049777679)) (node (lf 131955422757064) (lf 138001057775664) (lf 131955422757064) (lf 131955422757064)) (node (lf 9445818464107210014928) (lf 140753058463776) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1155085) (lf 900827139401121836) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 900806792127774750) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 6051198663690790535176) (lf 2056403) (lf 2056403)) (node (lf 210014103650366) (lf 127557308317744) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10671546515) (lf 1135030259721961539) (lf 10671546515) (lf 10671546515)) (node (lf 1564847) (lf 9298239972726016966702) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1153003977374351372) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 1108013065641574504) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 140754333827084) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 140751448211476) (lf 1941613) (lf 1941613)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (node (lf 1369155862660497452) (lf 810731501045317656) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12544200348022960848916) (lf 1130537659237564472) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329415253) (lf 936857585150640164) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9961448981879698046982) (lf 95663149309998) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 864792845361676440) (lf 900818892795478068) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826911) (lf 882780298318970888) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 936857586492817464) (lf 3482023) (lf 3482023))) (node (node (lf 31338296188949) (lf 131951596797976) (lf 31338296188949) (lf 31338296188949)) (node (lf 140750441922748) (lf 1080969471202066496) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 738668406630514702) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 1153052362329145452) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 138551351017536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399305) (lf 1130537656821645332) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091597) (lf 936849887629606934) (lf 139104396091597) (lf 139104396091597)) (lf 3342703))) (node (node (node (lf 10134560903) (lf 963877532842246168) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 8855401009271242670104) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430036119) (lf 1130537660177088582) (lf 14430036119) (lf 14430036119)) (node (lf 974951) (lf 1153055656032239652) (lf 974951) (lf 974951))) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 2056383) (lf 138549740404820) (lf 2056383) (lf 2056383)) (node (lf 193520556818524) (lf 1098953083654029320) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211543) (lf 1153030369411907652) (lf 3211543) (lf 3211543))) (node (node (lf 828746454143238280) (lf 11678318638) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681079912863791333380) (lf 1080987063388209230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 8707745986390446866446) (lf 6912794663) (lf 6912794663)) (lf 3457357)) (node (node (lf 127555698237576) (lf 15033172046) (lf 127555698237576) (lf 127555698237576)) (node (lf 100344827939107644646129676) (lf 138001997414432) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856700463) (lf 1153055655092715542) (lf 62129856700463) (lf 62129856700463)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 11544059948) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 8855148807692109463576) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556295) (lf 140754334023716) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657386792662171696) (lf 1062957271447273504) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 900812293645844612) (lf 94569275613228) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857884217955877012) (lf 9297942726354516951070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 1130537662861443182) (lf 778323) (lf 778323)) (node (lf 1711436585662906428) (lf 1099008059235991590) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10256524826167014998022) (lf 117660831105102) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16980091053) (lf 8855337970971087274030) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1098992667415445512) (lf 1876163) (lf 1876163)) (node (lf 3260711) (lf 140751448621126) (lf 3260711) (lf 3260711))) (node (node (lf 35736342749209) (lf 131952938975276) (lf 35736342749209) (lf 35736342749209)) (node (lf 1035937878814244998) (lf 1130538755527983112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110461608) (lf 1062930883167961108) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 13691543628) (lf 2483134469) (lf 2483134469)) (node (lf 104465350082702) (lf 9297933715856727310360) (lf 104465350082702) (lf 104465350082702)) (node (lf 5839167571) (lf 138004279394352) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731804368) (lf 140753461166112) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11610988683) (lf 94563637682220) (lf 11610988683) (lf 11610988683)) (node (lf 4362543129) (lf 963857187447881758) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 936830095480487944) (lf 6510321749) (lf 6510321749)) (node (lf 141304224555201) (lf 135253889826864) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118208171532423) (lf 86871619387416) (lf 118208171532423) (lf 118208171532423)) (node (lf 35738356228145) (lf 9298023803242437673012) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 828739301008605196) (lf 7047258149) (lf 7047258149)) (node (lf 3522869) (lf 1108015264664830060) (lf 3522869) (lf 3522869))) (node (node (lf 10773348923200854310916) (lf 12080283700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399367) (lf 1130531059349127182) (lf 14027399367) (lf 14027399367)) (node (lf 62129722662989) (lf 1153052356423565332) (lf 62129722662989) (lf 62129722662989)) (lf 3424613))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (node (lf 11289920812058490978322) (lf 864774696573861912) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1761367) (lf 1130512371275055172) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1153030367264423972) (lf 7852433461) (lf 7852433461))) (node (node (lf 96217938911371) (lf 107214463942708) (lf 96217938911371) (lf 96217938911371)) (node (lf 499739) (lf 900825489865244736) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 1062924286098145288) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 1062963873617641528) (lf 3227913) (lf 3227913))) (node (node (lf 10330428896601853558792) (lf 95668115193886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 581699) (lf 918844280784126024) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1062927584633028622) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 1153055660998295662) (lf 3293509) (lf 3293509))) (node (node (lf 1324114368627269666) (lf 117661166649416) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1663051) (lf 1130504671606538262) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 1153029266813255702) (lf 139104127590573) (lf 139104127590573)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 1135014318682636312) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740197) (lf 9298239960631389061144) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 138004548681836) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259798) (lf 114362363183142) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 945853788350218387) (lf 109962102161480) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1126004373065187498) (lf 783720898799976492) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 193520556818464) (lf 140746615554056) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359007) (lf 1098992671441977412) (lf 3359007) (lf 3359007))) (node (node (lf 12617678988) (lf 13691584588) (lf 12617678988) (lf 12617678988)) (node (lf 1026932878649893058) (lf 1130480481410842632) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 1071971070053826574) (lf 16577847527) (lf 16577847527)) (lf 3457359)) (node (node (lf 11611234443) (lf 15033172052) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 138005084799008) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 140748494503968) (lf 7449731119) (lf 7449731119)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 11677491246) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 900812294651969560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339946054) (lf 138001997414438) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192107217) (lf 1062958370958917664) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1138699) (lf 112163273637964) (lf 1138699) (lf 1138699)) (node (lf 16577454265) (lf 7379562407478526738462) (lf 16577454265) (lf 16577454265)) (node (lf 1827037) (lf 140754334679156) (lf 1827037) (lf 1827037)) (node (lf 141304224653501) (lf 114361557778480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893331) (lf 123151745450051) (lf 10268893331) (lf 10268893331)) (node (lf 4362592287) (lf 8855355985369596788782) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1153049057083326472) (lf 1892547) (lf 1892547)) (node (lf 3440941) (lf 9076861042636729712710) (lf 3440941) (lf 3440941))) (node (node (lf 1297071879269629976) (lf 109962840309806) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 57729259987013) (lf 137998104920076) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992018976014504) (lf 936856484565254164) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 1597518) (lf 4630814725) (lf 4630814725)) (node (lf 130854635823246) (lf 783709903281045528) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430134419) (lf 138005219033136) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 140748494520356) (lf 7986896979) (lf 7986896979))) (node (node (lf 112711552835717) (lf 1135014320024813612) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622745) (lf 783720904437121068) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 675614713446580232) (lf 8389369941) (lf 8389369941)) (node (lf 141304157438144) (lf 140753326932016) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 11806208975238779568160) (lf 1135006070466002996) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 1062963870664851468) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 140753864622196) (lf 3522875) (lf 3522875))) (node (node (lf 95119098552453) (lf 138550545711156) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512009) (lf 137998641709076) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 936838892513165334) (lf 68726792233005) (lf 68726792233005)) (lf 3309929))) (node (node (node (lf 4764803079) (lf 711652308504789016) (lf 4764803079) (lf 4764803079)) (node (lf 1466515) (lf 7896125281440327368728) (lf 1466515) (lf 1466515)) (node (lf 12617996332616565440534) (lf 1130534361507938372) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 138554908754148) (lf 1098992669294493732) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 95667109314694) (lf 963877534721294388) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 918844286421270600) (lf 417835) (lf 417835)) (node (lf 778319) (lf 936838891573641224) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 140751448506424) (lf 3178765) (lf 3178765))) (node (node (lf 10268893333) (lf 112160789856286) (lf 10268893333) (lf 10268893333)) (node (lf 1630403) (lf 112155823816780) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 8781388847497343172622) (lf 7986815079) (lf 7986815079)) (lf 3293511)) (node (node (lf 101716168319113) (lf 13690847308) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980235) (lf 1130534358420930582) (lf 13758980235) (lf 13758980235)) (node (lf 8855504637150434525356) (lf 1098992668354969622) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251))) (node (node (node (lf 1188963496369373188) (lf 878300893987373086) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702322573461) (lf 6641602572536254922782) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430052505) (lf 17181925584) (lf 14430052505) (lf 14430052505)) (node (lf 7852597305) (lf 114362497417254) (lf 7852597305) (lf 7852597305))) (node (node (lf 10182981059645083369476) (lf 1135017070347386952) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 7527172396562072010796) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 8560117987306438590472) (lf 15101305041) (lf 15101305041)) (node (lf 3490079) (lf 1153049061109858372) (lf 3490079) (lf 3490079))) (node (node (lf 120958896734348) (lf 15033761888) (lf 120958896734348) (lf 120958896734348)) (node (lf 1026932878448541828) (lf 137997836402696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1153049057485979662) (lf 1908841) (lf 1908841)) (lf 3391829)) (node (node (lf 8633859947400709554314) (lf 131955757547606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 137999715450916) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436268774) (lf 130849265991712) (lf 131957436268774) (lf 131957436268774)) (lf 3441023))))) (node (node (node (node (node (lf 155659) (lf 10201096216) (lf 155659) (lf 155659)) (node (lf 59926672416781) (lf 6346391613663047041048) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 114360215437339) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 891813885987192864) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 92919001325703) (lf 107212987596830) (lf 92919001325703) (lf 92919001325703)) (node (lf 134702591025301) (lf 6641611579735509680158) (lf 134702591025301) (lf 134702591025301)) (node (lf 14362935448) (lf 140754334580840) (lf 14362935448) (lf 14362935448)) (node (lf 206715971502136) (lf 129756331606054) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12147957909) (lf 1080976071694614604) (lf 12147957909) (lf 12147957909)) (node (lf 12953559213) (lf 7527136368864564609070) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 936857583271591944) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 1153055658179723332) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550798350) (lf 105564659515436) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 98531217821732469624815622) (lf 891787497707888648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 8707538824106122330132) (lf 132506789404873) (lf 132506789404873)) (lf 3359063))) (node (node (node (lf 1597587) (lf 12885426211) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 6420241640352802766872) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579145) (lf 138005084799014) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 134154378182688) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624254603) (lf 783720897659125804) (lf 13624254603) (lf 13624254603)) (node (lf 135252279705750) (lf 8855301933377975222302) (lf 135252279705750) (lf 135252279705750)) (node (lf 1827019) (lf 639585916427550728) (lf 1827019) (lf 1827019)) (node (lf 7986864191) (lf 140750642249776) (lf 7986864191) (lf 7986864191))) (node (node (lf 10268893319) (lf 1080981565829988419) (lf 10268893319) (lf 10268893319)) (node (lf 1581247) (lf 1008901980485746734) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 1153052355618258952) (lf 1990851) (lf 1990851)) (node (lf 3522863) (lf 1062977069367787624) (lf 3522863) (lf 3522863))) (node (node (lf 1351843) (lf 123156980039726) (lf 1351843) (lf 1351843)) (node (lf 12101532526851584983048) (lf 1130534357749841932) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906726059) (lf 1062963871201722388) (lf 15906726059) (lf 15906726059)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 14362001475) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 9297942723055982067736) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995510293) (lf 1130531062167699512) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 8707691955289546227748) (lf 16577880243) (lf 16577880243))) (node (node (lf 43432789794827) (lf 918829992434565166) (lf 43432789794827) (lf 43432789794827)) (node (lf 106115288703129) (lf 1080959579355742254) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353229) (lf 1153003977105915912) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 936856486981173304) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188951) (lf 10201235480) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115624304824) (lf 105558754050112) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 675618011981463566) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 1153055660595642472) (lf 3473729) (lf 3473729))) (node (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 1130531059751780372) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091621) (lf 140747554996246) (lf 139104396091621) (lf 139104396091621)) (lf 3162479))) (node (node (node (lf 4764917767) (lf 83568118751256) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 1134990677303214104) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 1130531063107223622) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 9076861023945032040484) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 900827140743299136) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 112161461010508) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 891787497707978760) (lf 14967038111) (lf 14967038111)) (node (lf 3195157) (lf 1153055657374416952) (lf 3195157) (lf 3195157))) (node (node (lf 10268876937) (lf 131951999451166) (lf 10268876937) (lf 10268876937)) (node (lf 55531042086981) (lf 131948912214094) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1071934784022118414) (lf 7449927719) (lf 7449927719)) (lf 3375437)) (node (node (lf 127555698237604) (lf 138552156323916) (lf 127555698237604) (lf 127555698237604)) (node (lf 12249124504285601153092) (lf 16844718112) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211047) (lf 9076861016248450646038) (lf 7584211047) (lf 7584211047)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 13087522846) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 711652309242986520) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 1130534359360454692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913457) (lf 891820483057057824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 110512261243017) (lf 1134996726899245086) (lf 110512261243017) (lf 110512261243017)) (node (lf 9002857885867424759972) (lf 783713202218582046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 1108015258624950299) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 17181573158) (lf 2072701) (lf 2072701))) (node (node (lf 17044108140563) (lf 1135019264605519939) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548469) (lf 9298023799943902789678) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 1044949471886901256) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 1071971073811923014) (lf 3162407) (lf 3162407))) (node (node (lf 122058542669974) (lf 11543412780) (lf 122058542669974) (lf 122058542669974)) (node (lf 127008023044231) (lf 1130533257969762312) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474212521) (lf 936838892378947604) (lf 128108474212521) (lf 128108474212521)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 13423108168) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943850287122169894) (lf 774702704428941336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131956429430988) (lf 138001863180336) (lf 131956429430988) (lf 131956429430988)) (node (lf 1153054011731837160) (lf 1099008059235991584) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1206988890263601156) (lf 918828892922937388) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737953542169) (lf 918821190637289502) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 666607514191822856) (lf 2056395) (lf 2056395)) (node (lf 1720439936224313406) (lf 129756331606064) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118208171532435) (lf 1135039058432458864) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564831) (lf 7527136372163099492404) (lf 1564831) (lf 1564831)) (node (lf 7315726437) (lf 140746883858444) (lf 7315726437) (lf 7315726437)) (node (lf 3195187) (lf 140753059315816) (lf 3195187) (lf 3195187))) (node (node (lf 55528357404677) (lf 109963242962996) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490512069) (lf 137998239055886) (lf 13490512069) (lf 13490512069)) (node (lf 62129722712141) (lf 8707908119275567382548) (lf 62129722712141) (lf 62129722712141)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (node (lf 1369155863667154990) (lf 810731501447970840) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12544308438262509879316) (lf 1130538758749208632) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 8707755005684329529380) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593105863866925062) (lf 1135002774548742190) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 516157) (lf 98967321477172) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 891787497707929608) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 8560181064089500958776) (lf 3547567) (lf 3547567))) (node (node (lf 31337759285257) (lf 138548666662936) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922744) (lf 1135012667535818816) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 78067875971086) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 9076897092324469669996) (lf 3178821) (lf 3178821))) (node (node (lf 8412526037914533249156) (lf 112163608428616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035209) (lf 140754333892628) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091565) (lf 1153022669743390742) (lf 139104396091565) (lf 139104396091565)) (lf 3375473))) (node (node (node (lf 13355786375) (lf 1008889885857701912) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 9298122867041077215256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650839) (lf 1130538759688732742) (lf 16577650839) (lf 16577650839)) (node (lf 974935) (lf 13959036966) (lf 974935) (lf 974935))) (node (node (lf 14161191059) (lf 1135012667535679552) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 7084333445201925619756) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348640) (lf 140746615472136) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277079) (lf 1044949475913433156) (lf 3277079) (lf 3277079))) (node (node (lf 253979) (lf 12080971828) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 1135030259721961556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1153030365788028942) (lf 16040927463) (lf 16040927463)) (lf 3490125)) (node (node (lf 1044936279962452104) (lf 16107044942) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912724082885) (lf 16846028832) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 1153056754604359702) (lf 7449960527) (lf 7449960527)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 11543273516) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 9297870665461944008728) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556239) (lf 16844718118) (lf 61028197556239) (lf 61028197556239)) (node (lf 1657386792662138928) (lf 140750642249760) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7379454317793297612932) (lf 107213927809068) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424645268) (lf 7084360459103108497438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 1130538762373087342) (lf 778315) (lf 778315)) (node (lf 1711436585126035516) (lf 1108015258624950310) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84023517438318590189256710) (lf 138546787237955) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2072765) (lf 9298059828740921819182) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 1107999866670202888) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 8707908146763358076998) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793625) (lf 138550008840236) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486466154191170060422) (lf 140754333794312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 828743699055116308) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 13690830915) (lf 4630618117) (lf 4630618117)) (node (lf 130854635823274) (lf 7084333434206809341976) (lf 130854635823274) (lf 130854635823274)) (node (lf 7718215763) (lf 138004547862576) (lf 7718215763) (lf 7718215763)) (node (lf 1153054011597586640) (lf 140753863868448) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13758472331) (lf 1080958479508570156) (lf 13758472331) (lf 13758472331)) (node (lf 1405158271937314840) (lf 1134993975838097438) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510321741) (lf 8707529810309797806088) (lf 6510321741) (lf 6510321741)) (node (lf 141303419248833) (lf 17181573168) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14429708439) (lf 11275534360) (lf 14429708439) (lf 14429708439)) (node (lf 35737953509409) (lf 900818887158333492) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693637) (lf 114358604922892) (lf 7315693637) (lf 7315693637)) (node (lf 3178809) (lf 140753327751276) (lf 3178809) (lf 3178809))) (node (node (lf 10773348927598900822020) (lf 117659824472116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035271) (lf 1130534357884059662) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930637) (lf 828744798566613014) (lf 68727060930637) (lf 68727060930637)) (lf 3178857))) (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (node (lf 1482931) (lf 8855301930079440338968) (lf 1482931) (lf 1482931)) (node (lf 65426781003847) (lf 138002669535300) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 1044949473765949476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911367) (lf 98961684193332) (lf 96217938911367) (lf 96217938911367)) (node (lf 516147) (lf 918839888374759488) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 140746615422984) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 1071971072872398904) (lf 3260681) (lf 3260681))) (node (node (lf 10330428900450345582600) (lf 98966650126366) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 614467) (lf 9298077857433082495048) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1071934784021987342) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661)) (node (node (lf 10847144907794593103878) (lf 123158724870216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 1130512368188047382) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 1153030366324899862) (lf 139104127393965) (lf 139104127393965)) (lf 3375481))) (node (node (node (lf 891795199122014343) (lf 774706001822973982) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 101716973740181) (lf 864783498035593246) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 138004682899566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913385) (lf 1062957271447273510) (lf 7986913385) (lf 7986913385))) (node (node (lf 1220629) (lf 109964249694280) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 193520556802080) (lf 7231952413996934955016) (lf 193520556802080) (lf 193520556802080)) (node (lf 3408159) (lf 1107999870696734788) (lf 3408159) (lf 3408159))) (node (node (lf 14765162636) (lf 1376334) (lf 14765162636) (lf 14765162636)) (node (lf 918844288368394372) (lf 1130481580922486792) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 1098992667818098702) (lf 16040911047) (lf 16040911047)) (lf 3490127)) (node (node (lf 15772000427) (lf 16107044948) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 138005219033120) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 3221536800) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 13087653934) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674252) (lf 92369177919512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322848423038629232654) (lf 16846028838) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 141303419363561) (lf 140750776483872) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1006739467) (lf 11274977347) (lf 1006739467) (lf 1006739467)) (node (lf 16577405079) (lf 7527136360068471586846) (lf 16577405079) (lf 16577405079)) (node (lf 1810643) (lf 140754334695542) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 1062950674377408560) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118207768879251) (lf 131948912214083) (lf 118207768879251) (lf 118207768879251)) (node (lf 532543) (lf 9298077843139431333934) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 9003074032256896827400) (lf 1892515) (lf 1892515)) (node (lf 3457325) (lf 1153051260267364422) (lf 3457325) (lf 3457325))) (node (node (lf 303139) (lf 112161863598126) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 1130512367516958732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1153029266679037972) (lf 1925227) (lf 1925227)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 1335380) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 783709903683698712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 17181925424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 828752495148138532) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 878300895061114926) (lf 13758734477) (lf 13758734477)) (node (lf 12953526441) (lf 810742502201393196) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 7305586267904576503816) (lf 8389369933) (lf 8389369933)) (node (lf 141303352131776) (lf 1099009158747635760) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 18143619768341) (lf 105563317338136) (lf 18143619768341) (lf 18143619768341)) (node (lf 11806208975238779502624) (lf 1008905279020630068) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6778560549) (lf 1071971069919608844) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 140753998839926) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 109964048269376) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 137998641790996) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 1153011674626949142) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342697))) (node (node (node (lf 1543626759) (lf 783709901133471768) (lf 1543626759) (lf 1543626759)) (node (lf 1990835) (lf 8265060162915189489688) (lf 1990835) (lf 1990835)) (node (lf 12618104422856248672278) (lf 1130537660042870852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980596) (lf 1107999868549251108) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95668115988618) (lf 1008905279020490804) (lf 95668115988618) (lf 95668115988618)) (node (lf 11584834534455200006170) (lf 109962437754952) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6375989279) (lf 8707601867903835865096) (lf 6375989279) (lf 6375989279)) (node (lf 3195149) (lf 1153049060304551992) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 10603839518) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663171) (lf 1080976068271784012) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 114358739058702) (lf 7047274567) (lf 7047274567)) (lf 3342663)) (node (node (lf 128105521160357) (lf 13690896460) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053954476615417994) (lf 1130537656955863062) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368015970476) (lf 140751448227862) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3473785))) (node (node (node (lf 1188989884648439812) (lf 878307491057238046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916265447589) (lf 7084324430306089467934) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101141145) (lf 1130533264412213352) (lf 15101141145) (lf 15101141145)) (node (lf 206716105818216) (lf 1062958370958917670) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10268876947) (lf 112155421147203) (lf 10268876947) (lf 10268876947)) (node (lf 4094074925) (lf 9298059827641410191404) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 1153022668803866632) (lf 17248821469) (lf 17248821469)) (node (lf 3522847) (lf 9003074065242245660740) (lf 3522847) (lf 3522847))) (node (node (lf 1302559) (lf 16107503728) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 137997836484616) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 9076861011850404134926) (lf 7584161895) (lf 7584161895)) (lf 3424597)) (node (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 137999715532836) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 17180180512) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3473791))))) (node (node (node (node (node (lf 286731) (lf 13087473688) (lf 286731) (lf 286731)) (node (lf 59926403915789) (lf 6420178589958019465240) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 138002669273124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 114361557778464) (lf 1974385) (lf 1974385))) (node (node (lf 110511187370119) (lf 963857187447791646) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915996881045) (lf 7084333437505344225310) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159665246360) (lf 1071986461069115419) (lf 123159665246360) (lf 123159665246360)) (node (lf 2072827) (lf 130855843250214) (lf 2072827) (lf 2072827))) (node (node (lf 12147925125) (lf 1080976068271767619) (lf 12147925125) (lf 12147925125)) (node (lf 1581245) (lf 864786791201767470) (lf 1581245) (lf 1581245)) (node (lf 876647) (lf 8707754990291166740488) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 1153056757691367492) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572064459407374) (lf 109962706092076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821735768159698950) (lf 1130512367248523272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 1153003977911222292) (lf 132506789404841) (lf 132506789404841)) (lf 3408215))) (node (node (node (lf 7158066364012550996100) (lf 12886237248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 7084324427007554584600) (lf 61026184060967) (lf 61026184060967)) (node (lf 132506252353741) (lf 138005219033126) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 17181573152) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624270987) (lf 810742501865848876) (lf 13624270987) (lf 13624270987)) (node (lf 135252682408086) (lf 9298023791147809767454) (lf 135252682408086) (lf 135252682408086)) (node (lf 2056415) (lf 8707502788712033533960) (lf 2056415) (lf 2056415)) (node (lf 210014640652382) (lf 114362497417264) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118207768879239) (lf 1135024762163740739) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953575599) (lf 1135002771931168814) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1153055654153191432) (lf 1990819) (lf 1990819)) (node (lf 3178801) (lf 1071984268622545000) (lf 3178801) (lf 3178801))) (node (node (lf 1400995) (lf 131953073193006) (lf 1400995) (lf 1400995)) (node (lf 1477237857281687560) (lf 1130537656284774412) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943819) (lf 1098992668220751892) (lf 16040943819) (lf 16040943819)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474381430828) (lf 7084360455804573614104) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 1130533261190987832) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 936856485638996004) (lf 2007157) (lf 2007157))) (node (node (lf 43432789794823) (lf 918829986596020270) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973658265) (lf 1135002774884286510) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810637) (lf 738665108095631368) (lf 1810637) (lf 1810637)) (node (lf 3416479) (lf 8560172056890246201400) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301641) (lf 117657945423896) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151800) (lf 1080969471202017344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 936831195394785294) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 1153056760107286632) (lf 3506497) (lf 3506497))) (node (node (lf 6641602578041397330052) (lf 123158187999296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 1130533258775068692) (lf 13490495625) (lf 13490495625)) (node (lf 132507057823949) (lf 114359276011542) (lf 132507057823949) (lf 132507057823949)) (lf 3244399))) (node (node (node (lf 4765048839) (lf 83568521404440) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 1080947480969510936) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967038103) (lf 1130533262130511942) (lf 14967038103) (lf 14967038103)) (node (lf 974963) (lf 1153051257985663012) (lf 974963) (lf 974963))) (node (node (lf 3422740499) (lf 105558753960000) (lf 3422740499) (lf 3422740499)) (node (lf 1564851) (lf 1135019267558703180) (lf 1564851) (lf 1564851)) (node (lf 123160269340830) (lf 114358336405512) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277077) (lf 936857587298123844) (lf 3277077) (lf 3277077))) (node (node (lf 12416393365) (lf 138549069316126) (lf 12416393365) (lf 12416393365)) (node (lf 46734412128261) (lf 138546787287118) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 140747018207246) (lf 7986798663) (lf 7986798663)) (lf 3391821)) (node (node (lf 127554691563656) (lf 688206) (lf 127554691563656) (lf 127554691563656)) (node (lf 12249052438445024641036) (lf 107756703186971) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211023) (lf 1153051257046138902) (lf 7584211023) (lf 7584211023)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 1376419) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 711652309645639704) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1130537657895387172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695729) (lf 114362363183136) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 756688309476966532) (lf 1134993975838007326) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 1130538762238869612) (lf 761931) (lf 761931)) (node (lf 1711436585663037532) (lf 1062977062656868390) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 17044108140551) (lf 1135019269370642508) (lf 17044108140551) (lf 17044108140551)) (node (lf 16980091061) (lf 900815588220796974) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1062963870396416008) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 1098992671576195142) (lf 3211559) (lf 3211559))) (node (node (lf 122058542669966) (lf 117659287601196) (lf 122058542669966) (lf 122058542669966)) (node (lf 1035945575462789314) (lf 1130534357481406472) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789159081) (lf 8707601874500905631764) (lf 132506789159081) (lf 132506789159081)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 13422362691) (lf 2483101701) (lf 2483101701)) (node (lf 91277957943850287122169870) (lf 7895981166252251250712) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430984) (lf 138001997414448) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919587536) (lf 1108015258624950304) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1207006482449645572) (lf 918841537910636588) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362543157) (lf 918821191039942686) (lf 4362543157) (lf 4362543157)) (node (lf 1126021967398977738) (lf 666607514862911496) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141304224686305) (lf 130855843250224) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14429642899) (lf 1135039055815114819) (lf 14429642899) (lf 14429642899)) (node (lf 12819226783) (lf 864790089736650804) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 6789140486433576091660) (lf 7852597349) (lf 7852597349)) (node (lf 3391797) (lf 1071986467645800556) (lf 3391797) (lf 3391797))) (node (node (lf 10773132750418740527108) (lf 112162266251316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128106595147973) (lf 1130512367651176462) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712109) (lf 1153049057888632852) (lf 62129722712109) (lf 62129722712109)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (node (lf 1369155863667154988) (lf 8855247886883911794712) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12544308434414017740820) (lf 140754334187576) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 8781541981979301953572) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961593105864873598986) (lf 900818886352986164) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 499763) (lf 1008905283852566580) (lf 499763) (lf 499763)) (node (lf 6510338127) (lf 114358336356360) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 1153030368606601272) (lf 3178761) (lf 3178761))) (node (node (lf 31338296188937) (lf 11275583518) (lf 31338296188937) (lf 31338296188937)) (node (lf 140750441906360) (lf 9298239982621621616704) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 78068547059726) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 1153055660864077932) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113556504708) (lf 13422411848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012041) (lf 137998775926806) (lf 15638012041) (lf 15638012041)) (node (lf 132507057627309) (lf 936856484699471894) (lf 132507057627309) (lf 132507057627309)) (lf 3457393))) (node (node (node (lf 10134610055) (lf 1080947480969371672) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 8855446045267516456984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 140754334302278) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 17180262438) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 7527055302971760164908) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348640) (lf 828737101985349640) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3424537) (lf 1062963874422947908) (lf 3424537) (lf 3424537))) (node (node (lf 12684796045) (lf 12886278208) (lf 12684796045) (lf 12684796045)) (node (lf 97926681115943859833552900) (lf 1135039055815114836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1044949472289554446) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 3154485291) (lf 16912449614) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 138004279394336) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076637231) (lf 114360215437344) (lf 61030076637231) (lf 61030076637231)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (node (lf 846771849111306380) (lf 810740302104395800) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029271330887) (lf 138001057775654) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192107241) (lf 114362497417248) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 900812294652502150) (lf 109962437656611) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16577405107) (lf 810734799982854174) (lf 16577405107) (lf 16577405107)) (node (lf 680011) (lf 140754334629998) (lf 680011) (lf 680011)) (node (lf 14020088509751603462204) (lf 140753326932006) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10256777027746147745798) (lf 138551552344142) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 918829986730311726) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 140751448113160) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 1153049061244076102) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293663) (lf 98967723868206) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035945575395639430) (lf 1130493675819008012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1049465172316979368) (lf 140747420860436) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 13691805772) (lf 2483200005) (lf 2483200005)) (node (lf 130853629149326) (lf 7379481339386699038744) (lf 130853629149326) (lf 130853629149326)) (node (lf 5704933395) (lf 138004682096688) (lf 5704933395) (lf 5704933395)) (node (lf 1990771) (lf 114360215453732) (lf 1990771) (lf 1990771))) (node (node (lf 11610988677) (lf 1080971124496269356) (lf 11610988677) (lf 11610988677)) (node (lf 12953526453) (lf 963857187447930910) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 8781316786604770230280) (lf 8389402717) (lf 8389402717)) (node (lf 141304157569248) (lf 140753058463792) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14429642887) (lf 94568200896536) (lf 14429642887) (lf 14429642887)) (node (lf 96716463925156082222497824) (lf 9298059832039456702516) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693605) (lf 8707691942095406694412) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1108016364176457838) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414894044026257412) (lf 123157382692916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 140754333843470) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 1062931982679539734) (lf 68727060930605) (lf 68727060930605)) (lf 3211625))) (node (node (node (lf 1543577607) (lf 16912449603) (lf 1543577607) (lf 1543577607)) (node (lf 12148170899) (lf 9298023787849274884120) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1130531062973005892) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1062963872275464228) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783713206178758790) (lf 107214463991860) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516139) (lf 1008911880922333248) (lf 516139) (lf 516139)) (node (lf 778327) (lf 738665108229881864) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 1098992670636671032) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 105563719991326) (lf 84122774184073) (lf 84122774184073)) (node (lf 680003) (lf 1080973869248528456) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 738668406764765198) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 1324114368157466630) (lf 131954818023496) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214667) (lf 1130531059885998102) (lf 5302214667) (lf 5302214667)) (node (lf 9298240007368016167116) (lf 1062963871335940118) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408249))) (node (node (node (lf 1122313) (lf 878297595452440606) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 92369580572702) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255881) (lf 138005085552756) (lf 15101255881) (lf 15101255881)) (node (lf 7986913337) (lf 1071964470836232230) (lf 7986913337) (lf 7986913337))) (node (node (lf 46732801155093) (lf 963880284506996808) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362575925) (lf 7379508371979579588652) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 7305739390291907379208) (lf 15101321425) (lf 15101321425)) (node (lf 3440927) (lf 140751448604740) (lf 3440927) (lf 3440927))) (node (node (lf 14765490324) (lf 1376340) (lf 14765490324) (lf 14765490324)) (node (lf 8412634141899923931268) (lf 1130485978969063432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 1107999867072856078) (lf 16577781959) (lf 16577781959)) (lf 3539279)) (node (node (lf 11745452171) (lf 16912449620) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 17180131355) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 13958955040) (lf 132507192090799) (lf 132507192090799)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 12080930868) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 92369177968664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 138004279394342) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192074449) (lf 127557308317728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2885804043) (lf 13087604820) (lf 2885804043) (lf 2885804043)) (node (lf 104465954128022) (lf 864777995108745246) (lf 104465954128022) (lf 104465954128022)) (node (lf 1810635) (lf 8707493781512778776584) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 1098979471933243440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421443301511) (lf 131954482479188) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228243487) (lf 95663149400110) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 9076861008551869251592) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 1153052359779008582) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 11677581358) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 138002669076492) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 936857584076898324) (lf 7449976939) (lf 7449976939)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 688195) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622125) (lf 7895990173451506008088) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158341) (lf 1130511270958104632) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 114360215535652) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891447050372) (lf 864786790262095907) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953526425) (lf 900814494748966956) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 936831194992132104) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 140753461166128) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 109961363914776) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806208975238511067168) (lf 9298167918430513791028) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 107598678076773038304034852) (lf 140751448145932) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 9003074085033454960744) (lf 3375425) (lf 3375425))) (node (node (lf 99517145063557) (lf 112163071557696) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399365) (lf 1130504671472320532) (lf 14027399365) (lf 14027399365)) (node (lf 132507057873101) (lf 891795194289373206) (lf 132507057873101) (lf 132507057873101)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 864774695835664408) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 83568521494552) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 1130538759554515012) (lf 14430134471) (lf 14430134471)) (node (lf 138554908754100) (lf 140751448342564) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 95668115988614) (lf 1135006073083625524) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564861) (lf 1008916278968844360) (lf 1564861) (lf 1564861)) (node (lf 778271) (lf 8781388844198808289288) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 9076861034940148318264) (lf 3244301) (lf 3244301))) (node (node (lf 10268893321) (lf 10603888670) (lf 10268893321) (lf 10268893321)) (node (lf 1728707) (lf 1135019264605536332) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1062927584633077774) (lf 7047274535) (lf 7047274535)) (lf 3375433)) (node (node (lf 128104447385737) (lf 117661435084876) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 140747554906134) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 8707908120375079010326) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506553))) (node (node (node (lf 9740205143286557491204) (lf 918821190502998046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103916265447573) (lf 7527046288075924013086) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034138824) (lf 1130534363923857512) (lf 15034138824) (lf 15034138824)) (node (lf 206716105818168) (lf 1071965570347876390) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 99516071190675) (lf 112155823800387) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107765) (lf 9298077842039919706156) (lf 8389107765) (lf 8389107765)) (node (lf 17248821457) (lf 936856483759947784) (lf 17248821457) (lf 17248821457)) (node (lf 3178785) (lf 9076861041537218084932) (lf 3178785) (lf 3178785))) (node (node (lf 18144022421519) (lf 16912810108) (lf 18144022421519) (lf 18144022421519)) (node (lf 47834058006599) (lf 1130504670667014152) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258185) (lf 9076870019049658892302) (lf 7047258185) (lf 7047258185)) (lf 3473749)) (node (node (lf 59926672416811) (lf 131956428636256) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 1130504672546062372) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 130849266073632) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p33173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e2287fcff90eb143f6005801721f70a1408450f98f361c5287bc19f07360d442c186091cb243d438787170fca1cf43d6874f0eba0dac1c290e30b5a114c72e850b0ae618dc33950f5833e075a879c03106d5119e2338463095d43c611381d4a1df147c32d50ed80aa3562875c1451bdd43a62a7905ca1cf0d647c450e5828637ba871c56708ae0e12870c79b0dad437e0af90dd80d60252153c57700da0e52152c2a505ce0a9a86dc03d2141045602e817f022943662a18596a1af01b42ba8465072943360cf90cca1ab1c443e986e2a1a711ac1ca50d1801604e2867c19f03aa41dc03f50cd8abe018c0eb438f86b60e3a865c19f01ca05040eb90c9822e1c4c863c7c90dd943160f083cf012d0a56038839285230a541708290a18711a41c750c1878215142c84663834a011c0e3465f8cc6144432f45e1803a02d47c745dd8bc2143c2ee50bf898210a43578500a17b1fbc38ec7d10e3942ee3278653169942e60ba80e91f1d42de2a981cea16b03cc01350b38a9e1972858c2df0537138c0c7429785360a5c17950af86560a7a856c0e9027142ae286850f0bf942a62f9841f0ece1fac3b8509b8e7a1ef238cd09b0e31429e2ae855f1cf506ce0ce8033040e06ca852c0e90211428e05080daa143028405f509f8d0e1aea84ecead1d5e1824755509b8fd61fe2803c327200d1cee40082dd0e961cea84cc3590a9e0dea84bc50d0bf942561ac855306f5424e05080d8a123069c0f98026a0d7016c835508f8ada17ea846c327068917fe11185fea117006429450898ad6421e1a98382a10b0d641bb800d07b9420e2ba85faa1030d4c0338384a0ff01640338d08a0fb0954179507b833e050c03d907983ae41de30186ce81e303c4231843ca0eb41d44dd864d136541d6327865313ed1c0e38190738fca1b42395c7d30e5541c62c181d520df180c3da506d8fc61c9a835c353070601f43ab87e30d9d1fd63fa87f70ef141a633a8bf2a0cf005c00e80d8a0cb19d463c506383e208ca5e5cc4b04ca2f2a830c44920bf1fb43bec7db0ef941761ac83c700860de2321c5290d12190c257505b833e1c340eb50598ada164a0dbc19d1fd206da3f4c31906711b1e3f486c70f3e13ba3ecc7ed0cfe1b2636487d8a0af12dc347505586a20daa829c7e30ead41460ce81b2a09f01ac048504d926a412e159896ea09315b42c8504787aa12d41f34f8d865a3e32822c16d063e03240c250278632409a821c66d0d4d410618085bb0d2940fe278833d207b1e943d387468d4312cc275434f898a1a821a6c5e71e7102661a782df0699025e04c800b012d40ee02683748d83002436086bea073169c1ee5037814a0fc405f439780e60e5a81ac4f10d5640ce7b5879c8ddf1f6c377439786b611cc2bb8396a06315141b9502f8a6606ca80bc35b202d40b62348394a0570974179502984aa0a82813c2fb067940960268108a0370d6c80d502383e2085a3e2c7e30f8940862a9804f06ed407e3cd8752a03b1f94381501b88d60ecc1c850198ae2404280bc46b07660e52385c0eb05e51b16362870aa02b029c06c501386b60e42808c35b0725402e2ba82348de7402c3794f838bc608e237cc6cb0df11dce7c18772a01f16842fd500d89863d5a805c7f70f39402628f865ca00f07c411c50058aee400e1ad8396a0030c1c1a546df8fa61b7a7ffc30906951dbe3fb876e8dcf1f2437347c18fa61f02399c63d0cb51b3636687329ffb13041878ffb8d0e1a827fcc7e50e9d3fde3e087d30ea11e163fb87848d971b2c3b94ff58fd61c627f9cf750f3d3fc63c287f70fcd1e363d3878c9fdf1b243c44fed898e3fae18381789fd31d4c3cd87089eb3131c7ac4fe189923f827f3c1f11f5d3f963a787e50f6d3f8e121899a9fc30c540bc4fdf8c9e0bfc3494fdd860e0d127edc5a10bb13f667b586a89faf1f34309463f8d1218fc2574fd583e208d22cdc56f0b2116662cc850d0b353f4e28c851f0bf53f46286850f0bf53f3e26d8f789f9b18543e6c7f50fee1f323e7c6cb0f9d3f2e7b587e69f93136c2f386a69f8f0c141a24fc585920d127e1c2c51ec53f061548fbf85da08f27dec0b902f13eee0d381a905e53ede7db833a9f7307c410e4fb79eb61aaa7afc5e71ebd3e767ce89d69f6b1a1c18985d50d453ece7cc833a9f633e6419c4faf83720c2c10b4fad85f60be457e4fab81aa063a397c7eb0e5d3ea61ae835f095d3e9e219844c9f4b10cc22e4fa38b6e08327d0c2551f3f07c418582f29f3b09144c34f9b855e193c19c86911f333dd43a04f9785660abc5244f95861a3e4e08281769f23273c06489589f1f05e40ba830d02113e36090818c9f17150c2c84f898a9e0de27c3c7010c071f8c38646019eb60cfa06fc6010a2e180a06ec0dd002a037a7c2c80106721d2636687488e4b1b343924f838fa21ff27c0c6ab1eff08bc3fe87218fa21c827bec5e91ef7137c3554f798bce1aaa38fc7f70e3d3dde07480269eeb1fac3f44f7380d203627b8c73f1edf1fdc3794f6d8ffe1bee3d386fa9ed71fdc3fa4f69868a0b841504f67891e107a7b2c2c31ec70c0c1a24f61861608623d5c50b0f6a1f8c3d54f5f863a136c3558f5d867a3d6e3fa87f70e7d3d6605e8f57862205e21a0c4cf09e10cfe1a082cd067d3d560b684d30636060a27ac3d9080d13ce27a848b09e5) (ReplayFast.packedGroup 6 0x106422b8386833703840298e4b2222336c0358dbb1c6e390c71f91050e2e1cf43e580691ab208942b58e5503364454723808521d20ad472d8d8d052209a40a0893a833703848888cdb1c6e01ac6dd8e431c9615ac0348d5900a60d4c72a8225220a1c5c39e875d0f9644540cd8e5d08ae0e1c20c8e59146e0ef41cc8e552212164288ac3bd073239542cc85970a82395c88f910a833703840298e4b2222336c71b91050e2e1cf43e580691ab208942b58e55222a15042c58e570336447e20c859f0c1617d288ac0e12222336c0298e4b1c6e441438b873d0f961c3c3f287ad00d23564112856b033e006400d8353077a0e6472a8591222a18dc31e8e5b0a7244662858e5f0c3a188c88c51158c0e14a42ce91472215444607083bd1c960e747238e5507321514886c01b00160de239ac7e50f7d03be0ec90f9070d038672580ef01c11b863f186e081df0d4c1de83991caa38fc39a81e102d2166437180950c0e3634021803d1c8e34c407785570ada38dc72c819f044e019c0ec870f0fca1efc88f8753840a14d41f1914281df0ef41cc8e550b32181c2cb852b0a82395c10283e301de1d4c3cd87c30b7a167c88547359c7e0ef472a8cdb00b60e748898e47056a363439a85570ada38dc72c819f044e075438687e30d9e37bc0a4807aa193016c09f80e521911cd671f8cdb1caa0ef41cc839d1c8e151471b856b033e164415a8d8d2226016c6f781490e69433e836824aa193115c86491048e6b01ec88686d68dff067c8a940e181c2392a371c165007e025215ac5452221066e7e88e5881df1514723852b219e00e41b740e19caa03842a18e5b056a445466d8e43077a0e6439a915081c3445466d82b502be38dc7218e3f0ad6019c0cf8353077a0e6472a819b1ab208940ea87170e1a1c4439e87e30fa61d7439386e301c216442b6856f1cb210641c380d108a605f409c80ef054237bc192832b066a28d4856814b1b19066e88a8cdb077a0e648a6911519b60ad40af8e371c8638fc03383bd0732363439a8e5d22461c343f186ff0122003406c817d1bde0cd40a5819a8e6b057c2368484856b38dc0338e431b76445466d856b077a0e6415a8e5d08ae432c372d14d1b19038630380e0856b0ef41cc8e3700ce390c71f8dbb220a1c343f18735222a336c8a68d8d02821b9472390e91cb609a415a46e5a22a336c1de8399229a395471b80671c8636ec882870f0fca1b946c68141007203948b9917aa22b38dc7218e3f00ce0ef41cc8e5500ee0e740f18e470b32151430385970ada15bc72c8e5d044e448c38687e30e4e0386070824c946f150c8ae47378fee1cdc16e46d5822e01ec37687c90da90ef672a83bd146e01c46ac806d19b638dc029801b1c7e0ee42b891150dae1e6c38a91070ad2430c72e50eb833e0894000907703a128de1de8e551c9628dc8758e3700d2014c71f8d59044a15ac0b4819f079e45840ec5129a0ba391a875ce55077a336c71b8e4b0ad643ac71f806f1ab2014c8949106a23339642cf8e56a20f067c88350eb99b636ec8728cdb2226014c03f86d70f361c5402991191c95433e2a28543226e391a51bd0cf229601a40358dbb1c860f3c8758e371ab238fc1129159146d452e0358087010a452a867ce4b19b6390c029917d00de38dc6ac9113221e15ac867517da226390c0298dbb1c6e051c8b8517b9cb609a422380f8a2f3158c20c9086a19f433c1128e3ea2ef36ec6ac8def02fe38fc19a894f12de45d61948188a2e7150c31e86610cb60954187828aa2e301fc8b7d077220945b62b59078a29b059488ec03f01210ef688e8cdb1caa45341ad8571077a0e4a8b5c157012929266c68e431cb60a441348a48a2d336348b1c13d1bdd453672a911d19b645341e79162a2cf1394194818ea2c707848b18169012a00fc0ba84c3091145961ac8378a2c700f40b48094a29b392c8a68e37079e019c09d91050ad6019c8b0c3530e2e1cf43ae838522bf114c242515d8cee396a8adc30702e5452e6f78e431c7e0cd48a58ad2a2b342bc8abc32b05da08ca8aac03d0125454633b8e5ca29b45348a88dbaa2a70754126906da0da1c328a8c3cf02be24fa8a7c2e3046545366f783cf1c86042c71f8335137a452e192829f05c20d128a4c7e30dd144e61ac80492271451e20c85f484eb09fc13a82f2a28b43e489151438b3e16f28a0c0e5022d434e2b8835b0772434a89fc22301b544f61a990e32277441487cd0f90eb544e620283768807100c1fa84aea26f111c72d502d86b615bc1dc902ca23f447c72b51358c820bca899d00f1cb144c63f287ad0a1544be2a28596a25b0a1433051219b1a020e0a48dee8103067c02c9120800302040008082a2570d44018836ca2230d6488851298e1a1f8c3679114a1df43bc2eb51278c7a1a6432d511f8c46397a88ece55223e4472892c1f905e541ce839874ea247067c890c56903ad447e2b8835b07720e4a88ece551c96016c889807d22371b5c3cd87152233441471b51178c7a19ca15ac0e105694446026911081c30cd46f7409b822600240be809b018a03846ac511580fa444e01480311c8e0d642a29111878a0de283cc19f028e41e4040510f829e37ba886c79b0e2a0754113910b9cb2442630e8e5ea20f08940ea5105833e15ac0eb51038eb643e40ea510182d2025a7c4c00b0036)) (q (ReplayFast.packedGroup 6 0x167614e8e5c8707089c306907086db41bc2c141d9800238fc0cf80e10aba0d4c8748e470a6200e40ec83850eb21d6c3f2879b0f5a1d3c3dd85830c1e397c72b859d0a921a6431b865a83b3067c882800121d2391c01c80e10a621574602870f0e2e0db43f2873d0cd21eb43a787bd0b3a397a04dc19f01c215741a980010f6e1ed43f287e30d7e1ba438687570012044c0ec83830186088c04d80691ab1292602183c721bd156e05380da888b134481a41d79c860384725800103ae0e6c72390e90ab5075e7218d8d01c2392c2ae8001180a43b46dd815f1492391c2988e37033e19e40eb836d80720d4c38787170fca1cf43a7875d06d9110601c83530f6e1ed43f287e30e9e1d5c1b6c36b06da0e141c18445088213541ea878989321e2422e50f7801a036a524c00121d20f1c52450ed9c86363472590ed1c6d43c61968188a1db03842ae8001227a1b5c33d8e5d0e2e396c39e90e90f7a391c298803921cb43dc72b83791cbd432e88485828bc3131c2f050c38aee430a84dc79f0ef71fac3bd4e5581da12ba6f7c19f045607522cec0e106a214c41b5850b0b060f7c2ce86070b5a395c2a48e5499b7111c50dc35106d91b5e0cf855f03ad1b560cf91790456440a000c0011c7d0de62a491268107067c8784001a216336c070800107320e84723808308a611a42358e5d1b7643948a3835b06f2363401680e50da90de6070804d06f2153c87940839436336c0008399033636340418cdb00020e6450d819b1b1a00b4885914706b637bc36b8dbb00e60e4236bc35b00f61b5c3cd871521360e542ab907b1c6d426e07080711c6e44ec6ac4a1b81c2442c721913719b6038400083a11c8e0e648858e4306b6038450d83950aee444250dc0e11f12156e33d8e5a8003442c66d855b1b1a00b48a3800108a611ac6dd813f01ca01fc36787e30dd2045a000ccdb2216156c6c690ed1c8600b4041910b2196336c0008a1b228e01fc89086d10db239743f2873d0e9e1ef484d4001a216432c66d81611b76015c00086d10db21f9439e874f0f7a443c72e909b12e143b60709137029a00048a28e5d0aee443c88c90eca28b19e4070512180fe443e2bb910f1c6d43f624c87898f121f6c3c9455ba216432c66d91211c8645142358dbb21ca11ac6dd805701c211a472e855b02ce286c33a83ad1cb6397c72382850a6243f432f85830d32183c72b5145a242390c0b3910b19b603848a290e51b760a7471b8e5d033e157c02c81d70e1e1c5c3f2873d0e9e1ef484d8484a1e719d472d509b81c20eb484d8e4707be0d4429890f2a21f03842af86d70f361c5488c910ea28f016471b5145a242390c0b390cb126944ee2af9106a24344848658cdb1bde053c49a5121a216432c66d80e102b636ec8bb9121223244de2349110a243015c2ab90791c6d44660389002a22714c42ac860d0b05443e8838d58a217336c725805b01c20e7c2ae83531c6e442c229913b0709442e71b8e4b19b6446489091131b76443c7218e4b221603842bd80e9090a0f44026913382120a1488fce5b053a19d472e511b806201f288cc0e1073e000402d916ea227443c7218e371c96442c66d80e1219615ec88983d121ca03841cf805b227a397488c8d8d143e120c88d8e5b0c9a397c51186af1442183488485731cb1446e31e854f22594466070839f00b644560169170a22703841cf90e51435443e71b8cdb1c96016c070839f0aba0d4c8898dbb221e11b42298e5d228a0e12887ccdb1c96442c86580e10af644541e8910f01c219ec33c8e5b1cba397c31e854f224e196c2418e570d5e183c510511581c20e7c8878a1aa227016c070839f22d9442e66d805b2236442a888c6791cb9442e09d80e1073e0002884c0e10c0e183c30691331cad43f601887bb21a71e6c36b807ca19703842bd81e6a13703841d68e470a620e642ad85830cea181c307860d1cbe396c72b8e59205b15242d08e558d32175a1dec6d92136160a0cdc167090903be307858281c33954070857106b60ef41cc80ef0336336a51bd07700f51f4e38b850b0e7a1ec23e5c399202103be0708e5501de36ec148c07321a503be72a8e3f01de151472380311c6e01640cf80e1052201c46ac822503a21c343f186cf21ca01ea148ce551c6e01640cf80e1205a39742b487cb03ad03be71b819f00b20a4472e856903ae1c343f186cf0e1e1f943d683bd0732395407085710b2203bc88987d300e636ec03d813b027e363487e82b51cb6391c31c853906a244623e9ce37033e01641488e5d0ad2075c72a80e121a636ec3e5d0e51caa444c38687e30d9e38dc02c807a88e70d6c039847307291f1e03190ca87270d6c0cd40ef81c239542b883bd07320d6c077819b80da0e4a077ce3719b601640708e5501de01cc6dd819b0a8a391c01882911cba15a483d8dee85230ef472a80e10ae20d6c1cc90c28337038472a8571077a0e640f1859681df03841de839920323952070c0e100a6392c1a98e552222336c03580691b7638dc6ac819f0ad6066c2b6856f1cb23974115841908ae03ba0cdce3f2222336c0cd8e55077a392c0f083990b2e150472b859901c201a46ac8e3700a6442c112856b033e447c3e387d30e2207620cdce4b01c2444466d8e370ad601a46ac806b1b76014c1a98e55220a1c5c39e875d033615b42b78e591cba) (ReplayFast.packedGroup 6 0x457e298852f1dfe43a47a6515d8efa1e428a9c5510399454612a832b0545452e2869010a28f047407951458a8e072a89fc3271ec944f680e87b70b0544ee3aa86c5036944e6033856b0105447e306911ea26f0ff479951339e663bfc2a2857ea05b15b481651298aa60732893c23f126d44862a981caa23f0a9c7a45111a03a06d23e3c4530f8e3792887c6e70e0d442e27f8f50a21319ec7a65105820a104618684c702ed103601d840d0369102e205849f0821440e2b5806721f7180c89f81d4822703940a08112a1e70afc1a250cb85e6169610985a5219543b61928346a1cb13bc361879ea1c703a481250d784aa0a2a068c1f90a51033e0688003019d435628b85d6a197028c0fd50c58f6a42de30190f4a1130ca41a5507b898e40d2838c4e9090541be260869ca0b715d4801504f8c063012824c4bf080d411629c8a1aa087151482e503b84aa0a323f5c2250fd540e62b78596a06b0c1c0bb503184ae03ca817c49b02ed40b630e8590a04315bc88b501b93620abc4e05017898e05d237ed0ff0709126637e84989ebf09147af4fd389c6062a7e3c06d20253f062a291649f7b0f6c0544fb5980612ba7d5c32b1f813e8e17682a89f43396429880390f6e3d567fc8a1a9cbf15748434e5d80be44ea72dc55f03a9396629885829c7f01ac71f4e578f92392e87c8c048fcb1f943e44e478a960dda721c61d0b3138fe0af80909c6f3f448244dbb9fa619a26c6c6b501311fde26181748fd7033486a81d48fcb1d743edc6e903a9030e06186c08fa3015c83d43838abe0e0a077c52d01dd1b562b186d48f67013c84a47b186023e8a2bfc3590afd1ebe0b390fa8ea7182c3a947a780b2441a3d2c35b21ad1e6e1a990e28f330674817479789ae410a0c2c16d03091e562638fbc836306740d841af833a06ba0dac19d03690dbe1a8836e830f05b40c3418382da060a0c0c16d030107460cf81d0870b0d4c1c241d5833e07520e9c19f03a51d2e1978faa870f0d4c1c346fd8e961bf2396c7a70e591e063d387a48eeb1e9c3c0476d8f4e1dd239ec7a70ed91bc63d386f08db31cf436c40098f3600223adc79b0eb51dae3e8876a8ec71f443b1453f8fb614fa398c7db0e611b0e3f586c285bb1fac16e47678fd61d9a39cc7f70e71094e3f282528dbb1f9436e453f8f6614fa285c7b10a151e4e3d7850a89331e6424c47918f2612623c7c79509311ce63c784988e5b1e5c24c46c38f22126216ec73905b9094e396825280131b0c0044d598a3e1762698c06122f1301e0b490c4980b019c882429586b60a523f1c1a5216d06ce29b81b281e30d7c07847c980ce42223dfc35d20710d3e343834e8f7b137482247ad86b240ea3abc3271f8d1d3e039901a8ddb0d6481846e580e6405a0fdc1a703f50f761ae83dc8d7f065c7aa41cf834a073a0e6c1a5039907260d281c8839706940e5437586b20dd21bdc35906f51a7e343869e8d3b1a1c34e439586b60e5221ec35f0879071e0d281c68d471a1c351437786b20dda1b9c35906e511ce2bb84728c6f0d64810459d898a3ed22bfc3fd06ed026e17682e9054100060008e4b0136019c71b40e18232009a000c00101c20886035835b077608821c8c6070bf5088623583908437086c171822081c336ec71b857f0002018c04d806d077603848b186e481c30004031809b03ae39740b480e1219a1c4c3e486ed0b3a045c07180e51b1a00fc87d90f28b3b00041dd806d06b6114c1c8457f9b7638dc72180e100c6026c00081d722210de61dd836b80da0a9e2ba901083af0eec1ad8469054d026e00080e11c96026c0eb839b1c8e43a472d867b0cea167472141d79c7e026c1bc8e430d7e36340eb80e11c9615741a980010afe397433a8e5f1cb643a472380391c6e0e0c82d8e590fc61d343da836b01de160c1ef8e570c0e40b22f7c5a10bad15fe1bc8e43053a026a1bcce4b06f238da04dc09b1b7645a471f8001007e36ec04d813b1c960384603863707320e6c2bf85811c8e0d648748e5b20ba0dd424484850cea1434287854b07be138425f84531cba395c2308e37095e0fd42f78d308c6f36ec71b81d71c96038489e86371cb91c5e2a591388e1b0cac7d046d783fa02b2206c25f0211026e04d8e4b00020384603816503ae1d3c1cc839b0b02391c1ac90e920ba40ec72d848509121434287854b07be103425f867508a6138472b8dbb1cba118425783f51a6238dc71f85ef81c215741a982050dae1c3c38b870d0fca1cf43f187bf0eba1c9c2de8387049617bc11186051cb11d3e04d81d71c9638dc1bc8e430d7e36ec89e8e5d1c7e038431bc55d070639642b990f50c6e1ba639e87168daf433407046bf8002059401f80e101d244ca1bcc1d701c215741a9867b0cf2396c72e8e5f0c7a0de472b86d70e2e1cf43ae87bd070a160c22986090cd23962206c03f209d076626383db0819075e00080e10a5614c4894409b9c6e075c72580e101360e641cd8e4701c200048748e5b0cea39740b48d8d053a36ec07290cd0e261f24376915f022d026e0eb8e371b1a392c0ec809b1b7519a62b98672813703842ae913d1c7e397404d8e5b0a5e0e0c72c85730c6e1cf438b90cc8c6f03842ae87bd2195026e072800121d2391c01c809a8707067c1c1409b81c214c489e8e5d0aba026c87241d99b1a042c07081d9223d))) (q (q (ReplayFast.packedGroup 6 0x350c0158c8f0da21b3c80e8603036a1b4c84a910f0a0a0fb4808850d0a2e4212887c3f906e61eb42a78db104d63d32369c0071e823d2403886d2a12b0de468f80071e820e7c78d839920251b4e74a90951af91416232845f095d0ed60038f4106f2347c1da839907423ccc77f8441809245e207cc0f903690ed60038f41076a39942998f490ab245ec22090e10f76443a220c50507830de403e8d1e876b14141bc8d1f078235f402a807d076a3c6c7a480071e82156487087bb1d72183472c85831dfe14ac22043c18da636c428283b51e36001c7a083791a3e0284885917b00fe1b3c30183c0a2f70de468f913380b23a52885c379230a347a369c3791a3e011c1da8f1b06b606943698d7d00e2028401380e91bca015c282807d0d9e180c0038f41078301c406d822307811b4e02385051d720de468f80551e92001c7a085590c1a08a403e86d321c21cac3dd824b1cb2160c0fe8eff0a5e1f8c1448f4ca12b08ac72d4505876a3c6c1bc8d1f005e00c47328eff0aa6110679983ab0afd0ed61bc8d1f00b63d240038f410ab232341da80290092011477f8db10a6214142c187bb21c2110409f807e8a0b001c7a087eb1e910f0672d8e94876b0de468f8f49000e3d042ac83c11afa106483583b51e650f061bc8d1f1e660f0401780311cca3bfc20bc3fd0f650f067a483791a3e016c0038f410ab238bc1e09087082e104c1c28f33015632348858db1029201fc3688ff9203a141477f83fd214207f43cc90951cc9442e7a480071e8215641bc8d1f00b60f041c28453210e105c2098f3301563234899917b1dfe14143aa86d900fe04ec8858482a2f70efc87345058a621412899cf4906f2347c02d80071e8215641e09087082e104c1c280071e823d342978f330156323489987b71ff2141477f83fd077e1eb2899c0071e823d342978f490ab2443e2c187eb8c1a3ae21e0cf3306f2347c02d875d0db201f41dac3791a3e00bc0188e651dfe154c1fe837a819b15141e0857e800f3ae47a483791a3e001c78d805b076a44cc1ce8eff019a0ad46d883791a3e350c015918500f50ed67a480071e36158c1bc8d1f00b63ae41da8eff0a8a3a5411381d51e661c541e090e10afe1b6e03e802b1a85179602690e68aff01242bf43b59e92001c78d83791a3e016c75c80310769141650d9055097210cc1f4876b0f1d001e00391811e650ed603e80cd8d9e180c74a80838aca020a003ceb91e920de468f8d7d000e180c0668e94800f001c76f83b506f2347c75c80551e921b3c36d807d00f617946a1809d0a0a36c48be8f1b0ac610643f58e948a0b17946a1839906f2347c8878eff073a141478d510f876a1514026833306ee39941ef8201016117968998f1b06f2347c282c29122f50ed61bc8d1f005200bc0168e651b620cce0ee8547041f0a040e6400786f2347c00380cf806200b477f82b51b61001e8878d4306f2347c7a4805523321b3c82980cf000e3c6a067d1331a6103362b287a6813f099c8c840079d723d24646822906f2347c887805523321b4436786d30e560ed437080cf019a001c002809f041e180c2f291071d29083e80e824b049a0be419984df0d521fe47fa82dd041e09840da850504a50ed68cb83b51e65443e1bc8d1f1d723d241148055005602748cc86cf0dc2033420c9197221e3cca8ccc3791a3e01f403d8147029a37946d88291056a3c6c1ce8efea32f0de468f8eb900aa3d248cb8de5028e01ec74a86cf0aca180c3d3519788323c6c8cac0732031464e29e9054a30315c48c051918a7606d28c7c2550545443e1da8f1a81f3443c07c513386f2347c899839d00923bfa8c6c14f1c5d462e2a283c50b2d46262a28efea30f41dc0ea5185829238ba8c1c3c90b3146061da8294a2ff15c41dc8596a2fb0de468f813f0522379266dccdb1e9945ee8808de4a2670de468f8399073a44ca8b1c3791a3e44060a18e2e86f3440401e83791dbe05a48b18f1b00da0eec0485163a2c615ac74a516386f23b7c8b18c071e81458e880803d1e660f2c8b1839b1dfe45e61fe8374a2c73ae48b18e9500d235f472e8f3307961c543ad805306f23b7c0b4838508a6442c2435163a20200f41bc8edf02d2458c048510186f23b7c75c8d4322f2076c0f08e651e823a5410080330f321c0488083bb209e3c6a880d17906f23b7c74a8eb92202379403181e11e82157c0ed8e651a8600cc10087990e02180c8838d7d00d20754111816921ef43dc048517986f23b7c0b48f3322ef0f2c04b5101a202458e1e58f32a203350c8b1837922023b7a8b1c3791dbe3ae40ed81e11cca3d0474a85330abe45bc38086031cba35f479983cb22c645ce3a78f1a86f30de4799517182160a921bcc37922e6442c1bc83cf085d457e02f8f87220d0de61bc8e948f8f415436acfe50b050de67a08f511e6613fc1e5867b1e9a43a477f837900a601b40348f1b1afa0e6c36a87c686f33d047a88f3309fe0f2c33d8f4d21d23bfc8af8eb9229a36c41bc8f1b0736019c1c187c79e92188421743799e660f2c1bc874f0f8e3f1a1bcd1711e8215642ae8f4906f23c6a8b9c6291ea145c61e78e950ad6159478d836b1e9145be019820120a145b68168f50a2d30f3c02081df21bd458e033806b02be3ae4048800d0052010401e8e651a86080482890fba1f61c028b0c06321e9) (ReplayFast.packedGroup 6 0x1c05780c3050e032c78d4005800e02bc06182871e3600142b683792182347a067c00506f2033c68f43af80de3dda061c005078a030a144c56b03a9030e77f80c31e360de468f80310732032e8bd80ca800b0de468f91331e823a542af90c51e823a542af8eb9000a3c6c0038575015e01c43e583791a3e0a2487083af223e446c77f43af9e82001c2ba80af00e21f2c1438e59075a3bfa144cf411d2a157c38a90f4800b0de468f83af005200c4016802b1dfe36c46a180051cca154c144828107710a260028e650aa63d0476f867b1e9a0a241dcc7b3017a073a1d7cf4106f2347c1cf80cb87821b3c3018c051d2900161bc81ab03ce3ae406583791a3e001c0578e9500b20014732802f00fa1b4480e83d7050e0ee46a1916f22e614f47a083af1dfd0ee61dc80af07ae01c485143b981960de468f8007015e3a5402c80051cca00bc03e86cf0c060f5c14382231cb60ee47a043d79e363a5406583791a3e0014732802f00b2142403e40cb815e001c1bc8d1f07320a1c78d839f01963d02143c071054d032e003856d1ea21b6a002c00706f2347c065800507320a9c78d839f1e823ccc2b685470c3e1652002c0cb000a3c6c00382a701870ecc7994005800e00147a08547018507262239044800b0de468f8e9500b20a1c20680051b62012c8cb82811e9a073429785531dfe00c403f86d11ff2286c0b38653142d00162068287000e3a542b5835306f2347c02c802d00fe1b4436790e10c06414c3dd81d50f920e14111800505063d34297878e800b13541bc8d1f005a3fe466d8007015e3a5406085e3191a073402780471dfe350c2988a1b039210cc00283d6881b0a1c74a83791a3e016476f840d0dc11e3e2c185038c0e037a206d19722110a1e1bc8d1f050e463476f428786f2347c1438281230a36c2143d1631bca0a1c8858db0850f032c0d280af009603a414381cd038e144c013909101420872065c3791a3e02bc0378de5220202bc03780711e360de468f80cb1e820e7c2068e9500b2140c14086e1a22a36c2284d04f0d9d140e28183791a3e02bc0388f1b01963d041cf800b1d2a01640e6852b0aa6154477f83d11e9a00c4565807f0da2194c7aa450386f2347c05780711e36032c7a0839f1d2a0164281871518090f5e7fc8059033e00c429886c1143641541eb84b9083e1b2c3c7450386f2347c870807f006200ac77f84171a85103674a856b1bca0de468f805920f23b7a065c547000e030e7a89058815f1424061816701960de468f8d7d00aa02bc77f803100fa1b3c3018e9522fa142406583791a3e35f402a80af1dfe00c403e86d1203a3fe40618e950a06157c82a8f4107be0ccc732905103fa3ae48b78d43008a103400e80be8a130de468f8edf1c5e053c0658d7d00aa3a548758eb8822b147c33040cb800e0de468f80af1dfe0e847a0856d073a3c6c1cc838f08a60a446f28e951afa015428486cf0dc24524717814302fe045400280cb044a3ae2284c0af1dfe0de468f839d1e360e847a082911bca00c46be8055191d02be0618e9506f2347c6be8055015e350c15a8f410a12399401787a700fa0e6489b87ac8f4f157c02a90b70d9d14260578d43226e1eca057c5091e82030c02687eb1d2a157c1bc8d1f1afa02741ba83df015e1c3c3d340af86f2347c01580ae8fd73a541bc8d1f0a123d042af8d7d07321fac36786030f4f1e9c75c4509856a030a057c6dd015d030e74a83791a3e35f402a8db1005a45b476f814d00f6030c6f285090ad6157c78d82911e8114266be83791a3e015474a8db1005a45b476f814d22fd044e02381ca81871b3c8a486030da2067c8b080e50a1207440618112a2ff01ec367860322fb441c75c516d9b6245b47a08eb91d2a0de468f802d1afa01540038e5d0e2a438403d807d027e0e7c6f28f331e3615d4372516d86f2347c0168e951afa0154003856d22da45f478d856b1d72441c38a90e100fa43061ce8f331dfe187c860516d86f2347c0168d7d00aa01ec74a83791a3e45fc732802d1afa015436786031d72441c36b856b1e9a3c6c2a18007077245b28bfceb903ba151c003856d06f2347c0168e951afa01548bf917d1e3615ac3d385970e2a434e1cc90d2a2ff35f474a83791a3e07742a3802d00aa01ec3678603220e15ac8bf8f1a8daf14ec135807b0e0606d2199c04b0665103629e840c83933fe41bc8d1f0056336c36e86d70391336e29585530aa2336c77f428780960a1c18881c6a32f012c2a88289039946460248374a23f447c1d58f32a3130eb48b2517989fe10ba238c471200545ce299916e9ea318747a84f498aba0e7c0178533077907ee0fd82f28db70de468f8399073a46242ca46d3806201fa1dac51f0a1e1982003cf49000e3d041da8d430da61b6c7328eb90a661564306913d22dd1fae015805500f91b6e7a480071e821fac36d508581d20a0408446db8db643843dd90851e651b6e1bc8d1f22661b4c1bc8d1f076a1b6a84ac02b00f942163698f49000e3d042ac85831cb214ac77f83bf21290ef61de807c8da7001c7a090851bca45cc73285330da545ce1bc8d1f0732001c7a083a11dfe443e2a99095809e4592842c0071e820de468f8f33073e45ca369c3b51a860de468f802b00ae1b4c647d10100f51b4e1bc8d1f000e3d041d08eff073e3c6c7998399076a)) (q (ReplayFast.packedGroup 6 0x45ee1a0917b0f39492e12289989dbf150476f85daa4933e1c04152479f0e0752922c3bf07f60dca7a4c05b1e91490e0338382a48317fc0ea523f80b60e1291ec54b077e48ee1fd8376a47318948c152378a2e177a91ac5410c4a0f242c847038e0601ea058c09d016148ce02d860f0a5a0e7c2ae83bc8f871f0c80f9054a4634074394522f89a63d328a0c057027e4502916c2270aca0164125906d03a948ae18d833aa27b44f43cc45c78b7e171c2945229834e08ca913c2e502f148967f0804523ed04ce0968133004d488e0fb8238a4430d641ae8406a43f12d48dd46598cae1964294521d865a139490dc1350319486628c850d0cc142667f084c9062a05dc022837b213217143515217865a04840c4521589ca048c0c552138d961e2a908c4e502460632907c32d02620622906d0af03d60bb430e8234a417153c2f2916523e702e40bd4f4d830a1bce37984ee9a1b3bb4686839d1e111a068f986811e9946862d183dc93a70c5434f46818d0225644e991a1137946de26491b6a3ef13248fb520785f208fc90352098aa2073a8fdc4c923f508ee16081e2846f08ec1748236a39f0c348e75041896a4304820520783de08328bfc4d922fd274e34089d313794816013852307b94806195809b813608d24e9c9d112b20c6c26f92011afa19b423c89d29afb1aa46be910aa40709142dc91b4a40347f44d6510b855e442a8ffc66d1f4947f62618f94a3f704148fb51f98cda10cc1ea84b90e5a1aa28fbc31502ed47d618a8fe107fe0d3a8f9c68113793d6e7ad86a8a3a713048e951f18be63dfc35651ef815605ca8f6c4b71fbd2d663278b58a3d71ac404c8309099243aa8f4c3271f891a068798680a3cf0c2435983d6a3cb0c248f1c6b306950b261648fdca1e70c1c87951afa35e1fb27bdc3231ef53df618f8f7ca3c33a7434c8e9ea3bf1d9c3bd83e9092e11328e7c10502e51c962a681ca883f08bc392841ea3670c9c7e151a781923592340c9590d02469c49f819513aa473c8d951d38d663fea8e7c4c3060e261c2db91cf0d6627628d9c68112b2469c49f819513aa165418384c3130e47848d989d90602477c8e951b38d663fec1ff91b2a3c3261c30389cd23c22764359842b2365478618084bd0d2a477e3f38f6b1ef2273a8eec4bd0d29476e8968098a3b30c048608694a3af090488051d58cda474633f8d7d0d51469e340895923a20c1c4eb89870d6a347c4e7899b09ba0c7c8d389d9060217cc35587f91eea474e6f289d0a34f0c1c35a8d1f1336130c4e780c901ba3fec8d9861b234d47464ea8195127d3e0e0608f82a38f02ac8e347238e4608ba8e7c5ab0b6e3fec4ec47238df61c8a8e6c5e30469472e1928fdca3930fa424a84eaa38f03d40b951c5860e0d228e1c5510a9a1a8a8e0c1ef048208328dfc0ab1fc146de18a8ffa8e3712f482042d785f246dc3a0833905ae0b54106826f0e621c6a8dbcff50e5e46da8dec2d504dd46ee1ea83e8a373138428051b7841a0b6c13751b5863a179c26d8fd6a36714048d8c4e1090946be3be844c8b8317242e08528a35b0c748b1c4d722c546ae33691a9863a1aa28d3c5f31b0143ce19290f28d031a044ac4f51857a0d12340cf510d0226f28d2c4330cda11343fa86a8a33f13647b5917f8646458a8b6c31322d945ee7b58f7989ba0c8c7bc482d83720a2a3c1c5e90d551b362a591648d0345ec8d08f4d233e0c44261817713a2194c7ac89cd097220b4418917f05ee03d4092847902ca274c21982af089a1e0c3bd86cd0fae09c40d58971054a07a4332857b0d01468e7d88692a343065c4ea4cbd897619fc65e8692a33f0c442618177020a26b28cec5b50672466e7cc8694a3330f541f2518d898645fa8c2c3d50bce107a8bfd00d02ee011405980fd004d45b6260916ca2fb130c0bb517b9ea226f47a682c112e1323e64787428fc31d243f0516d8d5e43128b1c66d0d5145263f68692a26f0414147513383720a3288fc3051a3d3d467a89115857e0c141928344a217194c33f4b598ca62d62884c3d5083d44062f48fd6a1d7059c0bb47a78a221e9a59ac64d0c9e2cd27a8cf51127d43162e68ffaa1831fc43c084eaa16f12ec7ef50599eea19343475045850a197a7ebcfd70d553d460ca89d5201a0c4426180ab1eb2064c4de8f510646137c7bb904497bb2e440a18bdca08b275c4e689cf08560f542f385010d661aac4ec87f9097a16d43b383e89eef1ad47b1c32506953d5637c841e9ea30c9427c834a9e9b25640c9893e9e83138c7c64f3386461aa47b681848ee71dcc20d4f1b89b60f547324eff8be61aaa76fc5170b213ae63fc8e959eea3f7a732c6ab0ee6107a717c2ed0431379625d864d0d2536fe7e586929b6319fc6bec6c90ff51cb639687fe9a871df422441158a9204542ed4d1f864e0d2a672c0f519b7130c81a47778ca62dba392c7250eed32f636487ec8f1b1e343ff4cbb8fda323e3648684991b0c9480047eb87ba12ba3e5c04d1c8d1e9e28f85d68f1f0c9415b8f628dc3012c0e346db82161994151459589863faa284c4c302f11036039901287af0c9415f834887830f041eb806700ca32ea1ebc3c119ca018c65e43c180ae016402d8dbe877314f48b7437982ae42b2067c9431272032449940cb8a8e030e02081ca815f015403d4007808a0422002c005019e) (q (ReplayFast.packedGroup 6 0x87410c9153808e454a9bdd33f0d794de6187933306914dde2f384db0cda3dac3535375864e3ffa9b9c31d1f9d4a461639290a6e3424c038806907a14dbe026828aa6db005400580bea6d7137c1918182a4c30c8c9304113861a044a9acd35900820a2a9b4c3992325044e0828113239d4d9e181908c88bb123422e536583ee02d47de5363817e05ea9b0c3ff0bb94d7e2f1935d818208da9adc1a7046938f6857806f046d34ce74e8e3d040e34ca9acc28b2686072a9abc06921254d562ec840ea6a715342ec51258d1644929a8c5170bb104c6098812b004d4a4612a929084b31a2412c534f8016036a999d33313a51d163a29348a3e7131c18691f2a69b1e3422c534b887612ba0dfc30d020e06fa9a4c2f906791bde37b86ef02a14b4618684c7220a1e542f092d125654d1e32380f51f4d044e9a1811305154ba626f832325d14d163f38de4a5d33dbc7b592e8a6870a2c2a8828ea17b199423a46978ece1dec1f3849708910836180820d217a1a5a95ac255256947c626d91f0a6830c046f2533f898a172c351533d8ffe1bec94c533b863a0cf299ccf99067908be19085e9045d4cde22684930f054cd6272813503213f0e1948fc2a6670a148fb53318af607a2997c6bd1ff54cb626491f7050a1a8a732c4db1cc94cae09290aea6530c2c0e19304a64f146c29085faa5e3199408592f0a64b1ac42e691b6a647129405980a8a64307943118098a5df0c8c26f92ef1ef54c7e25092b2a63b0e6c682530786464c1a98dc255053d4c660c6806f031d37fe0479317007e05ca6facdf51a9e08ac6ff50a3a146062298bc03d011d4c5632d828ca627161c2945311807a0242987c5810c294c3621e84aea6171bec3ff92a2a6130c848b14b6b8be62daa13bc27705e54c1e0f882331faa03042f192611eda3dea7cfc32f1f3d07162e481c4a60b02dc10b530382160632980c66502160aa297fc2fb0d254bf684f8bf8a5f7037c6ff52f98cca178c35652078372086a3a2c745240d06fe0df828a869f172c1a74eff89b63bfa97bc6bb1c05491e0319246a5eb05840c652f3a57a2002978d2a325df3db40c152e9a5461b6c0c14f9386160cbc8e78f93016602dc24d84a10e964ba40134f839ef63e0c93052ed89623e5208fc68b03ea0bca070c11f01c14bae0348092a5ab02f496a4e2f837216ac3238e2ea5d3095c7cf52d981aa4b6265ec64d197947ce08391f2a5cf063c05092c6a5cb196c1474ff79fee16f2971c101020e009a970c31b0566497494c52bf8b1e4afa96fc4471f414b76099818ca5b7168410c43db87b64b1a96cc0d3004d4b5e146828f0096072a378c6f10e8d1c8e3de831f0e454b56263817aa5a7131c186879502ee1d2c2f092d18202009a967c177259a05e2068cfbb01a20bca8a2c04722894b3602280bea59705e40bb804521414b260dc81e684b3096417952c186164b02963c18d031e01bc06d52c5811e0f4219bcf71066d4b0e024837aa5830864139c27305e54afe04681eaa57b1d2419d52bb89b2061295cc311017a087295bc311017a3ee295ac32d05e547762da91dca5670c340bb41c586160714958c1f1043117de2fb85f90a51475e19091d68daf00dc36b525f8abe497a902c35d24094abe259844ca0f3016483c45e1801a1782905c54f24151e0e1908782a55b13347d2527d8a7649f2843c05b210d08ee042823a9e67137c7995137861a44da899c30b2265441e02f910684a7068c12952a389be4a8a942c06d2509464e01d9192a4df15cc937428980ce0a220e4c039039111c62ba847086f301ac1bc5189809a4622861c35b21851e961dd87a48f3701943cd52ab86520a6a7cdc2fb1f354a262a69288a507153c9415121809e44828e9c30923a5274e26489d28197077c06547e3809e1f8a954c32924214a9e31b8717042d4a960bc9225017d409e26f87e70fe63dbc7b58749030a3dec1149026a5470c8c3544f5b89ae0c743368f5b2539482e1b984c724154a8626884eea31b0c448c6529f8bf23f5294ec2b3067d4a6e17482df04314a6626c811103054a5e12187e89fff1ac47ff529589de40cc3545293865608ca7ebc31d0bd2090c7eb529182420cb414f528f831e1a02717c30b1c5e0a32946c2fb1bc94a2e2ea834ea513011c10a81ce88030fcc20084aea50f0cb40c64e5b80b2396a942c3b722a94a0e026837aa1df152487752818d3249fe27f86b6a4fb09ac0da52458a96491293dc44704d62b3293ccf8920210db61b681d49fd314f47f452778122024c0b481e49f233e444cd47e580ce1f927f4c03b1fd149062b580670c06490293ac03b0a7a4142845c01b21153fa682a8fe920a11f962b587e4a4e70f7c938c53120a949be2d086190bf90eae1d5926d87f618da934c04724d149ae0ab808ea4d3153410a81caa4cf088c93340f98a7609ac07c52678c0607523e8c5690fa1493e2a7924ea4cb3e1c8285087873a421a931c47d08f20e3a930c4df0309497e2968582a4bb3dc419d47458e3a1d1292dd1732462092a867c227219e020a92cc61f01bd495e30688f8a4ab00ec29e9255077148ee20c88c88787152c02183c324750f361e68598a4ab3fa482a525384022602928c2170bb928de02c8a370105493e1df8372a49b07748c1524ba49649344c282411391493611f82431325492e4c0924b134d) (ReplayFast.packedGroup 6 0x3132a36cc1728d719e46134c4da8d631348748675189551ae33d90e90cf232621bbc2f105d608d41bb8c4118d2444c33d8c5321d231aa1bbc55d06ee3124077867b1912324c63a9281192d0dde2ae860d2226160c295852d0a5e0ddca338c5918c24a0462a43778c1a0bac177946b00ce089c04187150eb61f0c229829f078e43a40af8377162631dc2138486a8d743a461247e5844e1f925dacd31175e2eb49218bb49a63414c3018e5d184634c460d546998ca315c1ce8b8aa8cf14c42978c5ca8cb15ac8838f8724e9513e184944ea1f743ec93a546380ce0db2828c20320a1518600a83dca4634144918824ea8bf13ec282545da8ba280c2dd89e2a8bb16e42db89e486db157c1b6544b863a12dca25545b89664a82a2cc5e90889515e0c68680a7d7138c194818ca2d700c429a8a1a836f14f40db5155a7d625ea511c3cb22a905c63238a170caa05c43518a22a2a70a0c8a9506d80d600fc8b5424980ce089c041906d049151560348090a8a700bc03e508180b201f23e1c56b21011d4e1f180350f861d4aa28c2671de506de0db836ea5bb0ca496e544f8d661a7a9c3d387067d51361229348a8970bec95092950f3e1ea47ba874925fe19dc19d54498fb24bfa309c5e70682184c3e787a2a88f091419c5445867640f4279544386121ac41a754418ae20e3aa1fc4f3207a4e6aa1ed03309e550ee1578f84a4130bdc904543981923d52945c6bd25151cee0f7873b0f0546be85b8655235d061e1918186a86f0c8494a42db857a0b6a95fc2c1257d4a063139280a86b064ca1a4f6985823da277fc3211dfd49f601b927c88e301cc238531f805e00028d2c4d723494836195920c9afb0c746be427385024c7c13950278632409a1cac46b0729451e14685e505151a4e180869281ff03fc8a3543586364a62961c71b13090e5603983949d9b4db40bc4cf7880a4b0a67accf5073633da763cec7073a3b32a19c30f0d4550c626891a8a85f13cc81e833ea85b007400780bea8470694a11542b900e0664415542989921a8aa13c31d088950969718176a82f089ca0b5423834e08625a1c4b509662d0a58cc4b509662c6299dc2fb267550862a685dea28f10ec8a3541f896a12cc4ee541d8406080469d53e7a7ce2542a0dc4c91fc2028495254198a62490aa0bc5650dfd5056187932ca8270b0c35d4b4d896e12cc5a654119fe61a4aa07c4490eeb1dd43a34659861e1964351529589a24a52a06c935032a253aa05c4c7080d502608592eaa80f06940f15405903208fc40952378a2a148c2ef40c38a9a030a8a3c257228d1bce28692368303134c379818081af003400580d6a807152c1b952c38a964b0aa00c2ab06754ffe1f18afaa16b058c0ae90b4a7fb01b40208092a5d7134c379818284fb0104975427384fa09ca9fdc4cd09dd4fe62a7865aa7ef4fb44ab53f58c460f429f9c4b7096a2ac29f0d3e112dd37ee11482251bf54fc628c850d0cb54c560d281a926294ce617d933925fd4c562938515262908360f7864d0b7608327d9d28d05f63eca9f7cf750e354fb64a8823f12a54fae4b78197129d4fa60159232a7cf1c6c4b353e5896e12d42598b62a6874d0c0ca819912ad4d0e499819712793d36269831b1e994b96147863d26864b929f0d3e112d54f8e17c82fb13294f8611f89689f0b0c747c29162a7bf149428986608e33470438c8782a7bb11747ef53db8f063f2c8ee4b6d9f961a52092c12505492cfe2a8865c967b2cf45b68b3e967b193c59e53d980de04e29b1c7e3039e15342035305803a003c9b141bb83764c129ebc0b7020605ca9a7c00d269d4f56006800b01b14f4e00e801701ad4f460f281e3011a16429e4d1f701fa4f2490b53cf8182485a881d1030e014f2e263810327953da608d8f68a5bb139496e52d586224b529c2c32b27092cf63268b3ca79b08ac737426f85ee09ba7cdc5b71f354f2e05c8174a793489496c47d3833e1f4c0e953c785f61a5229dc53b20a14f167f09225254a428491153c3a6da4c42321c5770c854f06219836308910f6e25283daa77f03dc7d353bd8b9e4ae29ddc3cb22994cf6191933d22c54e56006801d02114bc68fb922502110b76060939484c70cac19184df215e4bc4150420b9fea0b74131820aa7733f6c2d09096a76f3f442f75089860e4222945c31325154ed618982f2a76706f410d53b18a9e1982989c58b26254ebe10b85a1275b15342eb53ab803a005c06d4b6d8ca62db29d4c32b260d4e9e1958fd49f6f0c747db53a5876e02429d1c6b7223d4e8617b939a9ea30c947a8539f85fe47725b5c1a503c902ee0dd80bb04352c865b58b290bce2c825b5c5e916d53f161948fc48547096c151539d860a0d2a9c3d3870e7d4e6e18e9208a7331cfc9cbcf6b22c53e0e7b78f6b1f0509860f2826103d54e5608593938cca178c7d54651864e3d421a3c325057a0d1a324c6490ca2142a9c8c5710a514e3e219844aa71b030499ac32d26694e2e1948ffea2b30cac15e91590df61ffc9518f7b0cca026e2f1809aa2b30af419184df24c2060c060810b22b14e262b481d4a4130abc19d4f6984b642ba16dc3291ed10986020920884130b6c1308208a70f3dbc93053859ede3dac97482ed1f054e0e7e591629f070c8c7c15129809e44a29c0c5430cb94dfe03480da811f003c00b808ea6fb))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc1a2909e96ef188464244178d121a1c12641c183825204a47841716f62ddc60c83a124da51cc93f87b71ff24fa293fc6871cb23074303927f18514fa620b948f03822dec5bb8c19074252049368c1b167e30940e48bbb0096059c140810901d22f3c02d87bb21c21b4c0a18be2a10b012c842526d967e309484a8675184d4256344928896ef105ca40948f16ee306c2538359034a154c250868b095a190c6138b3f175319d46124b778382105c5bd8c15291e154c60e83bf0afe49b45cc93e918411f8e1cd81c8882f1f8c3da86030382520420b948f167e2e4433a8b93053a43345bb47e38382520420b868717522e0c5ca8b8909fe504c3f14ba98382520420b948f0abe2ea45c886890cea2e4c5ca909507362e1c944c57708d219ca84ac6871cb2181c15e86b897532cfca404417a9022cfca4794950c061ed420b839f2902525ca4d94910e2a438402c90950abe1a2c34394670b06181c5d48675174e52946454ba9a91e525430187b5082e0e7c2af85830c0e0164a40949729360e0ca48871521c24254a518ba90ae60ae4a37928917492ea63458687000a2ea4a52c21526a5528e34585fb1c963252a4dc39f0abe2cfca4d5497a91e105c1cf94950c061ed42af9481167e525ca4dd49b1871525ea4794950e2a438430187b5082e0e7c02c90952922525c15c9480a92f1f8c6399289173d419629883a12255105ea47948105ca12840d28b3f292e0d642a990650fc6105c140817aa0cb1a2c25684a70942318c63b864320c9525ea4a871521c2523ca51949707423152a4bd49718a9528ea4094950e2a438402c948f294600c41d0807ca9471a1c63084ff057a1aeaa50cc311cba020ca4f47e3a47a1f8aa4fcc7518c60a1c5d8523d809e0bc4172923c967f1a243438b3ea9371a1c29785830c0e30f435b84ff18612cfe1418b3ea92b523ca49c55f00b243d2a48c60f24bd523ea4081dd03822e2c60f948f29225254a4f94930e2a526aa49c0592925527ea4081dd03822e2c62b8031292a523c60f949b0e2a4384840549b80b2526c8918c82a93b1d7436c9080a9371a2c2b986052933088c0e85495a922523ca4081dd03822e2c60f8059186631fc041871521c2525462b949780624202a4acc1f00b230cc63f80830e2a524e8709095082e2e82a48d48103ba31c2a47d48103ba0704a46c399291251a463882eb05de1d3c86182a8a9171a2c17882eb0aea0a1c1198604a9130e64887523d882e48f410e43ab83fa51e402c8c330aea31fc1d58ba1042a31f4a43c60b219d0eae17882e5015608741d58c7080ff01fc0a78bee9c971a2433984531c95520611081c103d5088617582ef29020882a42c66d193908860e982eb05de088415054838cda392e72587c2a90315bc15053918d161a241ad9390a8fb1a2c25684a70942317c629835b0c8551ee33d8c76a8ef1a24343865aa8db15cc5c7546b8d0e19d49f88c4a9a631a1c93f4c4d8bce2c4a615c68b21051b4e1d086d2982f0e7c1d08c52975b31841ce8b94881b0b941758687068a1ae20e0c1db0382074a1cbcc790cf2310a1c8cc4f0cf232721c0c46b081907060e08041073238fa1bbcc6307363152126c5510cb50886344846d0ce5074e17782eb053d07060ed81df05d60bbc0e081d318ca075c15041d38382077c6268603180a307a0e0c1db05d60bbc14f81db189a30ac1bb87b71ff2074c2ab855f038251ca0e9cc4d0c06074c87a81d303b6313461590530442306c1c2845307025204126438185e20b9425382eb094208d46988bad01ba4b9c0bc424d83b651b2110c1db182e075ca3541c186b601043458689034a51e42948c190aa2070461281c91776055c85241d384420e5c11081db189a30ac301868b049a019c1c081d3044e51ec63443818446074a126c1db28ee08846268c2b06ee1ee4395868b05e20bac1c08223046a15cca3e8335072209321c0cc1b28ee0b94175834528fa01845d680dd066a48744e28381138108860ed822128ee51ac033867918d951f65f5806717c551de6208067182d30ae3018c15185619e461d81d7180a30ba626c1db03be1a1c6268c33185619ec61c85510cf21ccc61d4c4d83b60bac1778c4d03be076c3da8377183e51dc632856b00ce320ca3e81d50e2a1d6c3e18453290652062b99480a9070bc41758235188a0b94175834517de0cd44cc54818d1219caa3fc50d0ce551f60ef8c83183e1a2c111822718fe51ee2b98604a8f31a2c34481a506b2154c294547783be51dc0eb8c82a8ef076ca3ac2eb05de313633282a086ef1a2c25684a7094206941bb835b24de154c3218c4ca4df1a2c9378c17187e157c8898e591892181c841526f86b61a2c2568689094e12840d2926f0c8614a42ba94750cf2317aa3ad11328e319e464a546f9912444c62c526f8a9a1544281855f0cf63092281c0ef0cf6322a1bbc0410d160ddca3794730a06088c9379471183251ac72c8573072151c633d80ef28e2319c6358c6f2502318aa38c68905121c543ad87c308a651c433c866918bd51c633d80ef1cb219e43038dbb28e149bea398687187e39643038c4324fe313a281d47324de30fc2818e58a8e715742af8c1aa4df1a2c07794730ae617f43038e5918b249bc63054738cf603bc33c9471800a326463c9281193951be3458689034a0d642a985290ae6) (ReplayFast.packedGroup 6 0x52b404981c1034a51dc34586890d0e31dc325844702c62bac44f85b50a521614574408f82c201fc03294ad01260704343808f0aa231c42ae8c77088e2bac57285b51f41023e0328c710aba058403f806501261a243438c310c1e023a0b0c07f00ca52b4049868b0d121a1c639854d0bae181c0b08c710aba023e7d084470cb631da03fc1c100fe465c03294ad06fa024c3438c77011e093c5cf824d07a216c2126c1c1232e31dc34386d5049a31ca36ac5470d161a1c0b085d6849f07048cb806518ee14e4a5680930d160bc434482eb0d0e06949348c731862093c2a383330c961b5445085290ada307411a8c75044e2b1a36ac68b0d1231ec20685850a52193444f464b8d0e16c656e85038c9a2b8a127c37d06a61a1c63883d10aba183c56e889715c62b6c2c1864b0b621eaa047c07f00ca023c618424d87c6058e573864d15c9023e02581c1011e0194a5681630382465c04984a705d6093463883cf22d2515c5f6424d988631cc17282eb0d0e1574281860f0f721cac1a28bed066a2b6456a85bb049d058e0e0919718ee1a2c343854d0bae083c62181610cf631c20b0c62318f501fe5e1806580fe0584032824d02c5104e2098738849b01949f441638cf6313a03fd48d00ca315c622809303820bac1778c1f00fe2e2c86f829e80ff019c018904f0d9e01fa0b0c161291a105c640416182c214c4296946718b24a04630416180ca058404981c1094e0bac0b187b70f6a1eec7fc905321c2105c6258b7118ba09345c883cb21be515c5f9424d8aba00c489586d3247e421c82a843309aa0f5425c878882c715743448687049a058a2a9d45717f1058e049855280cb0584a468093167e01946408c990aba519c0b187b50aa7160c3038d311935058e61280670aba1a24829838508a619cc2b98c93248630e2032c161291a01946418c5f02c62e4c0188c9d1a62189c61d92330009058e04981c1094e0bac1e590df28ae2fd2032d48d012607040328553183e058c37e8bc482c7058c62b45538c0e024c2ae855318321b5496f8bba8dab154c60c81c1041e059c2a6917718422dec60a80312465154e59f94670c0e024c0e085530c421b543cd92431c96316c28687e3041e2f223cdc093038230b43f18bbd0dfb083c2868e4a8dab157436a4553967e154c5e98c0480cb5234049868b0d1234c42a9879b0aba2dfc339845308da019403387c90f8617f43ae82230fb5019660c8bbb179e072403286fc96ff34c461485730126523469885530f361f2659f8d3117a6019c04987c91cbe2dfc3ac4bd396fe1c3a3e4c067167e519c2ae8d31012607543e485830f6e2dfe7fc94ba8f9317ac64b479b98ae2f140b1c1c90e9a180c829879b0aae15cc60f8c7f00ce058c3e4479b8d1219cc22987c3183d154e04981c1041e14347258c2882c717cc0ea408f8502058c047810882c305845bf948d167e0f2c2a994a51715154ea5e8b7f02c253042148567291a024c0e080310aa6083c0b3852b0a9a2f4ca6287b520a61e6c8428bd924662f425e9c1670cca0df425384ab17a611d42414bd3967e32040b3911b183e413c3a6416196fe52f4a4694bf167e159ca46809303822f4c86f816120d214c433a8b91298a1ed482994c2a98b181c0498582a987159c91f8453090213fc64d5069a91a2f4c0b08b3f012632044e8844720d1446e04981c920d342145e24bd38126129c175945717de129c175809328ae2cfc8344b7f96fe52349f48c8496ff5304a5e86070ace024c0e08e590f6a1eec82990e10f3619e45e990df16fe016c88d54c1a91a52fe61f8c56a97b34c4a5e50df80820f2c86f54bda91a321433294b9167e0e42a5dcc9b18c21f8c5e6420f8096083aa5ccc850cea326aa46c3c9291952ce42c85b5106d52360e0809312e12d5e2f985e916ad0eae1138ac081270e64049948d296618dc1d594b7294e2eb2a5bcb89073a31521d5c3ab291a318ca5ad4a718dd52ce1cc910f296500b65e18c1d18ea30c45f6802d029228daa59d48d07560b9417594ad296652d41a594a789fe529aa5ac68718de18a435c54b383825234a5694b3084e460aa59c093291a52b4a538baca9632e1c6348c2f18ce52be02c9486a94f1a1ca5354ad838212b4250840924d2101aa53c6290d6d5236a5380932919529e04983ab0732443c60bcc17170e0e6c5c154958c4e0d2aa44d3431292271c0c98962a8d72e241cf8c6281270704049806b0732025c0b481d2a5130ddc63852278942489a049c04107320704049455385ca12840bb43ab87320eaca53948887575254a4d855318ae526c60f81c1075644822a9d49503824a2489094790aa619e433a946b167e48f463b4553894e0d6c0d284a10d1612b42a986430382448491e8c78a5131a2461f928918bd30fe33c8675187e2cfc62e54ab8cea324aa54c59f0c1216f2a44d49529122e0aa52c67517215256a4a83a1034a52941cc94a70d160d6c25384a1095a190c5c482eb05de1d3c15454a783824ff2a52d49507420e645bac5510a9a14342988351052a452c029806d16f62e345c88b750abe522c5c7859f0456528c84a8b92a947067c31c87db0a155256a4a949b834a151c9c8549598e21d3ca4a549782fe2fbaa4ad09529230bac17782a8a91f188463746d380ae051c3695481a8ae2fbaa09c3bf221d4fa617282eb24ff)) (q (ReplayFast.packedGroup 6 0xe847614ae9873a3342570c64d15c12b9617b939927352b8617d91a295bb0bfc7d890b695b71a1c2648fa895b3095415d913691b7193446d4ac184aa0adc14746fd8dfa3ea246dc64f11ad1bf617782e500062b0456c88db0006304c1ac8c610dfa2f3246dc00318260d6c63782eb06b205940ad8167175a313c5fc826728ae11ec46d4ad98526059c1464ac195820094009835918c2111c5e681090c9a1a1c172800305de0a3415c88a095830d64630853915822b641cc8ac695b30d646308003182600ec89d817095ab19cca4248db8a361494339948511b52b1e1ad8c6f06b2006c009809117592b060018c13004a004c12f826b02122f32511c35d06be326c2574a1b898e02f420749138f3e23a67ba90b6913f40cc27547bb89821a1c1ae835f0f75225e7ac85d890d721ac48485bb116d21ae2da85b7115d1f8e34386b88fb70c9c83147c9840649d23e2c20328c91eee27184ae8f730cbc90847ab840e1eaa056c86b11d2064c444409d813a080405647b58aca45823d5c3e3115d1e6e101860b116d1e2684d844a836f00ec0db47519246194c471472587fe3f8237ec44704d6235a372c64d1c591b5634686b68da712fc91046cf8b3e3fda325c64d17e5190e7c3809e8beb146c28985908b7b0e8498e45b184aa0c2c41645579ed63bfa1e6c3cd17da141c713454d865e0632297c51b0a4a19ca283c4fd09f23ea2281c31d0675105e26784cd12250f3627f84f709f62fe47d443aba116036a1cbc44706dd0e4628685170bb50db688385070b790a0e12f865c84fb0c1c68f424f860216dc25b8694843b0814a4341cb8a6e41420e4c099068a0c2435b41c18b42425c2eb41718076286a049c4c1289d000e001941302e2024c638417180060f1488740938126310c20b947a8127000ca3c81c12242024c17882eb247a30c460e817118e215b41e28c75038f08d41d5417182e207040019121247a31e489482830cea31da0b8c1c1000644a4141800328f215cc2b7857703824484049923d1862318c63b8c1d18e231d4297924280ff13a435b406f87223212032c06f212500a60cc944a8007000c12780650052319403294b48053093c001949b186600a463f809303820bc41758c1f046a089c1d98ac08053000ca4d824f0d1615d45bb85fa8007093c03280290006314c62d8c2b0c423182001c029049e000c03f40c380d649aa03fc68b018601fc5c785750bf618845ca40c380ca2e1c04981c1094e0bac86f83cb28ae2faa001c029049e01940018c69291e34c463740038052093c001852d012607040618b3f02e2324c0e386071a62325a0e3c6871846497c3db8ff90766140c8b541718d1615d430285fb0446181c049926d00b20db2061c029049e0ecca4582eb05de312406186e5053d030e2bb94708053093c01480c3000618240b887b50c062df4a498c1482e3000c049925f1829030e0328c2f00ff07040e54029849e070401481cb049e156400186090a5a024c03f8b830b061ed43018c19044e396a03fc09322261ed43e2824f0052156400186090b3e070417882eb00fe05c42fa83b3018505c61138b7a80ff1a1c0e08093049e000c30491130f721cac3db8ff9006201fc93840c38bc617cc11a8ac080ff25fc2dd89750be6092a014c0030bc614b42d580650126314c3a98b9d22261edc3da8ff900522e1c8b5807f01260704172915318d607245e08167050242140b88bd502862faa03fc1c105ca0bac6208beb068a01f619a896e8053000c29680930382288c0348bb4800701940e38c5318ce07049348b9d006a08746328c2f000631a404991130f6e3fe493883df00fe189c63740038382000c5c380c303fa49a45ce8035043a319404986870c3601fc1ef92710ea21b7c0588baf04fa108c35b8c6e800707049348b9d006a08746328c2f0126000c8898c690c3601fc1ef8c1b24e241cc8404003838249a45ce803501261edc3dd8ff90dba4384014807d03fa000c056421d985e024c312821d170e306c345805921021b3c3018083211e31a210ec1c10799071e04981c10d161a240d2835b2936071c62b8c7d24d215345d08529186600d460f85570aea31fc113821d03962e2a10ec059230e42020e3c35b0d161a240d281c70aea14a42fd854d0c4232420e5c3b727f9071e321821d038e30d41cb8fe50051071e04981c10d161a1c0e38c8926a616c42128970838f024c88987b70f763fe487080290126070432581cb038e14342a88c8b03922f1c14083b30dca311c5ba86d317b1192e17284a10096011c0bd40298126070439285b1005249ca321c065034a31642a68c3f28f908761ad80930d1612b425384a1034a08741cb946f22261534321926f192a2cfca554397812630dc2ac8e590c0e34c461e421d812607043db8ff9043a30d49348b9b006a49c41ef807f0c4e30f210ec7b50c06087461190cd0e9e2f6a10ec0930382183410e83b315c108763da860303820bc417282eb046a0e5c313821d18424a141138e5b17190e5e04981c11852089c72d8ac1076e2e52127c06518c6526c638824f00ca318ca4d8c7106b61a2c25684a7094206942a88643167e0e5a2d8c68b0d0e5082127cc77049b19d484a8c7882c71a2c84741618d161a1c30b85d6811f0bc4175823301bd01fe3458687275901960328c55011e151c0b0807f00ca) (q (ReplayFast.packedGroup 6 0xd42898013039e07740658ead06063a146878227073a4234461462f8a42144c36785da8c571484289862b0c5e176a315c563006a02b41ad83591e163cbc7778f25073618bc92b8eac8ac71f1c2b185ab015a18ac307909c8c571f1c01a80ad0b5621ac31586fd0ac60cc41ad835912123f94853891f06c63bc47738e7300ce089c37f462b8d6218aa435c7c70c5e21aa3e3c513006a146c2cb8753857a472a2b1c0350c5e02b479383591dda158c75546fd915623c42dc88f88ac7182c48488f906c6247a01ac5210a26004c1ac802107321bf42ed8035017e1f1c2b188951dda34e43a98eaa8ac702b469e8eaf040a158a44ac60910a51f1e056835b06b23c2c7978eef1e4a3a14a0c8eac8ac702b41ac8ef10026008445783e3017e34f21e7c20704023ab201ac013004202fc1e785210a261bf42ed83990da62134056835b06b22ebc4358f0b1e5e3bbc69d8d0f0ac600d441b881710b241ac3d5c4cf20811bf6369884d06b60d645e387ab07a2163c37e47538a6a1d4a3d5c3cf0c5d1bf626888948d9f2f1c2ef462f815a148428986330c5e1ac42ef43ab894e128428d83ab0d9e0f24a5388e31f161bf2367c3ab05ca0bac34385210a261eac46883df0756000c1ad801b00260d6447286cf073222c2367c3df000602b41ac86cf18b630b46008c570c12080c45b842511551b3e00180ad06b61b3c3e38c69180618242ac89308d9f14d40018c7f181230cc305919304061b3a3e3c535000602b400d855d11de2ff461b803b0c121f1a477c5350c1e24c43e38003006200e45bc93bb1771239600180ad06b60d6461a8c671912302c62c8c7d0c1a158c01d853d07361f1a468c8d109423faa471c2e505d618a41a548d18026008405f48b1a4ee33d23d5d4950bb10eae25086870da62134056835b06ba0d643d584070b5631d463183ab1762106448b88b109a212dc8ec43ab8f560d6c63180ad18ea158c1ac8c550006000434385210a2612841ae84070bb2181c1ef82e50a36149401083ab1a3e188c638928912611eae34385210a26177c6398013004202fc0018359000231543d58b9e9193000c000820318611b4e2908513191a1ad435984fd09f213fc46485d90da621ac6398fa891930c1464684f909fa1acc35a85210a2623247ac85d691933ea444bc2f11d8522461ad8e1690fb52dc6314861912e175a408c81d01922032118c5e90bce2322056c5210a364c9c118884d015a1ad472f45079f961c6a056c231109a130c0568fa910221a342838bc30df9141e118884d09860b940bc800305e24c9c00980210c42186410c86d3017d02b628388070462213428384f909c61384012801b027202b428d85250ce6218444883cc90c321f443081110cda37b2448c231109a138c0c9880c815b08c442684e309c2141c05683cc90e712ec21980f7235d20462838231109a204446888ef11f60c7423b89231252135c33691630ff61ffc7f786fb1f4a21cc085889109c64a1a468c231109a130c993802122da0c54357834f259d20462838231109a0e6442c91b115b5141e118884d08f247f49ef88d10a0e274c40888ef124624a446d88e290232044468c231109a47f423e847911ca23d446888f711b719b426b8d7c902308c442691fd27be130c283881109ee1bf637e8a228a0f08c442684c3264e0d6c1ac861d0a0e0b9467a816502ed2046118884d23fa4f7c46d8f3a8463311c2f1823109a220dc41584b51d8d08c61188fa1060e47a440842318a42146c302932718be0ca462380250026008418390891fba18640e680bf259e456c24d84a1031e04241188274839b0ca4289801318f207c410c92c1057a073262fcf71188e4c9c30385e306b60d646298e271c1e385c5e3861d17aa317c70f84450a620c84a318df6a09f0afc3ab4337866e50d27fbcef71e260e7468b4fe586b60d647558ea307363a9a7e2c49b08e92dc61818b709f630afc04c4fa18a42146c3024e5f84fa1812623d3270c0e148428d835b06ba0d646238f712816186477b8f131e5a397c29886051d1a088ca314f71a64e178c290851b0c42186c30291b704fa216441d882b096e133c763c31d113e1aaa44dcd031136342a5b6c3051f8924c6298803b0f8d243e18088bb96da3dea3a8c8db0ea1226e1cd8d1a90d721ac49888bb0b72243a44ac895113641044504e598a36144c1ad801b00260d6472c4ec38006086274ac3230889397e1ad83591dee3c4c1cd8f2c9cb3164c9624cfb859a1a5267acc1728d132667ba868e98f3000c17882e504313106620882a98d750d47b8922a98bf0d6c1ac8e0f1c2e0e6c70f4c53901a06544034c4986b60d646248d0d0736312e1cf8cfe98930d6c1ac8ee70b7a3c22623c35d06b2187c30b940a90e721cca1a89289883065c4064c3fa07a0cea615ce950f3d308e3ce84f29843172c8db4bd5896e12d44874bd3899e134c4404bcfa1823f7a5e4c4c71f510d2615b8348978f1ac44e985130a4a476c8fb4bc38a26149432d4bc18ca63e9a5dec021176b132418a91b7069e2ed25ddc31321892ed62e692a4975f0c542648b9b80424a9259fcb3f1d8e33ea50dc35d06b2173c50d472383de032439144e789ce2b6a5c8c665231d2e0e2168e2496ff17349584b7785860262572c31d15c92dd618a817a96e30adc8764ac186062b0259fccf5073e) (ReplayFast.packedGroup 6 0xe7c14e855281df02c463780ef172a0e7c64e9483185103be64e9491016231bc614806700d601bc0b48003182614cc34582f105ca30f40778383192e0d7c6308c7b26222eac10b840f24aa0ee430d83df0e020e44920435f8af60d7a077c0b118de15ec1cd835f18c102c6009868b0d1203bc0588c850ae21514294801122c902c60588c7a86bf43a4a5c40b181de000c609853301622f341af87050f82425464e948b192e14941fe84e7175514962bd924f2971139e0018c130a660f7c1fd8c91040e52a2058c003182603bc8c4850d0a961eb464883df09ce2eac019820703660a543828bb70dbe02c2273c0ef0f5a0ff463d435f8006304c01b86890d0e06d493e825f2166326a077c0ef18f60d7c3a78be086bf129c175810b0aa503be630806f0006304c0778c8507422e54036816906d6325c9888bab185230f43068293844e0d7a077c0031826318401d857105222f840778b9518f6460491a8bb7192230f43e4870921c202bc0a18bf881df15c4630806f0006304c17282ef00da078437190d9179a0a4c93d8c9a80df313c0018c1300de2e5401782eb05de30a4150829f08e631bc602870f203a027c64d80ef08da06d48108533190901be110806e83af1a2434385430cb501be627806f01df000c609868704be099c32f8c9a80df321403781d718de15740018c130a6630f434384e721d2318401d839b036a1c2480e901f0f6e41542c180ef07be181c8778c9089cf3214627867b1935055e01f806b02ae0242207cc611922000c60982f1095a0b942508bab043e103c10393fe882f2d6459a8b36879b0b7c0bb435f8402496a1adc35914320abc50b435985620acc56440ad801e4342010c1051059004e1ac80130252004c273802106be0d6c33283591f8a3e52010c6650042105c05683cd0d8e149446946c79dfe3db43de43cd8a4a22f2056c359002604a401086c7079a213420b80ad0a4a235c2598f4d01823eaa292c3cd109a1b1c20b851a80430d64363831d079a2134010841700262214259945b252a1e743328f6b0252220477f88770a2621ec28dc2f7287d144e15d915086b30d64273c3cd109a1b1c0108bd323521ffc3c0841709e50d6633683cd109a1b1c20b944b1252008427341cd85564e12010c3cd243a11fc009802123ee059418a84c923f60f341ad835927be274c35181cd0c4e4fd2010c3cd0042105c00985130a4a1aec32d8e3515b21d421e6c3cd082f004c20b8f411082105c0098479108e1b4c26f86c70636105c28d8681002647f4219866d22c635f43fd8fef08b20dfc46946d3882e004c8fe84790d8e221444488db10f51a9e3368d7c882f2134363831d00423104009921d108e105c420866d22c635f43fc88231eea47ec94688588a3711f4009441384aa4ba2012c77d0ed1006e26b8433096613ac3ce8f6b0f0a1aa4353845905b2104a009c025109a0f34012884d0986008400d80131056201c0c9880d09c61eec7d4885905ca05dc07a86d30122146c41846d3804220ac18e847710821b3c423451b8a3613fc56346cf8c9a12ec8d24025804220ac36788072896216456d86d3108e1394406883b062a0c74159835b004a210497884b322f63d34222885308322ef44488e050c4e4cb2369c31d0cda4a5425988408d9f0084a1546c7804220aa317c2f7055a0cea315c5f30889148644f87828a370d6c1ac887c884b12842538500875719348d2435d89c6130c28041cd80421af201ac0c10849008601086d3109a18ac41b84b50756214c01a80ad09a213c43ce8f6b0ede1e0c40e90070182461441d402180422b6c31583ab0da610b428d835c8043008431583ab0a42144c2eb81cd103a214ca5986d3015a17a42168f2e839b00d418281cc8c573d6401a40218756214c01a86d3015a006c010883b01b2401c40e88110bd635cc21684c7017a3faa0e6c1cd0ead072619281c88beb0c84a2c45639ace4f3475f452f864e3f521d5c3ab0a37445401a44259bf637d21d5cbc70da621342688425006a1e3c50d8bd5075613c2212c0350f1e1b4c4268bc718a6487450d841717aa13ac1d5c79f1eea21647ef882283930adc8c74035860e0eac2648b9b060e0eac26480350d464f7c3698bc7064a0adc0e44035806a1c941d5c6d3075643cc01a8025002600842448425017e456c3c7810887571b4c1d588170da621348798c5309e61e7c7ba852f0a362282297c24f0602379448f451b8da61adc5bb85130a4a196c29085d9015a004c0e787511ea63b04735879b1e9d0eae35b9088846340cc35040cb86421cea01ad0f3006a0eac11880ca86bb1b4c4268c5309ca02b4429883b108e179c297856284631b4c4268c531792139424140cb8196214c369884d006a510c1ae8359281616ac1d58bc90996146a065c03507562f2401a8607019602b4290851306ba0d6424d84070bb239647118231004a0c9c7b292f08197032c41845638cda3cda065c0cb0ac617d46244563806a006c8a6907a819700d406588308a37205c42c8301096e1b1c34a40cb86ba0d64a058307098e006c0bb914d06b60d6462486231fed00d601a851b0a2618ac2cb82bd0ac618bc1ac8eef0196000429e80ad1e5e0d6c7858e8500ce1b3c756822701061c3c80e916f1a76436c6b8823724751b3e0f180cb815a158c3178f2f06b63c2c1ac8eef0c56)))) (q (q (ReplayFast.packedGroup 6 0x8d484a80ef06be309a077c00305e20b9410c855f0956089c64a8c0d17e21d3c01787d101dd12ae02c86fe890f0164a29415d82ba01bc016808f09ce522c24382f105d608d400182e516f6079c5c7860d044e2b14313821906ee2aea243c16900da0b942508524870701b487b424980da4a14160931082c70ff4850415d80de023c0ae84e7090e058c1c18d3109fe181c313909f066214d45bd8b8f06ee09220b1cc6d02c60e0e3108d3082c70f0c5f58c1b05e20bac11a8c69044e2aec25382eb053a0af4160818d15da28940c98a7882bb01bc04784e702ba121ca39800305e20bac2a9838302c6300c29983c31a621884313823518d2319c2cf8227114a199c3e943c38006300c34382030402319c5ce862726c1058e33284e7011e01bc25384ab078634c427f816902c5121e17288970c4e34c20b1c627090e058c23a806b26210f0e1cd806f011e139c1c185810cea34c427f8621213e0cc41248c93081e316a1c1cc1b07360d7e60c840f17510576273808f00de000c17882e5094e0bac1af83830a62520c5fd8be328ae01ac0ae9311042e0f0c5cc453180060bc417284a705d6300c5f5945700d605749888217173a0f0e100898687072deca418b8686bf000c1af8b7b16f22e4c5c385331c96490ca36435f80060e0c2b3835f0a6614c42968c010786302a2b3c4a705d6159c5f1435f800612b425384a109560d7c7da8e4b248615cc606435f894e0bac1af8beb0acf0a74a2b435f894e0bac72592430a3a15cc5f89457251e01ac0ae835f01222e94006910322dd0e0e001868b05e212b417284a705d612843438c27182231b45fa80670a66515c1c1806b02ba325498880910c423f4410b804326aa10aa2a9cc17081e5292273c08f00de3054273855316fa00bc17284a11a6213fc3038f49185e42548758c3b17ca121c23587d117a1154e27f853582d21222292d31102f1139e0018bfc811f023c618440f8d121a1c9fc43e3a7de1d02149d46b18e1023e04782930e2e489a149c08f05260a0c17882eb07c601a460e8233176208941dc898087c700b404782930086000c93b4293811e0a0c016829307c631c4001946b03ce2afa1f1c28300061a2c34383b90a961c5c2ec8607000208045d08b731e922e721bbc00316f2080c5c6429380de00b4047829306ee0ee64648c7286ef0df40018c7100022e2401783770f31058e00183b902c6302a1dcc20304022e8a1bbc7010c06307402c94a085270a0c001868b0d0e152c38b85d90c0e18641bb8001173e31d41498c1c86ef000c6048b8b174231fc60f820124590a0e00182f105ca085c38b8896811f00b40478c70849b01b4048421d85e20bac0d7c2870469023e0d7806f00061a2c343800118aa00ec29e808f18ea15643068283043a444c49887b707be40742ef81b50a922d6463b421d86ee1a24343824d043a31da141c60d0006000462a803b03fa1e64382872b183a089c125408f98aa000c00086870c32023c5c483a1077207f42ee93b907be088c8c9874d0c060a0a1dcc3a10c32000c000803b0d0e3fa43cc83df0e02070430182230507396c60e408f85061a2c175868701be023c28a92291fb6175c14381fd07be0ddc7f4428380060bc425682e509421a1c2049250811f0a0c047835f802600f417784ab014242d4048428380d2023a10ec5490cb506be62a8c73043a06bc2af8c1c843b00b463841af8a6a1284256840700060bc417282190c1e06bc1cd83a1000223245c4803b0f321c0438286030f820a0c1f18b9f21b608745d842839192450ca4f821da20e30720d7c0030002183c29a803b040644f20b8c6530369058e1028b96805b00b484a82ef05d60a4415440ef97b603bc5ec40b1840652ba016c06f02e2529c01685990c0e187431180b1186231d460e8067219e080c639402d8026529c0b880030d160bc434482e505d607840b1861d0c46161c2c58235043214a45c4802d11e622a446085f3035e30da016d4b7056a00b20b1c1e1294e05c40b1821d296e0ad40168b88843b0bc4175823518ea07565ab8c4d161d06be0018c0d040632220b8d4a718c503be1138203157502c6001800080df05c40778c85016231bc03781d50ade30a42b581af077107560b880ef190a02c4637806f193a159c61481af06be019c8c5856d192e31ec91c80cd187a324410e8baa835f02c4637806702e203bc642806f0006304c0f08b95175a30f40178545056a31ec2bf8bcd175608040d787010c060754041822324b2325a0d7c00318261a24343927d035e0a0c64d43b9a3160d7e6038bac838f15bc3394171985203bc6428171038e325c2b684530d122b520e3c35f0bc60bc417581c718790d7e00985e301de32140588c6f0d160bc434482eb187a08d411387e51182179c9898b1282e302c46378171192e0ee43ae86e91852019c0418c3c82e3004c0778c85016231bc037800318261a2c34486870ada0d7c44c8ae321b214a464d852b0a8a31840b8875907731f0c614417180763fe480e81710caa06d21afc003182607846148b950f8600bca4e40ef816231bc0018c130a660bc4172868718520d7c5ca80ef0736318463d90e90786326c61e8c910432080c602870f203a06c43278653160103be0778c290006304c29980b118de392c2b98c97248630f21afc06f01de02c463784a705d6) (ReplayFast.packedGroup 6 0x202437388b9100647f4455881f107a194c2fe88bd865620622fec827109e148c28e8223048617a42fe8ebc9173064c159832b1032180612186011ef922de19686e6916b212445a85ab0d7a46da45ac4d11fad22c62e69422915f0c4c5bf483b864e20ea456cd4d1aaa089c6a7415982b220c2455c5150a4e47f433048a986560aa2453c61b046d22964048849032e209a450c0110032069421480910c3e079a44cc1a703522fc41794897857240a244ac7e5258d224e0c992e091231cfc43dcf6f1ed621ea440c197096e2204444cff327f5221640181991091220625b92fe90fb134c298487ba4c24d7c7bd487789a621ae25b84ee90b308ac1148e6c90a7134435548238a3a14540088019034a02442c881e6901b13245ba47e186761f843414693904e204c122884e87730c941dc455f896e1a4a202c5e30ac608a41138d6087731454293880d0d0e0b943c7865d10460ee41a586b70c0e20dc01683990d0e148c0d28c0f184a30e41008203174e322c91b809d07be10146408c5d0abe24c21dcc80d05ca0d2c4118515101a1a1c29186b50bb213fc1dc484d906e30e2411c78f0a2a149c40686870cba208c64d884d09fe31da426c78f0a2a149c40686870cba208c4498c9b005a1adc2c782bd16d5211e42388b9116a16d44564847908e24b42dc890a908f16ec2db89049083391474e82011a6d20ee0d381a9060a0bca41bc8550c9e207a418c4e30032007c7e9818d065e036a416c311017d20ae29185151eb20c442eb9422903b0c74383d0b71f3218ba373c68710391b7636e833e81f7039438386e701f5208e453864f1171207618a8fba902f0b7c14f4811864a20361838fba900f51744c489930b6a26523f2c23926b60d7a178c2f1112e1f8e30c82348fa70ca48f247c7a4ba060a147c25505760a3a3ddc4bb0d851ede1f3849708951e6e197829a8f33227c77f47698b7619ea3acc32f0c4d1d461b184b908a11cee17b943a8e4b0acc91546ff847e1fa237ec44b01ea4aca1f5c4b906c60faa37bc65323491bc685b8ff30d411b4e18384c30a121b4c0bb46e3899a14c236fc65308991b7681e84ee8da74fac2b392aa8cf70bec8cd833c8cb3175495b44ed886613b484d844c82ab0554378833a8c4f138c14d8013031918860c9831b0bff1bdc0c145f785660bec2e3c19318d51706a1c87bc8b0f0c7494a4583805e016493290f48adb01540a7807a8acf028402280128aa7063c16f81788a6b1304271831502ee1424912829b031a0284009425380e2404a073c0e704a61bac08b4531896613ba1b8c37101721022294c433099a116a273c04919ee0dec256c54f0d450ebe2d180a507b9004e00983ae8957004c96e44a780265092207c0130cb1103600992e28263004c09840e1802603821e1c01327910e0e00992d086c3004c969435f80264b62068c01301a10a4e0098f928507004c8c6426980261702132c0130bed04ce009813283af004c2e340ef80264242047c0130a51009e009802680df404428b83dc805b01bc016808f03ae4fa4077424982b6438a077c0ef00060bbca35857b25120bac0f28a49053d087625b84d1252a13bc166941083af023c2bd802d000607944b841d3886605a625d91ae82bb010c1ba408f811e00b403780030d161a24343815d02d24e04a53840d0c46074c0eb80011886099c63b41d780060bc4172821907722af20e9c013280e4c4a0b4c00305ca0bbc0b4415d811e00b400182e505de05740b4c1d705190576009806f005a023c0ae82eb05ca0d1434586890942074c03594a70fc6188c0b482490a52162c10e424989420b940358587043b1b8c0bb41d3805a074a0b4c00305e20b9410c83b9114d057617582e5068a000c17884ad0d121284343825f2702057415a94a70fc6188c10c84071d9a004c12f815d02ca00fc3458689012a161c2c58529004604220aec00302ba2ffc6078269177105765e5826704d62efa04ec5410c461762047c02d00de000c0f2808f0006302462284a705d6057462b809d043a2b2c1328169178908760ae8c57013a023c00182e5094e0bac177828b02d341b4a40415d8006311417282ef02d2451c0ae4169800630241338265190217945e2409d81de0b94175836124fe4a22047c0031812311461982e505de2e2c0f6802f013a0a346408267013e2b2c3808603011d0576619800318120a0c55e820304020572047cb8b0d16307c02c91230106320c63f808f0ae6319414982890c4217fa04ec09d011e51d4641409d800607b46228c3305ca0bac04e8bef068a0cd456940ef85d60bbc04782a0813b103c67a408f85d60bbc239829e805b01bc016808f01de0274632835f171630cc10e816900d2000c604931101222e840068043183e080462b856b00ce43ea10ec35f171605a46198bb306be2e2c0018c0905e20b941758c1f0466089410e806b26222e8410b9252843b2ecc25382eb17ae0644a4b8952813b03bc016808f00de0d7c5c5821d1766522c63f8c1f049230cc2b291070e1e1b740018c09174200cc04e421d82d208741c1435f9866000c604802f1a6213fc3038627213e31f419882030a6e48c20aecba10e2e31f2077c08f005a01bc00184e702ba01dc0f3897100ee000c17882e5073e0e8469884ff0c0e1884313909f04320cc40778c1b078652c2077c2f105d6)) (q (ReplayFast.packedGroup 6 0x996008835e83af004414941a9802209a20d3c01104c904ce0088132834b00440eb416180220a0a047c011011d009e008802682b3018c89140e5a26a1a7a01bc49b031900d62f98722804705fc4994019806e0392008c01909d206a401a880f06860044011888525ed008e28a81a90a4e203c45c865d004600d400c8011103e20dc15788bd1d3d008e4078343104d007e1908f8080230d0c413834302c207f400881a70046501442a88f9065e13443f285e30d561fe47ba85fd0abd00660ac8849006a203c1a18019003e1a54349401f8986238c2148427106220b40ad802d08ce121200cc80f006a130c1a1816103fa1a4c1788035243a203c1a1816103fa1a4c1bc851d101e00d41a184c309c614040b081fd0a4e19cc34986070352145400881a70032008c0d2801f16d6079c93b83c707323e3c32d80bf07be0ae41968837258e1f9430c80010406001477e8e931e7e15a44984159806a203c42484c302b20f34291817902ee17641dc81770a2a149c89681a91d6217f642a864d1079176600881a70032069400f8429084e024405f81e70c4a0862291c80f006a05641e684e30022069c011801f05be148c45088948a4714540d48527061a197441b8eb0879b130c178c2f105be05dc0b383b9803206940f281e30b1e4532178c4e3034a063497a815f03c50566407803509c6130c28e8515034a0bc49e8815902ee0b7c97a42f1901e00d40d483430d2a138c26186b90a2a148c2ec85011d76211c21188228353203c0088019034a0c542fe83b9035220440f2869103c506a62fe8fe105e2004400f85cb017d00d640783430a2a149c01a884d035220241dc88b90cba223441b8ec11dca0cd441343798b1e12120d4c84d006a203c1a1888d100606940f183430a3a149c0d483b90d76130c23c8673054a0a841bc83cc911b203c01a82c110130d0c401c8271006064c404484d901e0d0c2fe86b9101e00d442681a503ce145429186950bfa17641a1801100321a4c75d8847111a49da426c51d0a2a164428a85230d2a17f42ec880f068600d44268ebb108e223645284231d69213634a880f06861a4a01ac80f0686148c28a80350d2a17f42ec86b9034a38c47018df30406058201ac80f006a0ee401181a525e221340f181e7282a188c999484d80460ee497880110032069415c81e50d23163c04843b9862a132417885150a4e007c8fd8661267e4b3a01ac80f006a0ae446b4035901e0d0c28a85270cba00d441b83b8806b23ac44688df05ee0abc9d084df116a1cfc7db88cd1ede178c01a926087730d0c29181a51c0238d46f88161040607f41808e2d0d2202743f988f916d61d24a008826868714541dc82f10a4e1a5447d82c30cba07f40b08343106e3b021a1c5150a4e19741dc8343109a23ca47dc3b9060a508c0d2932091f30c7441348f5847e07bc18c88f491ef155c39f48f59dfe17cc7bf422f83de08ba479c3111f7523c694687e71ed646b2477c4bb11cb36fc8bf482d8986004400f8177105a1fda471c0110032008c00f8427240903c607884ae91730c3445c48d7861a4c52469c1bd2561232626286a2918b157484340f9a05e0632072c0e501f1230e0059012918302941f887be8fb312dc32787d91fbd22c618a9428913320ac915484f855e175a3a2c4b312ed0f3e1e78d348dcf08fc3a24371898e0dc229ac4d123550e5e01c83968a5b14b4a5443f780b2020a061c03f01850ede3738534830f137c0c343af87ee0eba1b5c3b706d5082e17e820a86c344141b0474586321d12253c30d094d210e0cb8f4c859f09147cd4209859e082241dc32123e120ce1928ffe8437465c10d482ba70a1cfa40cd19f0f39204e0f893bc8baf30fc277416190260584178c8430bf9058641985d7102620ac1888161107620620b0c81902c2221426182f10a2a149c42742f1910a508c0d381a9104e200c0c98809065e138c7cf823505e2186c2804885910a209a0b0c1a7034a508c2e786070a3a1454008801906f62264452832f24223eec11a900305e2304c6148c6102c2186c9448c6f0a7a518c64248998a2a149c8fe884f8cba20dc1958fbb05e2326a41dcd1f064e0bc441d482b9056204a419c8331025210e18988b0906720cc11185230a3a006400f80db0c0a1012419c899109e23044078011003206941888f59284622c441985ab0c46215425e93c703ce1f9c7b586bb24ee4c2423b884291832264413484f909e209a44cc305064a0d1415e880e8d2b17f441545d79026230434a83052846175c2e685fc880b10146c082251d31175e1829423034e069410b80bd10320c9429185151132175a34ac813118623044098827118a0b7c18b88d30b5617342e7885510660bec25e86950fe61d2419d82ab055e4c5440f48c58b56234c2e788c506222262462c1a9034e234446288c906220bca469c819109f090c42748d18d0e4ed2464c02d063a215440782fb097a163c34a8b6b0fe60aac95e48999f762f8c5fc82270c322262461c3112845230640985230a3a14540d385270352069446083112846085c05e85d7065608d4068861917f123060d2831316fe17f245ec2c1101d22e61639314916f12f49e348b5912248aa456d26104523dea408c4c90d4614542938810915700d44564811a65a19822fec68710221b9c45e884f104e22d4413884f116e) (q (ReplayFast.packedGroup 6 0x108425984d706a6148c29484ef06a20d5c1a9879d0f3e1e143bd845b027e112a294c4b306a20d5c1a9814302921e1c2944691906e1fe2291c3ad078e2e12210c4b30a4510761a7835106a62fa420e8be6806f0ca401b9034883b0eb424043e58f3e1dec34a43a581ee1f921d1c35106ae0d54404434f8ee60e0c405877307ca12fc81a80f507460d3c1d2835106ae05b444a877908950f961d1834f10061dcc1d283e5083a20bc1c1889d10fe1a44431441d8ee60d441aa890d0b2a0e0c055888f07ce05b444a876487cb0d3c3b980930c8e474c2d584d7074a0d441ab835306aa11243bc877f0f0a22543b5845b02da0f9408593eb10fd0e8e1a783a5097612e426b88030ee60d4c1aa83a3083a1b6c486838304fa1c8c43f88c70ef203242f9876f08411b6e3b983a509760e8ca218856883f07bc20f441d922a510c47e43a3874a12ec25c88030ee61b6c1a883a3122a23f4184809323ea482c77b43a3869e135c3b9835306aa0e8c3bc876f083a106c06085e725561dd444543a3869e0e9425d84d70ee60d4c1aa83a30f161b2c20d85e70e4624ba1d1c34f06a6149a1a7c8030ee60e941d1835110ce130c1c19035060e221c07a8875097212ec4808927069e024c48887750c8e1dc43bd844e90eb0e8c3b98383110e05b4261903501ea0e941a8835706aa1262401c7730706229443a83a31006221a452c3a510ea12ec45048758ee61acc1d18875124d228629182d9109122767d88772912b0d5c1aa84d70e7111661ab835306aa135420d921308b10e961d18919074a1d6444148758eb2223a1d2c383074a239a435c2b10cfd219e1d184d709be0e0c443483d8b0219f2291c35706a60d5426b852287470e8c417c77306a20d5c1aa84c30b2a40d405580f5107e202625c802587ce009422543a3907a1dfc3b188350ee6130c27086db06a20d4c41783a30b022024428483d907e1dcc261903501ea0d441ab844b089e12ec323809310ad202635a84270a011a561a883570d291dd626e88088ee720a41d2c77307491d7e3ba844e874b211c1d2875f10a11f96329844e8ebf1d7c35788568ebf109c261850109c2308441e8926874b130c1d286db06a20d4c483890d063a212435786871fc247dc8db8901075e1f2c27084af08be3baa1e1c311201a02cc0bb80b707851a761ba83730016452a2afc35106ae42dc32a9060874b0e942af8479100a064c90e880a8abf1dcc1ef883d124a22543f289270d5e1b6c242835123fa47dc84c88d902ce0abc76443a5874a157c23c8f4110d5157e2af83a5063a1dcc1a883570ebe222c42d888322da1abc15984b910ea0be44e9833b0c8e503a2a7c3732806153c34e475f8db61bf690e84848abf0e9436d84850abe4874447455f8db612141d287e5243a220a24cd15d08950e9626f816d0ee60d441ab8355074a227439c87650ef2126422580f50fee02ac1f344999142219a1d2c6db09be05b418e877306a20d5c1a983550dfa227439c855f09321cfc3af87790ff218bc95188d5119e11242258675027e0e9244ec3df0db60d4425c84bd123a248435791b72806385237ec6db09be05b43b983df06a20d5c1aa86fd0e7e1ce425c84bd123a248415986af236e500c76482b911391bf618e87730dfa12e425e891d12420acc8b6833b05f222ca37ec4df02da0c743b9835706aa1ce42af87e70ff24a8c37e891d05661f3419d892105f245b445946fd86aa0d5c0b687390ef2130c1a886fc90d320f443448a188f2225641e8918849b010c126488d8b56191c45847738c0e1dca442c8c306e921ae41e88868ee70cc441c84db0ee521562618311201a00440bb483d863a212236dc477107a1b6c4058857108a0edc18b8848909b03d407b92b311c121261ab83530cda458c26b934c904f1b0c413483d907a211e3f2883e907b1b6c405838310511e1e3c388378ef6112a418c7850ef120b62d588b08f77179c732477386a60d5441c882910a24dcc2f387728d2313640b6835706aa1eec348449982da0d5c1aa8498904f1fe48b1482385660bec91546918f0e1a4240fc2b31f6519ee25e85b50cf520463269338901f1ce49a244998932060a404c35306aa106c2f38850900705b448c84df0d251f961a883570c9a12ec830928c8f9b0bec97f867724551e4636985268a471b0c29146db88ee11f436d875910d11a4e25d86928eb313641ab83530cda1b4c22c472386a2024c3238ce5089d1b6e23b884509b21a44369cfef0ff645fa34ac64d09761122349c35106ae0d543268d430f211a461ab83530222116a291c7870a451236181907c889f113c246845082a30acc0a886db0cfd09ce10882728cbb09940c846278c8e1a1230ac1f105c2096c10c8fb9008e009a2fec5fd1df60e7478b45fd87420e7c77545d99ede3dac456456787da3954812455f86aa0d5c3614527891a122c291c66d08b105a685b81690fe2124c3c085308a3b0c5426493c48a2b18543e68f7a879f50741e744ab89c604c40c644a785f2511a207c315283510361738fbe879b1d1c3c084d110d507560ea8e3283a3089402f81d0802300442b343c380221d621dcc0110c4d0e0e00886d2802700440094379802212aa1b0c01127210d7e00884a68687004420742f180221032098c0110261038600880e0852700441e1428380220e0a134c01106c1) (ReplayFast.packedGroup 6 0x8fc37c4775898614240bb804509551d7e261830d2566142408384aa8e3316dc38c44ab865a12ac050829a8e970c948f247079f9e27a20ebc9f904f21c1c4d18345138a065c0cc8961128e075c14989fc83af09e40cc8947063a134425b81d7131e1d2c4da8fdf0fce3dac8d486ab12f219942f182c124011d2e882904113bd075e13c819712c206644a384d103ae27c437889b48e0f1c1c4fc47238be63c6a37cc7e90df21cfa383c9f1096613443cc89e88df33dac77f89e88dbf13742f580c90f7a1be488445e589a20f361ea87bd019217cc7aa42db81ee1b7a13cc27909b627a213cc3cd12c209e44fc82db07730cb41db4341863a090c7ae878285b70f344b0827913f2130c16d898f062240340bb80b701660cb41dc42db8682251c1e6896104f227e41c189c509c627a43b889a30f361d2c06982da86830f344b082791e8227e216dc3cd12c209e44fc84c306be26d41c189c5063a27f438389f084f31c8c13c82db068217944c746db856650ba2f2c9c513f613a44f48691096a4a2c4ef434185b6271413c89fb0db61d1c3c0853113e10b6e13c89fb13d21dfc1e6896106821e747b58fc90cca0b6c4bc42798efe27a439183cd12c21dd42e688b10ebe271434a89a3065e22bc0f888d104f226d42f284f08eeb1dd43bfc4b313e11de616582a48eeb0f344b087230ebe27144c789e90ee2268c197831d05f21dd4a1385e30a391dd6391875f138a0f344b0877523ee03f47f09225093202d40704775928e1dce15985d68ee30c7417c8eff047e3d723afc3cd27162582391c9fd0e46512c4e2472393e21bd417f878f13691bd66f28ff30a611b6e1e68961048a0cfc15982af12f2251c94889b48d2b17cca1346918bce509a2f2c7a90e924e82294c5b519310f361e689a30d8e27a2291c2ab1c5d0f361e685232752263c29485e5136a4ea44c782fd26ea1a42291c3cd13fa4ea44c785230a5327ec12285291389148e4c785e5136a0c042918691938a0abc45a4523936a149c4fc84b70a4517964bc826384aa0ae4131455f834e08d21e6c4df06460f344da8529138a0bdc19e873f1ed61aac2f18f6f26ba4982294d15912f1149e35a827c8a473f7c7ba8522879b137c19183cd13f247f44a3852713fa1a1c195870d131e14a44e2929d05660be439f93871f6e1f1c7b580c10bc6042c35486651f5514a635993788a4f0c8c24089c526761cfc195825525d20aac7d989f0879b0f344fe86870a5212044e283230a4e4d22294c70d131d149e3a3878128b627c21e6c481138a0f3499d4523936a1d049d089c5068b0c1c1928345057a25e2258c6f50ff24a8c9b5866502160722209c325056e104a240c2b726cd11660c993a0889702ac07a880c883b0ca4272855f22cd0646272813303210f96415944c86ab0c541aa920b0ebe20321abc12706ad021e04383579fc20d4e05a80b9004d0d3e2a1854111610b4e0f7801e80530d4c34a82d3108a00a4402852910164aa442388288053211401484b7083a134440584e50652459c0c6883f025a1204410834f01ea041c22582650ef220e42ab881a869f13941949319107e12044108283106a12dc36d4029805206644144029805212dc268834e805300a44734351985613ba1a7c3e509dd0b4e1a98845069e1a5416988570d261164258885b110612cc268835106ae14c43b9879f01ea03dc3bd88790892191c56044b18d261164258944310a220e4a1e8f7889631a4c22c85230e451166405819510090b4e1a7869509a211644768871033212c448684b505a512c62688921098e0664426877288b30d3c34a84d123ee03d44148775033220121aac04d0bca1b3445842d385660b4a1a7c34f0d2a0d4c422869106aa03d4268816d08b220fa1aac4d106a20d5c1aa91f711da4aa481a915b111e12c426380ab02da243439c87650a4d0d3e34a833109a20d3c1ab83550ee21dfc8fb89210966439435d8bf68eff134407a8775907e1dce1a8835709661e2429847718d2a0d4c0cb88450d23202c908832f0ee21a4440d4771a3ee215a348c35106ae03d441f883909661a4477f444b86a20d5c25d844a8ebf33dc458475985ee194c3af833a8e470d5c1aa816d09a64392349c4e522ce0ca47f091f70abf00440c6452989a605b4349883e883b0d5c1aa816d09a6065487243a3887604b4080903086a710741a98529106a47dc07a883f237e0e8a294c8570a52157c34a84cd106a1b6e1a8835509d641043cf88150ece0c448f783e68d2b0d3c425455f90ae0414294883f0abe2082294c34f096e12f44814523869e148c48d84b91205149e82389148a4712cc25a88fe86a710741a988570a4612dc4504523869e24ac1a7910511ba120448d4499865e09940c444818976157a1a9c353083911661a8835706aa12cc24c4353898e3e548fb80f506a62284424875909660c8422c4353869e0d441a9891b11ba194c45085271062113a22cc8830526232a20ec41d069e21b445084b510c612dc438845310d2217ca21886f10ca19b42f3845885a70d5c1aa84ef09021e741698738883b107441f44e7896e22247ef448186ae0d542eb82d921c9116e336886a88430c5426484e7101a0134941837b0a9622c220ec34f1096114c1a7835106a6108422d8c5109020eec20e8b8088b7114c1a7845b09011076294841c88b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d4196812307760eb407781c3020e0142077c0eb1eb24f9406087c30746048c038831101de06040bd84a1256906060758f5927ca03043e183a3024601c4077831104ee085a091c0c109d21aec7ac93e501d606043e1812310f3197c44547c389a213bc3ce879f1ede3dd4930875d92be255c9468966824703ac09141818302121e2748488830313a435d8181090d1b664a189ef136205a44f3449d89a2270c4e082311331121e32f888e830303047ac941f1112060405b80b3073213a435d831101d6114c24381770db2127424d90bc830303ac085886303011b660758879025a220a243c01105e238746dc806919aa37f42b587c320f21d7470586d90502121c6f9488f81d6222e83a8e3491133d64a0f80c101d63d5c24e849b243a220c3328475021606060c08957110f512c4b3488389a213bc3ce8fd90646161c4ab487f84aa0aa243cc587286e266243ad3a1132d21c625b84b313ed21ae338866f2115219618e862e84ef000c13b45bd9a1a16f46258ee690c702cc431465d865e19720b4c0f702d117f62fe889a90c702dc09941bb83e206ea143c2871fa9215e01f880c8af30e342bc47eb803a10ec3f541bb862206ea36ac1f11f5e215c99486d490af0b1c0dc808503c521463d48749241120d605988348ba70c440f8832b0f36214435e89d3236e174c33048518b9a22bc45885510cc1202e12d88d08dab02cc01346418622127421d8f5702ee02dc084452f80da4e920c7c9d31162173435e412d89ca0cbc0c7818d025a09921f4c4b3096a2aba091cf5923f64f949088317242a048c272880b07463e548e7849d0166009c03890bd252903ae90e885103e219049a18327223e1d5c1f481950a5e1a84075894c8a5f0fa40ca921d0c823d6443384b510a24d0c992878f129a21947ef87e71ed63dec2f1852e87d34874320885126861d5c19381f10daa0fa4075c68723ee489446880eb04ea04221f4cf5906220fa236ad21d0c823d6443384b526864c943c784d110d22192350c4e90da91906428904f0c810fa64ad896512be0fa44b346418c820c447ac8857032e27244e189bf07d2272c8fb8fe123f603d405586a11355215e32083111eb248744ad896512be0fa44b391f71fc247ec07a80ab12aa1a8632984b309d2134435e86a1236e1e7c2d591de8c832144827885103e2215c0cb8863139647ec45785cd11621544330864106562342431c857032e214442fc4d110be3e54250870c90bf270c37889aa90af48741888851101607c44ab895f10ae4a344b384c923ee3f848fd8bbb0b9a03f405988b1004e4df4093808505824832428c8510f1e217a1f4c4b50c9a16d482b87ed0fde1fc43be876b0f0213ac24a849307d2471c957485fa43a217c436886b10c521be4b281951295218e90e8f5910ce12d426888630a422592436c953032a24e2435d21d10a21344992885f10ca3d6443384b510c621a65e7896690c706544314867928206544ad4865927606544aa48638e46250a42fd0f310a1216e23d86808e470c7c064872290af1fc43c0895d10ab133c3504851a43a21440cb895f12a613444ae823184623bfa428d21d1eb2255c4cc831f1382032442840a9816602a424f8f5690a326644df8723138100861888020838f09740e3484d802e002c084484b827e36620fdc01d01d607ea424ca6b0bce2982423c6af184121163298684907f0cbc1db42099fea08223acc2ad01ee1d6241cd03d254120de12d82a8906b02dc01348318ba6170c047482f8ca603dc137482b865608d2414c32f03e20c4440580f9093209940709323031d03e608c80fd01f120862c08514903714446ac481585be4b9a1f3c36307cd202e18893d690130d4c7f648059f9642da0b0c4d302c10026004878a900712dc2788ff30e351fa61948fdc8fcb0c0437a47e38602134437a47c789b63eda3cdc68920551e4e0dc8f608787130c1e140298052528a324c0290c911e2e01487928f1300a4898450b8052142a004c02900111b0601486c08f0f0c443ba4731a3221eb43fb470789fe38521a2c26526c90b5e2678a6084f30ac43ec41d784b219ca0b0c4cf1565026e0eb82790e62026c13c8345138a27c43c389b50ca60abc8fb80f506360b5c4fd82f703ae1c1c3fc88010e5e1d2413884a70356263c4bc823b02c11c1e1a289c506360b5c38389fa85af075c04d916d131e1abc1a289c50f0e26d4260868723ee3f8418a89d3236e2ed407a80ab0c8e15242d580a30cc20abc07282d7047e0cac4d14279868a271404d81d704f2251c0c983b912c11dfe271877e8f0f075c8fe809b03ae0c3c1a289c504f2251c0c9877512c11dfe85f84848df312f4a24409b93fa1be40eb809b0e633d044b0409b813627f437c81d723fa26d43278345138a0abc26182fb062205840bb89f101ea42dc3f6873104e206ac11d89788137263c26f8345138a27f437c81d723fa26d4157831d13e22b7485b8d7d047e1f9c332897913463dac160832b01363dea37cc1d7068a27144a3827903262584159831d09c60cb414d818d10aa263c3ba82e30df2268c4f484db0efe277c38d87e71ed64734355477f84f20d144e28947032625840eb832d0536138c0c6812b05661d7c4da931910aa263c37c89a304ca1dd4171831d059e27ec1a984270fee0d7402687e308151be61a289c505f6) (ReplayFast.packedGroup 6 0x2ac2417c3470012216458b84cf096e1a34277879d0f3e3dbc7b58f75105e4dac95191ed021619940e48b0290b348740048347064212dc42c862b1559216619084b70d8e296434a943725d61e7c332810b1eea07248f68b3890af280c38d8992868f0d1c03f885711da26a2401c98b100627ba42bc34700fe13cc3ce8f6b1dfe13444c5904113dd20be7ba921d0f1e22b2416c59d14851b7e36f88591ac6089c6ae47cd94621c6c53946b18b6a16e451945e58b0a18ca1a3c00906121794349834711ad179625a80090d62179434980088f7b133c1ab46df9d5e3a1c1128d728db7022444744ed856620ba1abc4b509e1018e26684ec8053018c0144021858e0082117c241045d047608e8356891b0c9424646a385f23d7a34ac19510ed18ee0cc8864876301fc04d424d876209322ecc1f1252515861958896872f14e41cb44ed896613b2014c56900510fa663c92c086cf0c4c2e686a28417191c416820a80bb12dc02e41f380fe2622086c2f90ee5017617d877280a31b7c529400990ae0d9c1f48009243a07cc02e810d06360144a2588eb15e904365448a9309a2200c2ec405d948a281c268858709e21e7c3d48f750e921f32004c36716321b6c1f4869506360d9c42b8051001223ac577400990ae0d9c1f486950db60144004831b11ce0be457840098b0e134c278879f02da0f54361863b06361e747b78183021a210c02e877b0ece509c2b088e705f22bcc45180088db70fa434a831b09a605b41b388571472217425a84f11086509c2c3879d0f3e15843338f6f0ece1dec51e818300ba28ec1ea8009086e1b0a34ac3e906ce487442b8a07063a239c17c85d980a229e21f4c36710ae134458283e9161a200c0288aec87d30d9c42b921d160a2a1c19184b5252a199c51a84d109e21e7c3b3877b0f3a3dbc0c1810d021e11142b0922f117e2c245838009896a03142f680092332411c2d580ab1162203432380f508a10d9e34a921d10ae0d9c3de83e90db6176461147bd90ae0d9c34a84d109e21ea43a4879d0f7a487442b807f27da1b6a3dec5d925390d9e90e885706ce12d454e86c716810d9e42b88df06cb1344278879d1ede1ef2004c36706ca002246fc857243a1344278879d1ed63bfc54f469591be487442b869511e612d43638a5891e7215c46f921d0d2a134c27887a90e92238c42180c900a228aa34aca0b096a1a5450645238a460cea476c981133a134440148eb85f2239e159944491c70c6411f934891c312d434a48df94a628d45288857096a0c8431546ff85f21bfa42bc857032e066490e8a07141a133c1188a0e90ab4a347f9885491bb1d2494b4857a43a215c0ca8a9f150e2a74434c4cf096a1e6242bca51146a294c3918a088d4b27b42f4899e890317a45a3430589a208c2114c1cf0096011c406411f899248940bc936d012103ae01e885680ff014408f911f00fe047c409805100fe1ac408f80eb243a120419384d1260e4f94434895480ff014408f904f00a2047c2408051023e08a403f87db20ce4bc2114c05101d61a4c274865f20ea3d645c1421da3da259a08fc051023e0c949ce411f80a24454028878f060a0144358887101d6197c268907509de08743ce879f1ed63dd490e88dd0d4a047c91788df0452380246fc939135226840b48996823f047c4b348dd888a3dec1908952843b50dc10e89a891af25ac4ba86c7129d0c1607583051eb225f44b589730beb12d42fa46d780ae04fc36b45e591ba235c2fa89ed0bca278a46ec9650bea254a46cca031efa259a182c051060a3d4246bc9a712a623568bd899e8c6f18dc9538218919f0d3c2c845838ad2160a465c687236e132446548cd9a2e377409f8daa9097183c79a456390963732202c4050ac515668b98559044e491a465c0e51061231e2679108870f15ac1c348c38cea3cea0fac1f525b522f67c381ca9173194c55c459d8bce28ea10dc5d504361672459c439080122b654991ed1509223e1c4807483d707ac44781e2914b01a40f548a18a1a435206bd3d301ae04220f9c4b7096a2c72054c1f30151225644a8e2a8aaf13bc2ab879c913b1af4274842d1c4d0d0e262834291370c742eb489587363872447c5470b2122260218e469107220c444839b15d1222670c83a11999220e7068e11073e332a43ccf750eb921d64cc87bd8f7a27023e1d0751c11174e1888176890f15a429e858283031eb48c88172824f049c08e81808833170c1d6c3b5116109de2d380a707b9085e09b812f004d070e85d8b330c9a2cc20c0c8351fc101467ac941f0302014407584e925421ea43a481c30ba621d4a0f92a10f521d243ce8f6b1dfe4e844d841c380a213a40c7818101d63d64a0f85870cca132418881771eae04041428835026e0a920c0c18100a213a42e9849c83030144343870d0939048e4d486c713dd047e4af90b712a9041e18882f3023e07c430240ff906a3d5a028c0ff00a213a435d8f5927ca03ac243921509a213bc3ce879f1ede3dac7ba875d25464dac332810b10f20aec15240ff80a23d6407593e5266a1344277879f1eea1d743ce8f6b09d21aec3e180ff0766389a07fce1d1ef610644e0944b13dd014627486bb01d621e4028812300e203fc41a91ce80a313a4244812309d21aec1d9805101df197c83a8f3a80a3048c0758f5927ca03043e180710746)) (q (ReplayFast.packedGroup 6 0x25044a5893d043e24dc2dc91b512850f9e25c83d507cd047e25c811e8c9712e437b451f8bd20f5428f45db8be6032400f40519efa0bdc15780508a3f0324732405191ba200201ac035129209f40284313857a363213ec6b5191900d64a480350d6e252413e803485a33bfc4a1427d84fa24e4363894284fb1e1c4994035929200d413e894083ef0b8c0fb92ce84fb09f449e428ba7aa515213ec93705160c741689163013624d413e921d12650b463fc8f750e362532145c83f126624d413ec87b0e7e4e84131893a823f10cc41340359292014413e8939127a00d41008936806b00d4271894d0d0e1abc18a91b70efe2ed485f8fe106ba047c92280a5127e1894a2f8882806b24dc11f8933006a250a13eca51145228e43b88a58840312f43b441c9a5e646a2028c94903921d2c02841018126474c2a486b30bb6147c8ed8cda80a307240808051146208045218a550ee2298a100c05114aa20fc509827d1ed608047bd427d8e7e4e8452782631441014613e828b146a0c540288775141101460288a50851709f41458a3914520c64471873f0e3e3dac8b18f7d045e296c9c68a0a851709f41458a250bd2090c97d428b84fa09142dc8fe101561b9c325427d927a20fc13e8937063a2244a26427d940a1a8c506421f848a24da080c9351296250435b81c904fa24f418981010eea24ca080c27509be0c4c49c85e91efa18041a092ef0ff20aac15782d102161dec49d801f03720954060828d128a0a2c14f86470d3212e407a810105d23e9c10f809b106a1b6c410893e8d6f0f0c9d489328d3f0cac3cd45c3917e0b2a13ec1c904fa0c4c2608ffb0b861a7c343900d23ee389c35b80b30dca14641ee9219020211dc27b930c8f9b07c4195880a8dcb10ac71346b783e20c4c7fd868710620cac07245758aea08da325ca35236a28ea13ece0304eb24e4121893c839309d40e486b684eb072452e8a7114de16d444b827d148217a447341c99282225c13a85dd129a192c51887cd0b761f9c7b78f6b0706284c9b592a3021619940e48a670cbe1b92325c94d04ea16d42618595060e0e0c96780ab0146192c49b83010e361fbc38e91c11271192e49b89330e361f9c1938f8284eb25044a688d7097a0e0c5098275113a290a13ac3831426336c19381f11f061d5c3f38fdf149e22b4142864b04e9235e46b83831265239e71881c11c65235e46b88df929a16d425e89391efa1fe47ba868f0c9a25122cec5e90b39235e46b83c31265235e0f88327129a16d425e8f830fce4e7c347864d115b293489f8a1e913b1b1c53143858afa16041c24769847e0c643b44897929a24f44a5894105f647743f38f6b26e6250a43bd3851419219ea16936d02711b7615986dc90af179c4ed46278af6188c313434986060d22116ce57045920be178817a90070a8412d81388c270cb418881f10c251976098865c8fb3090c50147a385724c6a3c5c2b113551dbe0fb88be8e4b095415c81b905164d1c89946c3837609942ec4695896a20e22c3c66d0b0d185685282a302110b66275879d0f3e3dac3b782d91381184e309879b0b92157a309c1f1065a0c447dc8c7901660bcc11980d50c291696004907088ab19b43ec43ad8b4a0eb216cc3d50bce3f247e7841b08aa0b6436142798cda09e2086d225214a47da004c10d1282002427481f30c26066497e807f021a1a5426483151fc24b3ca1681f7117e4bc234ac19928962792309c1f3021a26fa127c2f90e4907ce34a8613021a219c0f989e30d2620bc4f289db049e133c86046958d2a04344ad8323021a184c4f184f30f3a3dac7e789da8c274874309810d10cd184e08689410c261a56349810d0f1607ca309c00926ea0024086807f0f162bfc53f86130d291e2e3c589e48c271e7c7ba879d15fe29fc8f69385056e2be2086d21d021909b617c826c8a3b0be417b898284ef09dc44b83dc84db134418e8772821b0434136893286af13a49d1426d84da4d0c16ac753281909b645684d306ad08062f1832b0a390436086820110de065403f89510b72134425a904109d6259c3cf8fe10ece02ac90f895c840321dc40187a30f9e1e7c3b3872f0f3a3dac086807f001225944a8895d0b72253c25a8fc91f9e184c2f3921f0cca0b3416a86110402158433c867504da2552401c10d09d2227408688030f3a01fc0048f6b1ef6178c193851c9007134c3cf8f750f3a3dac03f88571ef2200a434d2c31395043603f8009021a06549a1937510d1043643b807f096a22b446b895709a2254418e810c91af0024456879f1eea4dd403f93e6918f03049c948bf865641f2456c00910f61e722f2c5f90bc9228e17c8a7a8e171c2c084489783f208d2313c6271161223e7d1929290ef13441ab46a1864e1a8480048658182231a1a3ccbb1fbd00260048347243a219a39ec4b50f021cf48e4448da3ee1a1c1838325091a1c2c978400980120d1c49c8195243a254a004c877001221943918753143921de1a3819510ca0022434c4d112ce41044a848658ea648744348a76906717cc711482f8d264f923c5c30109a21bd44ee475b8eb61e2a1a3c82f068e20cc58b8b1b09e61e747b58f79243a2a22419c83309662d6c42ed43d1dfd21663c084f290670c84315832128b22d72417c347001220bc42c8833163921664178347001248744198b5f0d8e) (ReplayFast.packedGroup 6 0x23c450a45c186ca16ee229907086cb1e3c0b0423f89a608fc24784b31016279c2f585c0847f0c7c91780c90d4a3a52106ca05142a1f8c5074161813608342dd856302c20ec411f819706c916ee0b08773137e01fc1868009020a05cc8fd80ab130a21a42dd873d0fe11dce00491fb13951bd64c287e5138508360b08563003e1bd411f93f30012256c03f830d020a05cc05593f712be08344a846f592ce08fe8fd800882c3026c00f880f02c2158c882823e8aaf03244f7436590e2134c42193e30192279c37a89ee847f01fc11f416182c2158c2ab84b306c9155e3638b4482c3158c00f880f0ee62adc2598ab302c2155a3b9c80f220a205c3b984b312bd1dce03f93ed10721dca40bcaa109660c8440b880f0889205e2f98a9e902312dc2598ab8901f44149a1480b8d8e2d923b9c31926920cfc1598a048ac7265c01bc03721e6158a3b6c81927f5158e2b1801f0eda26640cb8a8d10aa2a2a3b6c563289626622b1c9a923f600da16bd4430b4900de4cb801f05ae00da24bc89f22fd0b5e436895309a60b5c209c53113410b5e3ce841312a5017625a85ec806f16947ac898113320be424b401f80ba007c01b89971f86266201bc0370606007c4cb4037803e01744cc401f85ae1db402e89ab003e2db44b6401f85ae00dc4dc85630eda01744d592a9013613344c181ef0bd2007a01bc76d05ae01744d592a901360ca418389b3096619b498487f90ff61dec7f792ad021600dc0c6917501ea126c36d92cb288626ea285c6e90a151db616b805d13560ca418385a51fda131c39bc795206a429442690a28dbb007497845638482260a0a6c563029a051c6c34693998a33f40a08cb8890317cc24042d78fea0b5a315c7810eda3d9c27542d780ba0b5a267c5f30d490b5e16b84cf09d21a4c24144cfa43a026c4e189c1098b19b400d441d8c8e469216bc303243a169426383210136272c95989c301ea1b3a0f9c2d703e50c0e18184e90b4a120c16bc4c7206a10740bc423189661dca10dc4cd05ad017602e899700ba08c419884e923f6125c2d282f90436260224bc4d1063a24e40cc8773060b12cc4d0423180ba26a4a2581990fea24e210dc21b092d017602e89b1099e08c44d9405d80ba47ec198830509d2131424b85a4898b086c2d24305847e06644a18305128908fe11f84b30ba908fe18c84c5047e18ac4c545d593ce1dc44c644c589a240fc36e82f9126d086e2e680bd25aa481c10d4497898a175424b45eda7f64e5c3ce405d80ba01fc04d87370bda0b1c2f887d991e225da39bc7d90e6e512a3ecc07f013613344a681990b4a02f443886dd0fb2173c903897e80bb01743facf9509363e323c4c23f131917c64f7830513ed01762f8805d0e6f06644a188551289017618c8737047e449c02e898a8e6f12dc40889e7128a0176267805c8be34f8c18c89ef129a133c0cc88710ee5007e9e7801e8bdb04148e792b3016e02cc24d80e103164dfc0b542e186360b8219bc64f0cfe1f543eb87851eea4f72151c5ed0be21e2208dc11b05450b860c9833681e70b8407945df8a9240242ef472d967a3b9228fc3230a3d199e3369163056636c22bac575202117161708816879b137c1e645298646192a24bc30f265d10ce0c18f6f0e7e51321f5c2af159d0d0e2e8834283db08a40f643e78656223a114c3150992470c11443ab8cda36c498440e782da3dac39b92a30cce039a0d1c5c50cc1068615d811384aa044a08ac4c91f2a46dc08a89d2820306840d18736806b00d44a483eb0706250408083ab0b2a149c23b80ab0d0224cc4a28943019e24e426e83d521520f9a1d5c94102020eac4a58933128a250c19184328757130c27083aa886712e43598fcf129a1fe432685288757140423b842a820325041d5810087d3135c3368fa51fe237921d5c09b0a4e0e0c26b89451266250c49c816d06460f542f98432820304044a0427386461b3a109c64f05fe23920fac5dd1bcd04062ca8cdb008a03d41c183070202026c1d58213064e125c3ab81f1046a1f6c7e89067021209cc1f481f510c10eae5098a6714e60c8c25c83aa8427237c49941018b2a474c080821309191ac63368f3c886712e433684330e5a1ab2283c4c10d66140224bc5dd0fea125c53585071425125e3fa84bd0d62125c5178849121e284224bc4bd09ae19b42838005140a28345078dbb06020f542f38c87092d1fd65328a6d142a29a435bc3d509b605b4191811e8a0f12f4191917f08921fe4516877b0db50fae1f5893c892f10cc40744498a0e458a1f5c6b7129200d44a0844907d6125c2fed21d0135125e4788944889325341f584e309821abc8b690bf0a0212142608687244a3f84207903708ce3f4a1f5c94509720c7422483eb1299112626186870d5e45b42108fe123ee46dc4e9936d01ea0ebc32391a50136138428090bf0a0a4c4431285fd0d010fae25e84c30c9a4a3447887ed0fde026c3be876b08ee1a041b18449089e125c07a87f702ee02ac18883eb0b7624da20fc5f30192107a373c16d23f1176e0f7823f09be176a35bc03512921adc3c386e68eff0c743b4c3d50f751b9e49e89410dce24ca38fd1630fea4e3a373c94b12864dcc3fc876706360f5426f816d201a02ac373809b08ee1a041f389448dcf047c4a246e5a2fe19b43fd86c910791b6e3268fa68d6f))) (q (q (ReplayFast.packedGroup 6 0x3dac04d830302260b1c08e917f257e29d208ec1011386006c0808025018a2d0c18181ff09de1e7c3b3809b022626ac4e486530b7204740b042c7968607fc277879f0ef61e747b5809b22fe2a5454d82c715410c0e0628101137d00960808025139603144df87ab1381009606281011fc2006c8fb80f5137e044c181802513850c0e4e189bf096a026c0ff836513550b1e32993c083ff13342698aa2823b02ac40689c301ea018a08cc3a1077904061638119032e040408e81ff0636065c428411d82020472163c101018a26220ffc7bd1315047608989828233040400d89508203040408e84b50226046425a819703fe1d1c3c087bd136107fe18d819711c605442b141018202047400d811312aa1a549d04101823a040400d84e903fe4f9c3f38f6b22aa04a41638665286107fe00d811d020247dc7f0895f004b03d4055802510b506b6268889a804b12d41b181850f3e13ac24a8493004906163b3877b0f6d047608e80c5283e044c08c89ae823b031400d895a82330be418d81970231040604d801b09a20314089941f0b0e065c4aa80c78d4e257a062c01b018a047426880c712ae1e747b78f6b26d64a8c0858665058e25ba073c2c103d1031e29889c2818b031408e801b12a22634269831b0a62044c4288982818b0e8c17c811d02260c0c22980c5018e21f44f340c78f521d2480d922a818b04ec08984f30f3a1e843d48749018a4e844d940c589a60c6c7b781851ed6214c20a943102da0be408080c5018e0cf491586bf09661ce421b8435022e1bac36082a306d206b49d080e70cee19e40ff853e8607026c8cf879d0dc60c0a228c9130dc50e8e08e801b022613444aa93a10e8e1e04298895e823b047408984d113560e8c4e586f11385104623d809a8747044c00d84e923ee3f8411480fd06a608ec8aa411d8036044c0cb8955023a259c26881970de2257a08ec19709a213a44af86a71afa026c332811d058e45521ccc655216e417c228434586461eea149d17b13150466269884e81e73b4c1018e9a803703cc00d84d113ce268477f87ff0be64f3c31540f380360384149898d13ce27743d589f68037006c08c80f3081e485a00dc0f30f72026c14983450cda1344378801b13dd0d160898983136226bc3d589ba81e703840798119803e134425986f113521e644f740f98d4a17cc2f389a681e717f48fb80f501c2007c26884b306c903869e580f302320d1407040f3865e12640c680fd01f2128c079436589d6426c5e043498baa270a181cae513650b1e16082a483230c8437b416b9d723bfa089c037022612cc0b585a503220b164a2819512bd06460b5825f0b820644838416ba5da044e0b58113006e169406ac25f0b824d0c2ae80d5241d044e3fa816b23f6044c26885d709d505ae0b590f3060505ae879803704be170489f940c82c3487c4e04113806e05f40b5880f02261692090c64d11c9044e01b816b024204140cb825f1396270c4c283010c9a239415d811304da05820b5c12104be13a487985c1064e0adc1cc83488243048401b817d101e47ec2d24121806e47ec12f85c1227e065449a408d8bce145201bc25f0242007c1b284cd074600dc40882c709dd00de1d1887104be0344090803706ca023415d82550746133427787a9041a1d2489b88e30c8e22044ca408d81a24bb412f80d1058a048401b831f06ca114c274810502d611fc0468410858f1e747b59309006d09b618682c70a26000c86b41218242140c13683a3110d175e43c879e8a270b1c18682551ed21dbc99581bf004d09b6281812101a20e8c8d9826d154d05aea04816a8a07034428184d301a20e8c37a85128a070e8c281874525da0c6c17c84d309de07362eb81cd0f391d1626980d1169a144e277879d1ede0c8c94a936b0cca042c28946f5896e12cc580467184aa42ba32bc20d09a6255a281d1b301a11046082830d04aa0aec9ac43a3a3f603421ccd3670d75083637a89ca8243034412a8121057642ba068c5a501a20c2c12f85c103e20e642e78c79117d05462229295245e0b7497540d18b4a03440a884110746097c2e0820d09a613bc3ce8f6f1ed64dac3f192a2882312dc2598a6882a30e6412f880b0b8103460a8933d04be1704068841101ea140c13187448a07134c159862102160c8c281929481a305443c7839904be17041868411102e12cc5a68b490d0e4cfc1a1832b04aa195c142867101a1205e191825f0b824bac94a87e38216140e332827b865621fa136ca7d0fc62a820a8c1510f1e12dc26884ef0f3e3dd41d1944b14fa0c046f28aa082a30e8c3c7841101ea0c341cc825f0b8209b4259881115422a0499f82b305f2191c142827b0a061d0c37786c906560542136c78f07320e8c12f85c110162a9c1368a8290170d0c186933f0cae069c208827b050a38f42ae439987321692338c67120511fc601781b48687143428783428ee7419c9ec455d898e17841af4399a0e2097c2e0832b0732158423687a287331e3c27486bd091241c422983df1c4e460c1e583bf076638747158e1519aa15740188398851b095445f800305191cf62da91ba8d27402c88c414d829a1a4a0fcc1f904710e8e2dd825f0b82026c0c88008873310bc1e483bf07320f2c7158e1519aa49c487f923e83230cbc1d191f304ca4d940c8417385e205ca2f5ca09141e) (ReplayFast.packedGroup 6 0x4ddc04d40d18036002419e80d11026018c1b484d112aa034c4d5851d13660c8c00d84b3039a14c2069c00906d2018c4d9806300120da400d833d1026260c16b810081a3018c004836912aa26e44d984b301a1018e28d821d00c603ac00482d706d205444b3805d0fd2026c155907501a50546004806301d6006c16b915912fd03ae031800901d6017409d907081d7018c075800909e61e747b58151096627d44af8f7913cd05460a882fd0f3e1cbc3ce8f6b0562006c0f981ff12be259407b865302d107fe00d917b22b225f20f9c95d22b225d20a8c1ff12a103ae248800880c7087403140d38cda19fc42c87de80c7272c00481f3067a0c5499f86471842006c40984d106d2018c0a889c3013614c499a813509ca1e8406986c901d625ba031c36900c6195a0f9c1f300120da40a8833d09d21af426389cb1392026c4e991b709ca0ed490c85d1138217ec047834d07de18fa0a8c01b12ae270c19184b302a1082e99e895683e7002424c89c281d7191c11480eb0cca19fc33e82ab0af60982075c32b05520a9429f82ab01d6189c0f341bd820a0aec86b8003117d06b60f8832b0f36069c9d3411d86ae0092068d17b13610026004811d01a208744a6411d8012006c0128515105206f408e91b3035a255208ec01b004a20a427486bb0a2a1334012887109de1e745fc811c837b002400d80251052145427381ad864621c42f6400980120344343801b004a14544148659023a1e74a0f92a0823b006c7b5870d22fe2552004c1ad023a145404d89451286002402e84b3288624cc8bd894a823b04744a284c51285047600d8025105204720d6c1bd0a2a24f44a282f7055e12cc0d641bd83e6097c24b83150992006c01285cd06ce10640f888af26fa48640de869f011d07ce27486bd03e614541d8893d1286252c49b82f71ebd04761058437128a0474499420ba83e4fec3ce8f6b041600948bf89328417006c19381f11f0643cc49941f393a6097c90c81f3004a125a0f9c01b03e20cac1de4169a37a3f3a00dc16903e6006a01bc62b0ffe1e5a00dc4d102d2006c01b801f041618ec3a387810825082e00d899882d305a42298293041643cc00d8037003e4e2c24a420b806e0a4c00d801f04be13a406f90f3105a388c105842c85270d24149801b08b20ca4012434980360d2421b89388693006c58c84cd09e21e747b584e9085a037c1a48e2286a32c2c2f38b0686931a944cc9373134d0a4e01b801f003611fa0b4c01b0a2a24e200dc01b02d207ce0f98036847f0cf418a933f0c8e128a0b4c01b006e007c2688169076208fc2988348847f1e743d48f6b0e923bfc31d89c083e704ec19e801f04be082a0b4c25f0932195a00dc01b02d200dc00f805d052505a600d8037003e0d442288169086e25120b4c01b006e007c1a884510d1a175c4f388e113b9006e01b823f0036026c02ed2a903e5006e00d843710ba250a00dc037047e0c842228169003601720b4d32502d1111627480df085a133c711423f806e08fc1a8c3b1088908fe01b801f047e11141a88437092f2b9449e435186520d42222c01b126e24f43b8894286a3272c4f288e113dd0ca601b801f04be13241b386470cba47da11fc4d1006e007c11f80df09a200dc00f84e90bea10b417b8341106627b211fc437127a125c4a5420b8652131c18387371fd9018e07b8062806f00dc1058952843b12dc2688350841700dc11f84d306ca24cc4aa820b076225444ae8eff0ee21fe44ab8f7505ae0872105c0370642082c4b384b70a261112105c03709a624cc1b28955064208fc25a82d712a24fdc10544d3806e0c8401284b5876217b425a8f5912b512467ac833c82d34f942f6405d867a01744a04037806e124421b836509a6158c4d0893902d226a2269c6c70db1124643885870eda026a22cc563134211444d44037892208fca2180370b9622c43238663004a0c8c26984590d8e158c4d0893913320bdc1184459847e12442e588b1288600dc3238663004a279c19184d3096614c4917879d0f523dbc3a48567019e11644d8466387624b5432ec0f500c6195e4d98ae5138512462c3809b0646507c2f6420b83de0c8498482b10bda1fe41d58491041508fe268823f12ca254ca1e8782860b1bec3ff9162847f08fc4d3830511a917d64e489bf0bea266201bcf59006d19561718fbc8baf272c22889c28bab03b408445c1848a26322d2c21f1295046e160811b024a20d22c3c00900fe00922b3c87512ad155e01289368a7f096c32e451587620092273c4e712cd0346068893a8a2717cc4ae45038aae26a2275c6630dc205d2251c2b10755126626685310966194c84d93be892f0bdc1a04495947e139c522447f95ca28d223dc4b502c1112e17d919c886f3d6401240d581aa03421ccc4bb073110561588844879f12ec36d43bd8622232a136c10504d90b5e09d82d683e70c1c0f943a389ae47fa1b4c13b01a10d9612f85c0867b04ec2d2430387f2159a072c68901c90b1e1df91648527139c04d420d879e00020ffc293132505862698496823b206437141018fca26ea012d0f3004903163648844804b04044c28101004a006c32b811d060604040628b43004a044c268847b09de1e7c3bd89ab138626f432983630ea2112c34b411d8202009400d81ff041a009408080c51686006c0ff84ef0f3a)) (q (ReplayFast.packedGroup 6 0xc6c1678f591321047e18e83e481a7002426b80d2803f007c0c491fd132e06248fe801f023e0e0c66d80f5032225544d9831f0d9d064608f818923fa007c8f389ba823f06247a0811f031247f400f89ab02db23c44d9411f831247f400f89bb12aa26ac0b684d9063e26cc08f89830bb626c208fd1f701ea3d648b689af1372047c25c82430e3e0f84880418980122694879801f031205a41868105051e05ac32383210976006c9c192fe831300240b491fb140105ae00489f282d300244db41619fa60634080c2df2595031e26184e30fee20540bb401f803e3d0400489a5018e0024080930882a342dc4f941018ff223a44f940c78012007c06389a50706268446d899881ab135c06a40c7803e3d04004801f1402135c06380d381a6271a063c0090642135c4f991f701ea27ac2f9866d0ca61ab43fc87fb0ffa1dec7f787211f4e0e8c25c810b13c245d47ac94430182264411789fe80bb1b1c4e7401f803e017405ac4d7018d007e02e801f055e193c26c82ff0d4e23948bf84bd100227743a48f5913421bfc4c6405d8202054418380b500b905464ab801f0267270c08ec4bb0425044e25e82128203097c00f82ff00121a3459e8963001223bc4f9405d803e01744a9896512be135c402878280bb017400f81011332336c4d080f504e5040602e801f0202165466d80ab01ea13640898f5905fe074c4fa87191319044e17f81d313ea4f6c4ee410180ba007c4e184bb1392130c7ef81d30fde03d438e87f702ee02ac188924b130a07bc3d840cb80123f7c85b84bd16c1017600489c7064a0b244bd401f803e01744a984d90195007e00f805d12ce03ae26c80d58d4e27da00fc0d50986007c02e825f0d5e45b47f089d3236e0ebc2a486610c7e132c39d86a70f110356004805d12c61364069c0090d4e27ca00fc05d003e135c065c6a71341007e02e84d7018e007c26c80638d4e27d202ec06300ba47ac0438307016b1ad41eb40878012280202ec06300ba021c05a80cb16562c9c54986530dca11f458a40cb80c6017404380b512ce021c031805d016a3fb40558f5902da135c12f8a03132a236417e82410ff241d406540b5898e02d481a40878012018c02e8a010012131c81a80fd1eb2097c11480d316522a3c592866d0ca645fc37287fb16222b0c15f86c9010e4cc433e40d380123fb40558f5912c605b400484d713e627fc4c8878305fa090432987f90197032c10483aa80bb018c02e8cdb01ea479c0698b27152614a458e40d380c601748f38cdb01ea0c840698ab10c962ae2069c06300ba479c66d80f501a62dbc5b1851f16cd034e1908653234a12e43a98ae6816b1acc04980fd02061ebc04c405d801228048fb80f5001227cc4d2805d13c1018e03180b50036211c4e540b59eb2492c06e895701be26644e080f9234d01fe0f7883a80c7272c8fb802581ea009202ec4b9032100964e189570a5226fa00dc9c700130094004801b0332065c49985fd0b76009600d802500fe026c29a802500fe3d64a0f809b099a227a00fc2430e75006e031801b0012007c05a8307211a0aac069833d032a3d6408980d512aa260c02e8301013619b465e89b281a7034c7ac811312760356183908d0556035402e84550135035616a800881a71a84069893b02260c1c19381f1038a09642af40d38b0e086c25b8bce816b018c05a80d5067a3d6408980d313550356031893c803f018c00d849d01aa03ac02e801f04f2026a075c00901aa06541b2895512a6257477f87f91eea42dc16240d5896e035449c816b128503561b2893a81a724f42fe8279003502d603193430011018e879801b004a217c012807f0136133425b89990f32270201bc48106a1006e00d84e9006e018c069805d01aa02d424140d58be226a2069c00912ce0654879894c80c7272c01bc4e9006e4c94a2180250b0e120a01bd1f701ea0c5491284d100c600dc096809b016a24f419e8f59267e03544c28647135619b415882fd01a3116c3ea87d71ed61cbc8de86a8816b20a40124037801247dc07a84c912ae270c9a18323006d018e4cc80630bfa2664031801f138208fc2f98eff127a1ff421b92170d9621944df4063864200248fb80f50992270c9a180378966009403f8367083a026a00dc4d10012006c0318307140603444a6833d032a3fb43ca80b512ce0de404d89ef0bce04c48ba80c1006d034650184d1086e04749f285211351018e4e5801b8036018c02e90f320e1018e00490f3062a034c8798063013601fc08980d080c70024879831500c6034e328940c80c743cc00480631eb221bc08984d101a625544a9893312a2128c44691d681a713440048195064605843c8917f0aae24e424787fd03de09042f4841f0e421f3c987822c81a30c9418a91f71fc21a1c978848d075a07ea031c33d128211ec499401b801248947f084d100364d0c49e833d1eb202d44c280630136139409681330316266492580c109020b4a031c009003624f419e8fe1016a4d0c4e4922509a204c41968189018227042f380368037272426880251eb201fca0f89bf05b2026a004c0d1063a134400d8009067a034c409806306d2147411889b281a30344031800906d204ec27489ab00ba120a069c0d300c600241b489b9136612cc34889b081a70344031800906d226e44d989ab09a214c402e879d1362) (q (ReplayFast.packedGroup 6 0x336c2ca80450232280c32782b10646137c19291d1214a0424332883682ab046450181ef032620744fa411983de07fc4e489f5021f03dc32982ad03260c6c17b84df274235f42ff87410e861d640aa866b021e1cbc364803104e2105429e811883ff1d2c0a641fb86123d8a0f9d1f5085507be4be89b903e6098c0f741f3937205340fd819303e507ee4e4878f137107ce8fe894a83df269c36389ec83db19b41d1878d1f91077e26b866d066d074e1598f84839b04448bf81c78f1a0e8a0dec2b90ce106ee7b58f79022506b6286935083571ad468f41a1a43a06820d1cd11028637620d0c09b003e0e0c24141998f9a1b0a042c199020e021415581048253056c3638112820b095400f8105061a47ec04d92e502520a920ccc2b30035065e2a2854b0c690626458831521963f820b6d1fd006900260048b20806b002401a415b801226920a6c00913fd04c60048962823700244c84113801227aa083c009129102d600f809a80cb01cc03583d08007000c9d380650622056a032c003274e0cac94f8065034e049412e81068143335409f8d8a80cb17249d940038622000c0b688d30359000e0dd85d90142000c098806480071d4c001809b0376046c2ec93a706561e8c05a811304ca36ec41b4113801200d408989ab0267064c4aa41138226064c156895b12ce193c33686f88227255c4e58113137d02d600487530006026c08d8035016a0f0c1058ae52752255205ac00900362b944db4003865606ec2ec80a1042e1e8c188811b274e1904328921d0d7204cc00193b72561000e0dd85d90142085c18881f10182000c8498071114a0a5c23a84e1016904ce0048311065606ec2ec80a1042e1e8c08d803503e24e9c0998c7904320bcc0ef81dd04b604240a6416d8b9206b20adc1f1275e3ee20a8c4c31f2a03f2099c5410bdd0496344868b011d04762e780ba8237032c01082570da904564208203040a34ba081c4c32565040600f809b242a040490840fd803e026c23c808481cf039c54b864d1531039e32788b8818b3f3c4008749094d021600f809b01fa021406280e7243a002432f8b3d1c6a04540f0915481cf021435d80c582ca47da042c0fd020600242bd89b701ce02144f980c50fd9040e07e91f7023604744e991b72432233c31281670205047607e811d1162188c35e411d81fa046c90c834f0b2e47dc065822902ce078a07ec009023a049407e801f0136197c59e921d1c6a0b048aa4127898e0d4c013865502f1049608e80fd022b039c08a411d8d7603f68fb816723ee059400f809b019647dc08d835502b607b407e811d167e11a4152411d80122b7a08dc01f08210456004865f0e59040e0738eda81fb00241f58ad681d700244ea40e7801226dc15789c681a7034c575864f1599034e326865315a1032e8798024816b00244e389e113d61dfc4ff4085801226dc0a88a00804b007c04d847900120214012882903e226dc5008963016a204c4f084bd1fbe1f9c7b58f7b0bc620aa05ac009004a20a44b18085140226dc4e382f713fe06244f084bd0b6a22ec2f193a6810b002400d80250cb2007c04d812710520c444db896305ee0abc0c78085115e15440d64085801227ac26e831b13c21af44ff842d0ed2179c6ee817f1f6d009600480251eb226dc4d28a0101961f9c7b58eff13d5009600491f701fa3f8441a80f5136e26944e389f305ee0abc32989eb1dfe1fe43978271035608ec4bd401f804a021400f826d03410216012830d003e07c40de4025803e034c01280850706336c07a80b501cb26ec4aa8273136502160758085004a05b44dd408581a603947ac88470452034c7f08025010a25b2072c02501ca03ac073831d137626bc224898281cf034c01291f701ea11f407340eb804a26aa073c9af135a26cc18e836309721c7a072c01f01a60f0c01280e5136225544d789b309aa0c7437340e5952a2cb459786b7166100968798024816b336c07e8103064e1acc04987af2389018e26b831d23a90096072802501a63d0405a80630c9e0abc26c831b23a9018e00f80d30656018c7a08967003e034c195806301d503960698f4112ae04cc00f80d3004a0cac4e5806389860c548b688470d5e07dc07289d3034646da012c0250d1a1ae432f864f00c60abc77282c10fb1018e06980250d1a197c35c81c31e82255c031811d1695018e71a8f410dca11f4340402580c600940698f4101ce259c7f08229010a253a073c01f06563d042618453062207c48068f5902ee046c07a8977055e194c07387d70e5e1dec1378bc104a212e44688ab081cf19b48854063804a13640318025022a039c2e0873a81cf039c0124115803e034c229900d023625dc073c4d90d4d00960698f41004a04545a78aa516963f8432980e6822b00940698f41022a2a9c7f08229010a29d208ac19901a5039e8fb80fd003e114c0738353022a13640cb411586564cac09282ed04ba19a411a40e781a647dc07e83150d0e045400f4085803e114c7b482c1039a0d4c042932b024a071c07341cd803e3da418a8687022b0cac261845303ee4b3c08a879b014a10f427c84ae8333270c32986e508fa26f2012c0d31e82130c1888f59004a05da0cbc2ab0321046e19593a71b76046a069c009136e034c00f830723d20656004897a832319b419191d0831300244ff80e112c6) (ReplayFast.packedGroup 6 0x140c4b341ef9eb200d20eac2030a6e089412587290e4e1cd4301836c8377108c00d4185897206120d5c7531269069636783cf0c9a12ec166877d2291066625f801a832b323c9d0419185661e2a04ac00f002e02520c7c5810041062690c901082fb130400d416b8042225470a41698a9641720add119046504c61bf8020825b065c1bd412989c6006a089c8b30349041e213801a820b25dc4bf88f112dd03ae197829b0035021e1e885bd004102161b180208037044c08280eb0036041c0b58085010e23c42fe40858226041c19680eb00360c74139808504aa04a4323811b23a2026c3328135055104a60838113061a1a1c95a832d01d609540c789d30d7a4cfc264868703ee0622083c0eb00360c741398107010a04c4a44812d25fa03d40b58fb30bfe021c085815b065604a20adcfe101d6006c18e8273010a044c12a830d05e6028c0ad8647050a2e448e8415b899203ac089830d031e274c9bd92ce825b03ac042801b0262522418d91f702d63ecc043411382fa05a407580fd020e05ac089808710e617f2089c12d023205f408980eb01fa04349788fe10c26005c19690a2825b05f408980eb003605a407e8107055a0bdc18e812d06723d64121819502b60664001412d81d604b400d417d82d203ac00d80fd020e0ab417b8131291248ac39f81bb01d6006c0b5816901fa041c0878130825b1cfc7b5828e8237135c8ea411382d603ac00d81690226236c04d411381d6006c0b480fd020e0ab417b831d0226046c096833b0e7e3dac7b7816b02fa04c49518f7b24c20434463417d82d203ac00d80fd020e0ab417b831d0226046c096833b0e821cbc139832f0392199409a84ed04a20aa2096d489244a04b208dc0eb003603f40838169010e05ac40e921d2911044e08d815b022603ac00d816901fa041c15688f70dfd047e26c819081d71d4c0ca40e1861a20ba068c2b10cda135c068402181d6077c49f811f035605f40d08681058a05f4075802109c203844ec41ab823e00840be80eb1eb206843408307130e27449a087e71ede3dac9308f7b139e3e442f381ab03dd047e0be81a112b1038635991f50a0d01760858154804305f418380eb1eee275c07580e103f6047c010805d273e26b2010c7ef0ed61f9c0fd817d0b2a02ac0d080e1040212f48dd8aab1ed63dbc08f817d03421a0401080e10c0e49847be80c103aa17743ed899a84033dac0be81a115523de45a8411f83f605f408f81a10d0203844ac89d120b212c20fdc02113b1075632f84171c59017608f868f0c9a2d4a010c02100ba1acc4de41c18ede4e52070c05d01c21acc0be40e193b216d44e6405d804226f426181fb05be05dc17480e103420c9c3408099038238c402e82190666380c3078e2a8383181c0e081d483f740040bec0211379038601081fb1379017611885b50b6e2bea010c22d004201747d6831d059203ac1008987139e136c3b886a90392266c3fc8f750e3627340be895909c603841348f9682fb01744c382c9139e25c43b8899b02fa098c4d642018582199402e8987139e25642ed899b01d60b24116895900ba261c10089cd02fa26b48fe893f045a47cc07591fd0bc20afc10b827a82fb08b4164833104be03f40be42c1939e0b2402e89870ee2266c19780eb09c606343368135013508b601089d8823f12ec25e8b5280bb008416489d900ba047c0bec93f103a274208fc05d04be032a02ec9ad03fa0b2408f8959045a01744cd411f86161dd40754021823e0b2401089cf12b21b1c4cd826312e100860be811f066203ac0a88035004226b44ac810f13a105f607588470042275a08fc3b901d50086010897080a319b404d402180423d644c382c9058100860108607063a0b244ec89cd0cf63f8c0018f9c804303ac010805106560edc4ac4051863a0b240758fe30042014401a929d0e7e3dac7e783150eea2aaa028c1ff01d5008616484df023e266c300834100a226b415982f904aa00d40108986823f0b249d484df063a0b241958263023e05f439f8f6f1ed63e0c0c192a305da4c0208fc2c905560abc08f8af6859303ac19882c902a21212164d21d0d0105f60be868124564e8417c8af6858b4cf404d422d930e0b144d64201863a080411642c5805a1c32160c6a3139d0afe15982fb0b8e026a100c2ab0e3608043f3938513350aee26b866d05660722012d1fd00490a5e18e822c83f30f742d381f882e70074186855d285a05ca149c1b3040e1c143e0852c851f4dcc089427989861fdc0bb931100d242c2130c261137109ce26d8112820b0aec082427183c21662137d00b202109b60a18cb484cb1444a3f42618c9e1dda12ec5d5095d045608a8d3284b71684379860484b315946f742578a7a06d2120c13d1b3108fe0a481431b0d08ee65c813d198908c65aa85b915f908be1b99403095908b617c83e3067508a615c85b0843b38c48778e34843721fc3bc421388ee4592105cdb719a604fc6c44209a21e4dbc366837521ce2322102c76f0e1a4b3a0ffc33102a1071e0e39162829b0c2c3924119829a04644b281ef0772280a0e4c31d039107be0ff89b90c9e07bc4e4811912ca27d425d928d0fda1df407e894b277e17f20ffc11912ca1d7c0a641ef823206844b24119829a04644a581df803e11e404d41558562077a08cc1ef04be04ec0aa89c9029a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e40f0854507a106de01c8059006206dc368826b027601ea0dbc58b023200e42c682590012151c2a08543203a06dc78c8e4d04d649f40b38da0836f1f243058e4e807307840db803900f2059c13584ff1a1509ae2c68488836f00e42c6826b036e059c244837783c201e427f8cec84d71c0401c8079001207842a385410b161634287852b04d600ec93a87c9036a45bc1bb825f193e059c4269395008a0c7c24284890986009c27b934a84d7078466e820d1c6e337a106c60b023106de00480670072180c14480830446067603c81e10b1616348558167091213fc6924039801207842a385410a86162c2c681b7007206741d88d0919d634740e5907f0e02180c1448083044642ac69141b7996232b46558cb500ce00ec0e587010c060a240418223215632da0cec20d088e01e400481e10a8e15042c5858d19b2341c1358203033a06da106c447007200240f085470b1614ac09f836f0e9a1d5430186c524fa335c03382890106088c8558cde833b0f7c21540fb80ce0e1a03cc00903c2151c2a285410b161634000837f01f60f3c0e587010c060f8c2c6858b0a8a07840048547000201e407d8543073e0dfc2a083cf03961c04301819d0e12407c12c8d9f027e0e5a0ceccff1ce63b9c1fb8289075a3bc207dc0790a8e00040f085450a860a4407d8cff1de6366c36b8dce81f70a441be80790a8e00042a085430b1a143407d819d1e620dec00c8da4833b0a4407d819d00f2151c0f0854506fe000400485430b1a14ac0e582030e12438480f807b027604fc1b7848508d2083422383e4841b36442c18da8833b016402b8dc081f701e42a381e10a8a0dfc00080090a82150c6878d13196632fc0e5826b088e03ea09fc20d003501e60b3813f033a151c000800903c215141bf858d0a820f3c0e587010c0601e401a43cf879e3bba03cc00903c215142c5858d07c616342c58545001201e41fc83f7074e5264855419d827e059c2a381e10a8a0dfc00080090a82162c2c6852b081601142448485033a412423680e9214a029419e8027017a097c1618053036a492c38082230c060f8c9c483f8833b04fc0f085410a8a151c1bf80010012162c2c6819d0826343c45e83e288270f041fc8413079e096410194871c6e3c32209cdcf0286383a1fcce7304b239ea1d3c3a71de10f8e67f8d0519ce0f8414483ad844642aa0cec5450a82102c0b380090b160f8a09fc16703c215142a0858d0522067424f813f209212220cec5450a821634286819d08160eb480843e3817a06ac1a443ad802e01140b382b9021106762c6802d03390afe232838e833b16341f1413f82ce00d424484fd075a389a004c1e10a8e15142a085430b16163429582d900123a8c7588e6d19e20f5c1488dc71d5a3a8c0ce811921863acc31c8569090e05642d7850a8033111c09f80188013162c2c691790b1616341fc84112156460415f80091d7d10468c08e37046d0fe60f085450b1a0fe427f836887f3162c2c6842e857f162c0f0850f057e0fac27f83f8857f0a442a085430b1616342958ead1d62371c8618eb31c6e39b436f82bf1d5d0fe667982911fa614349318d671b92380c0a180ce87d7420c11b43e5827e376a106c3df03c2151c2a0858b0b1a10ac000820d03fa31e493a87010c06130c1f283e31c6e0f821f1c50f0a1a0f8a1f2c50f0a1a33c412c8ea707c7510480894610a090f861f08d0519ce44e468843e184b20e9c1fb8e7a841b151c1ef842b010a1504286820d069e0f7c40343d799e20964753420d879e40449b6820d13190f4627f8382879f3c2c12c8d0e8787333c12c8e16877b375c71081431a1d0d1e32783468763394412c8ce0875b37740a18d1682cb059424243ab898246e21d4cec519f209dc76843a784b23c3213dc86b04f50e8639d88a31f090e7e7878d1304b23bca1cec2771a250e6e13b8d0e872b335470a82591c390e0e6908f1d04b23c021bfc001263e00ec67f426d84e6333a105c20b04da052409e8cc084db09b46c24337866e333a1bdcf0b072a375a1bcc085089d0db60aa813d01a10da67528ea904b233ca1b3ce171c1e08fc70f43659a2e096478943638c7a4ec21abc1f106561c343854321812e0c8213ac27502310d4616f914e869b10a400d43498b4a24f202ec05d03190d068c0861f046d0c862cc8320867b3bd478882591a290c7e052831e866f387c13b8e0e86430c8419b43398372078a19bcccb19a208fc66643298c8a19ca190c3211c22096470c432184e609dc706431f87e20f72185c07b20ee0562180c19d0aca017c2cf870f0dd2192488842fd884600d216cc00105b2006a179c3f907fa05d216cc4ff1c810b5e1988151006a064c4ad42d5828638aa169cce50349065e0cb8fd0824312ec09042cf834a257a166c01b09c2026c00f893d1386006c270809b0cda138c4ab84cb02221b4c7d2428f810a0a3c0c287608593063c08c42c199b6006a15fc59f00510aa625e844a8537054400d41c989ae19b40e44021874e0082147c3a9004109de1d0802080f301e40104273873e008212cc39d004108fe1cd802082b7402c0ad4173802e05ca11dc23f047508261878208818b0c740624251a24e24e20fbc1f103ed092e1e286ec846312f439e41c7863a071a02fc05f04b108b60be9432844b029c13b420189861fdc01f8f8e83f7) (ReplayFast.packedGroup 6 0x1f408a89688103138c98c826f064101ae1868025202e0b7c271818d01d2409418a90b105c601ac7ac84c706ba487404140258342020400d802509860402040c01b0ebe02ec00d84ab0342020405d80b7244a00d44b4897f12e625bc4b682ad052d02ee7f08081006a068432f82cb06b21f0a040c01b034201ec04093e1107e1bf423b80b9820a026a040c07b003602bc05c809d09864b2c0b7806b006a06841658080817301ec00d84c3216205dc9ca92ce815f130c2718160813f02e4255409d813a02c40d0801b013e1fdc074902500d61d3c1b4409f88460b2c01a83591d41027600d87f701d2142417182df09c6130c2a98fe100d601ec0d0835d204a197c90e8083006a0b2c1ac90751d3d020e205840907b202741ed8693010d01ae041806b01864c5c3fb408389c63f4c0c6806905be37fa040c081029e052c657408199de05246ca407b8f0e006a03cccf7010d019e30f842a80bf1664004859080773c0c78f82591a4900e61e18e0e80330e9c68840098a8e006400080090a8a15042a1858b0b1a143401c8ed31dde3cc4742803b013e1c04301806707260a546b88fd100bd019e00480190a8200e476985431e62151c00085451dde00ec04f87010c063a142c58f0b00ce0a2405d808300f100e62c58fd100f6151c00c8001001215142a1858d0a1a14ac01c8393052a46541bf813f0102017c6b987b51a8d02067388e89218602ba02fc05f1a2202048618f36827f1c3c80e81b50e2a438409f8ed71ce23b546b48dcb0b3e08ac01490c31db104fe1338d131aea15b471240398a8e000400485450a82150c05d870f203a00e475140f387f2339a05dce6d180a3a9a057c6771d1501ee29585430a82151400480190a8e0004101807b0e02180c286858d03c60e4c2c581190c163f447868c051d0d01ee01c81b128a23b1203cc22321563cba02cc3d71d4501561b28ef6807300ec93a80f3013e3ac41018f3080433b14765825919f100662a385450a82162c2c6850d00aa0e4c010801b023210ac058801901764a6c27b8e3f031a38dc7ea80dd007203e475f40398c163c7c74c8e691e061f146c0401980aa02c42c580210b1a00242a385450a82150c2958e3708560f7c08c809900b20b647608039003239ba02cc60b1c663b8c734833504062612010c5410a86006c01084ff1e9d0086004801b004213fc04c4021869e1504004801b004213fc77040218b16150435c80211d2e3aec111822721563d2a010c58d0a8215142a380550a1a0e4c74b8f011e3a399c0108288805f00bc69340558012162c2c6850d03d500e616c80691d4a3a84133803b036a1c249dd901f072e365a017cf0504b23c82010c03b0c8500666b38ebb1d4a3b0475f803b0601002600480390b1a465428690110a82008403d81b703c2151c2a1852b19d2370c7498e39006200646c98167109a097c0da870921c202bc0a18df8801316342a185410a8e078401c81b70042465409f852b005e00c40048de3218600143e88e2c801306dc295858d0a8615042a381e1007200848ca813f001201ec017803100aa0dbc3a68603220e15a410640558b1a150403c8039036e0084a2091950a1a4044287844700aa2f646c28167109a122413f945f063e142202ac1b7088e14ac2c685430a82151c0f080390042465409f850d202200bc02c80551b1e059c15c884c80b31c04301815904190156018852b02e100be66e8cc11a3a00ec861800502b21c3c7fc901d02e20dba010c00900f606740db8079007246042c5858d052200840188055039600bc09d826b0a1a0afc0c581430a1e13fc1f58dc500b242ac6f441cb836e00840188039052200240ce80792302151c2c5850f003613fc1f58fd31c7601648558e68804301e40f08547004202c467140218af600e41be858d00421d8c3ee8291001206dc03c81e105561f243808603003613fc1bb8cc502b21a0a0cec07b036e00240f08547033a331c66487c91f0e07420cec0790a8e162c2c6819d22f237ca0cec07b001201540db87c9005e1c0409d860300f601e400481d11bfa13fc135407b80f200e403d837b033a460400485471a96353410194af03950dee8c085411aa501ee0db819d006201e401c91810a82163403d8d5f052235243e8820da186001203dc1b7033a00c403c8039230200242a3837b1aae1f2414887091a8a438402b814300f5016602c820c86f7067402c81b70062163403c8039230200242c59441232a119420881cb03160836113860b146e505c0c98a90839700e42c6819d036e01e48c080090a8e162c86184112156356c6bf8203090d06760db80790072460400481e10a8e15042a1858b0b1a14346528ca3194e32a43e487010e12180c80f9011027e014c1cb8083194210440ce41b7836e0832017c02f0e06072a106c1e10a8a340c1068079007200242a385450b16163473c8e49040652bc7818411215508362a285411e0100e601c81b780f202c627f801a807300e40f085451a063bac2a0854500723c0401c85470a8a39242c6858b0a8215140048039016200bc0e587010c060a241fb822321563c0a058ce750232182c71b8e76807300242a0858b0b1a00e412c80b11cfa083471b8e7e8163163401c825900f200242a3837b070e06dc27f8e5301623c7a1c3c58d0b1638da1bdc58d00f2162c21785410b1a)) (q (ReplayFast.packedGroup 6 0x4f4661405381fe02c40298069064e15042cd80831dbe017c2cc81fd11420f0434c869b03460cf400c80f3073e19dc01081dd00b24924138c37f0a7600020d1c7b31c8e1c5c811934e80d3014c034840f0bb901a60298069229a0d5a029c0ff0162014c0d1888906ce15042cd82710549068e70b83c3199e383c139824b1c3d014e02980bb820200d2029c0b100a6020c11b80f90346376413881451da9014e09d825101fe077c058802d064e22241a1809100a60c841ae81fd016e08540008365214e0dbc1d7825d04be02ec3809267069d0dbe73d823f1ce50d967768f091d563a0ca328d6e86bb17749e18fe086430c841abc1df0ba50d3e07c80df1e1a3c9c11f8ef0868702c407f8309064f500c0434321a3ee177207fd0c3016203fc04d88851f8e5104336819c81ff00b40ef80ff002a468428240ff84a2077c01690110a2e0e443f580fe863f43c40c6807104a60cbc2ad8504851314dc0d982070e021c1430187c1051217a48a143138486254a188c4bb0d1d0c2601f8213807a09ba0ffc5450425006e0ff801a815f02bc00d43019ffa006a17ed06f003501fe03f801a8403080400d427984f2006a177d1b90035084e109801a8207040c00d42d9908e006a063c0c700350b5e189801a85a71cc400d42bf8a0e006a15ec83f00350ac6383801a855f1dd400d42ad8a4e006a14ec35d00350a6e212801a852f517c00d4287a4c6006a13fd16d003509f6284801a84f7165400d426f8fee006a135d0b10035099e270801a84a313e400d422b89ee006a10cc4770035083e357801a841b1ad400d41eb8d66006a0f1c5010035077e27e801a83a313ec00d41cb8986006a0e0ceb510963cb20dbd119046d06c62b88295046d067677a8d1504ee3caa0cac2731a2905de00d819523fa12840bb802d05fa006c27f868717f200b41e583c9172a050c0a78be1189e4114a5c829d1939065600d81df094205e40bb80450d0e213485293bb005a108c32f81950069059e0b084ae813b45f400d40138036004c3e6809d25e1004e00d83110986004c0bb40b7a01a006a009c1670036004c05b900c8027006c04e819d0596006c18884c302f202cc0f8832b013a08cc009829f05de0d5a0cec01b062207c466d83270a4e1d5c7ac91e50ea64e9c7e885ef041e08620cad07517ba2fca0b8ccc519aa051467e416d9b7610320b3cf5900050586038901482ab40dc2334151827e0a920a5c479003504fe2cc80090b3503f6158834680bb04fc4d7805d0f1e26fa02ec13f135e006c8fe8035029601744ad82b302a2279434380fd0e7e48ac17c898922da1c3408c8601133903f602e895b0296137c7b78f6b26d649848d48f7b0216030433285e31f5601744ad814b1ede03f49304151829601744ad831b1f6627720a5c13f135e01744ad801b032605b209fc05d003604fc4df82d713ba04fc00d8151006a26fc15782f700ba256c26f8fb710ae043a09fc3071ea225ca02ec32d00ba27941db801a80bb487404d80d1135e006c271813f006a0cb402e413fa43a02d204fc31b0865024e158864f059a047c08d8155013e255a031c01b00c6024c0318985003e026c0b08063130a0c74159813f02ce265209fc14b02e2254403189850566006c35781190c02260400f809b062a263400d84c10d0e04ec8fb81c1259e11dc0ca89830ca604fa0cad225042e0c54195825506be0d0c892827a82e3006c0b883b9132905c60318985063a0acc0b3cfb31319052e4c68063130a052c4ca93e3003e026c00d80931bca1fcc3a482b3063a0cec0b0c193243a25420a5c063130a006c0a88937003e026c0a5801b08ee0acc00d84c1237247d418a89d3241626344c4808526663b220a5c98d13a646dc2a480630036054449b84c1003e026c27089830cc20ed407b863f02960fbc4c4842108ee02141ee93951b39052e1d5801a827f0acc0ca818f021d018e0318995064a0c248f1801a80c7007c04d801b131a48744a8832309be12ec03187e71ed61aa4332859519b601143c790f3064a185415e896880c73f7c3c78982803f018c4c2801f130626345b8801b0d660b4c4ca406380c6260c198801b235a1ffc37d80d112a250d404940d18ebe006a031c06301a224da031c063132a0bdc00d83150eea224c4a840d1803e0a6a031c64f003e261415780628127054449b401f8126007c49b40938562024c00d80d1132a1f4c08f895081a3024c00d82ff19ca0342049c01b0c8e193c0498994822b09f400d410183be006a07ec9db0192267206dcedd1d9208fc76740cb9d5208fc75240c383e20a1c11940bb8a6606c204ed1fd019501fe23e847700fe11f4423803480ff25140d5809b00fe07bc2f5917f0ff23dd404e88f11299027652b9341144d01fe0d5809b0cda135c271807f14ae069407a809d0fce3dac3c286a90746027e18b9302813b42dc0818a4680ff138c04d866d006a23c40e3810b1fa60634060832f1eb209445228a3300fe2992041ce43001240b203ec01b23fa00d403e8081832625ba03ec025129d01ae9b985e71f99009600d8025034201ac88280fc80d71dd4012809f004a178418681a10596009426384e31eb20b9418a82df031a0c3480b80e9204a01ac211842726320b8c85880db013a0684275808100fa020a04ec3ef103603c2041c2df061a138c04e818c80fb) (q (ReplayFast.packedGroup 6 0xa7e083834d05a5093e127861b03a204041a680970246041c14f93c303ee1e4c009429f824604041a6828b06a209f2127c12302020d340d4420b81963ada091c101020e00d402e8123041604540c989990e462702105c953020e25740808035022a255c77f87f910023dd43a482b30dfe254413f875c8247048c105811512ad082e091895d12a6041c02e8101006a0c6477f87710ff220044a88f750e9209fc3178967129e255425e82fb116e148c97f4123820e017408a829f0246040401a824f0416041c02e81cb069a083c2a782b1010a26841e689e6849f041c02e8115053e040401a92611ede018c39f824e82470b8413f92611ede1cfc0838101006a208c09142e184fe04540838101006a082e10582cf8192094a14fc999079a27020c5c6530c9e2d9a095c2cd03260e8206bc1010596163c06b8129065a4c640c6812b020209bc10093950316079a06bc09b053e1864080827d05c620ac13780f51fc20aac1a69075208a035c0fd8d74853f040413780f504fa0b8c7f082ab20ea21349ca904501b2360c94981fb83f6047c16741c383860b840734295897a12e44fb429192ae0a1e478895e84e70e7c7e08f2904db3c3c1398d12849315cc3398645053d082e19189c113de064c1598fb313cd077655a8ae501a22cea0ecc315055d075610c809a836b385c1368e1e83530a2c11b41a3909a45320c5c0e90096009a0afc129250d02560c5818d065e4d3a026c1cb05820c1c4268524809302540788267026e04bc02681cb005a0b4c024826e809b1eb4124804d05e20d4c0af419592de071c4bb40f1816a1212024c04907ea459428880f082bf1b340ec41498cbe41d41648f28812b06540af8095029243720cac381010d05de7968f1304e6345a010c2cb06b20082007c00f029300f41004005822e052400283cf1f82052e02481a28293045c0028d0f1e4a09cc7854117800a045c0ca81a9029203b40bb803481db0bcc015c1d104561eb402683fd07da0b1c0798511005603b40a5843c829307540e8822b027605240da87ad07fa0fb401580f283ab386c1398e28836b36b41398da0832b00140ee80cd056a09ba08bc0b11a4100ae02680ed1f1d0016002802b022e02c4690827701623d0a08bc02b000a0e6c792402b8ae2465414a802b022e35c4143808321e208dc1de80ce822f00ac2b8862900bd00ce02f81cb00160054079810707ba16a481b850f0ba6165c3c9884c805700140158571052a017c083861f00ba0d040428405134100ae1139440800b0754019820b022e06541848e8f05ca0e048618ddf000a05643878713203a431c148845304ce117c8a08403221e36b46a08e61231200ac295850d036a404412f884c8613038c0cac0331df215c414a8d6b232a374414390f11c26065401141d580661a7477c9441232a0752105cc7d18b215141b041d58296065401a41899f0e49f208bc0331a023464071c545221a4062019c0e31a020a4423580330f5a082c13840338522443c66e853308d63304234800508be099c5c68403193e00cc67481590e1e40740da825f0cea34747c4818881c7075414880e308d6045c07f83bc822f1eb410540e384e203fc172829108a611a4235910f000a375c000931f00ae14cc74281590e1e1c4c80e90c7036a450408b825f1b4a038c8124291a0260a441c742e582960a1c80982918a1a4432138c0350296221207fc1d104560fb4079845f01fd075677780b11e0106a60d48ef91a0209cc77441a9835209dc11f8d06832b374470981431a0105760ae827101623c1c11f8f2282bb065402186cd000a04ec0ae83df221e0a44138800103aa51546bb41d59d163acc30781d4852306540e8813b0086024400b8290832b09c417281951e210b960588f23016209cc694429188823e3a138cf2b01623d1a037c3ef00dd091e7838f2304b234a20efce3703bd089e0e582ee83bf0da4305803a83bb02c41c141a99e2a096468c41a3809a09ba0bbc14b06e60dd4288850f001e10f40bb419d9e3a08fc78041778456074400683dd01e505962b8805e80d301a478b8eeb04ee342a07fc38f2026146400b843c80d301a411f82731a0503ce25780bb85ca05da034cd1b04b23bea029c053070202ec0298e3f00d2391c058808701063b7c02f8599003207f445080f303d61a641cf8059044e05943878711203a1cac13881dd037200840c88247006a0cd407f416581e600641f083f719fd03fe0af9403066e383c14883c281770c240348053016202ec3e580450702021c05b8ede81770c84034c05303be02c40168623017601a42339403010e38fc00691a080d301a424240bb8702014a049c9cb012626aa034c62300a602c40a5815f2806021c23980510339014e05d940300a618641078623041a09440ef80b1005a01a40d181a902ca026c455823701fd0596016836702ca1412129c953133226a44d0831b103d059609d802d02c906a601680b103be09440298623280601a40d1836700e206a480a85048353014c3119403016201a4129836683470c7c1b34069827601a424240ff92a626642fb89a880d3014c09d8623280602c401681df04a21864107806901fe021c28281658b4646841d787eb001a3e3a07fd14d002a005c8d084af02ca118421c82010af206a49b640698276040c13785d30bbe4f0c83a8da70292) (ReplayFast.packedGroup 6 0xb4015803d039200d201ec00904760282018c0310af605dc01e8d1704ee3bdc8618f3d0cea49e479d403d806215ec0bb802d0aee345c13b8ef71e7a00f446140418cea349a01ec50d0a32040490c865b090a0dcc0be830107e61412018cd1700123cb401882b51b5623340718f13007a3cf48648e8c807b00b412580e31e26151408090390ade04fc0988267022611842018fc1221e3cd40578d3f023a00041038733146628b43268f3a8063002477b80550062430c7468f3d007a015c185403d80aa430c79e8e8d20323bdc01881010012051c46681591db62134387833304be407412b8000806f04040d540099bba004402581bb007a378400481651ba9002601e8de11bba012c0dd83df002200dc66280cb04b200246e980cd07f638dc1638d2b022e37a40278dc5051236f201bc101007a37840258ddd020e07846e681bb1b9200441158e371b7202646f48335006e15340d4403d9bba012c0dd8be1020208ac01e8dd5047e07246e9403d8202377402581bb07be2f8401e836b00da14bc7e38de92622003402082971a5636f403782931bcd012e6ee80f3010637840088be1020208ac0e883cb006a36e4662823b029e373402d8dbd0502012c9ca825d07ba46843df83b51bce0bf46f48deb0c12098202dc101006a37746dc80f3079608ec03a8dd30022031c9ca805b24ea07f49668d2b1fc206cc0fa405b9bba03cc1e58cc50766375402d80751ba600c48698708818f03cc6ee83cb198a020c6f082190136040401a8db9029e373411d83b31baa01d46e98bdf04be0a140638deb0e021c2433a9053203e2314832936907aa135421f8fa5088643f2079c0331bb9032e6ee80110b31020e6ee8011079210aa03ac3bf1bb9019e8338f8e807b33141d982771ba600f407f8271047636e201ec3b3005609dc6e9401581e2072c0f18069001e024400b820127860fc40798461005200540ae8f470692032a014ce3f02ae084a00ac665039603c400a816b023201a40f184750876080401e93c328aa0ffc105924b0446019c6bd8f431bc200a40bf85af12a1019e307819c80533bec7a28de11d2214e4014404783920b4a00cc04700d2166402f80090a2e21840ef401584ce072c0808075005a07cc00c829d03ba00540238067006a01a402f8e3727e200ec017859d0bce09a40c58a4a803306840168267039607cc080807501621ae41aa82bd010e020c07c801883e711ac18f4015805a04ec03a826703960a740ee804700ce07cc00a806883e70a742158f59027601d402f8165035a077e0ef811683bb07cc14e41c987fa09f4137830d0605069e6ce823f1b5d05be031816d927a24e406788f481f7301487c80fa82630294098809a82cf19b41f481a5028232f2047c011011e443c205914504224ae2047c011078a023a0b1cf5927c1023e2c28589011d055610c809682470a940b690ae820f06ec04b408f8332023c27a85bf0b2503ae133807308de059c2ba40c78a661fc2057c2fd06020d8a053c19905dd029605280110202072c05382ef00fe1212053c0a5191a029c18e82b3014a004414e81cb05de026c8d6811b0ffe191c37d89d3286a0a1c55a40a7814a004414e81cb153e0bbc04d81cd1689029606380a5041a029c05780eb13ce23c40e68b2f01a22a7a075c64f05fe0db2057c101020e294a053c1011286029404d80a7032648744ae40a5841e040405380af014a29945b4933d03b9029605780a7041e0404075809b014a041e4788a5e81d704a41969319014e0bec08080eb05762b9401a8283149503ae04d80af815e031e10789ee815f029c18e820f02020bec4f38fb31bca031c15582b30fce02bc90e8876818f0bec18e8fb31bca0acc813921d141902be51d8b23103e2c7a053c20d13810296159933d03920bec55a4067839600ac0a5809d0ba605d40b1826a808f004408c4033802210aa00ac381063d00460528101069a005403a80250396041c00880c70ba605d40fb90a1008e079c033882a80230294080834d002a02ec0e58129020e00449a784850a9a00cc2334011814a040400a8129020e00442a6818d015e4eac1748109002a0094080834d00ea1e4c31292c88023072c00890b8814b04041a68015039604a407590f10aa6031c02284850176072c431815480eb09e401f815728aa43c2019c129014e089419692c6802b00540e8823d024600cc0228075206e02941af801280eb048c080823d0066011405d81d1045609740b78107040900ce00a8101069a1214091810703a207dc11580bb047a0a7c13e8fe105be0c349ca865f01b200cc079825d0872012c03a861b047101d611c861f0aaa069a019c015047a040413e830d272a036416f8123020e07e200ac1d10176048c1a68101002e002c00a8071114e12147c7829708be0e344608032802b093c1728015020e01d425487bf07ba468428b80338016005c0e8822b01620d340808f8f006618b203ac1d101760d34080848508ce01d2172c00b03a208ac05d823d0246041c08082e503ee097418688be85cb048c083822586560892170c071046d08f60e8823d0246041c2e9817503ee4284949423da7aa003409181070456074417282e108c608f2170c2e127aa0f9c09142e582020d3424242e1a7aa00340918101069a12140e8822b020e118411ec0f307ba1efc2d4832b0479)))) (q (q (ReplayFast.packedGroup 6 0x18cc0128087001e00240088267001a00042c7802100fe18cc01280870936009c7c7817301ad009e013817301dd009e0448027024e028c949825a804b099c3d2905b08e2079c01e828110990086094849b20ce4f547c78cf726e10026133809b0252008402f800d004209441158039035a403c25285dd06e20aac133812900121dcc14c82b9214a027417a82e30472002c9258024801300340108251045600e40d6900f0012099c04d8129007600bc2f5403b84ce026c0888f39025204642f3895c8073099c04d8f590f4e228433986b0804308ac128800d04ce026c094933313a60434978921920ce403c88b8fab0cda03e479b400d8042099c085809b001a0ae40ca400d8042126c1338129015a42e425282cb214a174c00681bb080e4d8c1e283c703cd00be01182cc804b197c133809b0252070c71a8267013604a4095402184a20082011d3e3128a04844a64021804206ec24d84a5080e0f1431a849b094a06ec20383c503820462010c22b00420004165807d282a1ae47134021806a0ae41288267013604a48db80090cbe04440738f3a803b099c028400d84ce04a4433400b823204a406e80df0b3a033c13a8d648003012c156804b002204040e580250002002c04b8021003a07c400981c50c6e03c401180c308d6003417382eb00ae0e342e185970751008e02580010016040404b8021003a07c431b803b002200e2006c2670186117c2ba82eb00190086186831502020044165835b0cbe034c76b401d8002072c766800b004a012c078827d2126007415390c308d63eaa00ec00b000206040808097006a004401f8020801b4054257400b8096002c00e800d0432401482d9200803b0034005804b020201cc1c58389036e0cac124821a801b002c00081cb00960cac006838903ee056a006c10105960c34025800b0002009410c832b003a008a005c00100960404017804100160154165830d1bfe016c18680110bca072c070800d0ede012402c812480b7040402a82cb061a00bc02580410396002c6ff802521260d7c00885e524461dbc092819700b31624043401d83961dcc0568139215a08cc00e817b03e202fa02ac2190082002c012810100aa012c01780110bca086413291170652049402c830d0e1a4b5a02cc02f0096086400885e5065201040058001002642bc01281cb009604043b98139215a0d4498240559006086a020c32b0095002e02582190002010401780110bca072c080800b0436092416581f7061a075a005c001005e002c0248219013600440328617236e0412024c011025901060258001039607dc11a402f841e086400080250396012c0088101008200bc05690b90092004c4334049839607dc1868103051a22fc856928304420192020c0010096072c0fb801102020b2c03e830d17da170a017c04b06560404017931b06b500be0808001006a0094002809b1b6a044402040018202016c0aa805b0432012c02d8267004a072c008802d005e000400a80eb08c60154200912f0bf218c2017c04b005a0404012800500b6099c0e58011066e06d4017845f080605e2002c9350102253a000c04900b6012c40980110c4618740d88005011e019c00080590406018a033c14b03fd012602d866f0022016c13385110a32165c024804b005a10e40e584af004a11d40b083e680bf253c49a896f0bee25fa02dc2d90171015e02582ab215d012e012804a809f3bfc052404b822a0294080804b129e25bc0c981ef02dd012e025804f01ba02940808d4f019e0b3c4a7404f841e380a025c16327c209fc052894f01ba00440808035059e3542021c0c9133101064af896711e2255a01fc07d007100ee03e80128063268412189c2805f0b7c17181af06a1009e0458089004d00ae1ea841a80470cac802815b05da22a200bc14300110056080802b0076010400a8017001238ac01190f128aa04a404a40238516008a00bc01105910056020803b005e00ac004813b008600c400a813b0022005c1b5806d262200fc7158dfd1c0637cc71985591a5900fe09e8daf1b2e36cc3068118802f05ac09e81a71b45005604b8011007e4474297801701e2099c08482c3050a080400a80bd0855010e09d8041007600bc0158009008600fc29780db028a05aa021c009008605040a28d8a8087090470540418056040404b81e1007600440a8403b844e03c2017c101221e00ac0178043012e0934a2a803b03c2012c02087ad014e066a025c02b00863e2404840418082394c6d18e811ada3c8478b804b1d5101060208d791b563a3479d80011d6a012e0c48e5c80833d146bd8e911cc636bc75b927d0ad6457a01dc02b012e443c82181e4806304040ed8096805f00ac02180ed06e900ae01881d100961434017802b0afe05d2017c031020200bc0e8822b005a002401d8069063e013c038909327aa019a01dc031020200bc008811902ca38dc01d85e7128500be025850d0a3200c40088009007a010402b8165027e38dc1ca82470076050c68181711a1633b4926912d08ae067c0ac8ce3005e03ec387853d0c720a8a020c031007a012c2868519001215ec02d806902e215dc89680411a51012e01881d100220404016805f009601a4215838f20220a5c00b800b07e23e3a02dc27702860ac202bc2d51a35013e0088119031e38ac011c0231af5012e018822b0202) (ReplayFast.packedGroup 6 0x144fb40198016000400d803505660464154805c800b006c002401189161172002c00b003e000401a82b300ba12e408c8331001e00a44b38011000a026c8d688db129e1fe440089550ef61d240a684a700c5001619880050432002c8fb80f51fc202ac00080350566046402e8085031e0a3c0c280770e821f5c253841500c6255415c833880230acc012809b129e002c000805d0232257490185e700c60064343800b0372000402e84b90232004415c822912a60c4c01180f5067e191c39f87411ed61dec99b4025801604647ad88db038e253c189802512a900a6000803503260b14000803503260cc400f800f056600bc323802d005200dc00581930566046426f860123a2199401c899705ee03e47db403985660cc415c8039045203d48b886208073002c000805d0232018c92585b923c23a8201bc00b023218044b54029800200d400f802f005a0c5434381cb00520814000803503260acc19880130a3a0b2c44c4029800200a401a402d83260acc4bf802d04c6197a017c00b000200d40c9801f05660cc401786b912fe00b4131888a805f00044e988b10432014a016c00b03260cc408c860104a500a60c982b3000200a400193e3116900a60c982b30d0e0044009851d1169009e004832d031a487408581c70135007e00f807b00c5007e0058001006a0acc08c824505f23e142fe401992ba255417b87c68003002400580010662066400c921d01e206ec0f181d90d710066005801f003204640c780010202009c4a1808d1eb2087a013c00b003e137c00c8119031e0004198800f0566064c3008f5900c6091417c86a3013e4e1c3f08fb705ba267a00fc00b003204640c78001020224cc4ae82b3018a01ac0318313002602f47f3894e8033086404d810100023d6400f800b05f204641228331003225144a1873b1f0a071c0b6893b209a009608581bc8033002c17c8119048a074a000c00b0232000400c809b020224f44e181cd12ae057c08581ed1381006610c800900160094080802d01620054235804723ea00a400c4025801600240008101127a06640f1921d0d72255c00581190002063c4e189c10bce3de43fd87fd0d921f3c20a8611135616ac12a822d0c8e1a1433e82ab2096199410485612816010c1e983448003002401281bb000200dc04d82bf23960aac15b9075023e06844aa895f10e6259a012c0f10003002c10c8325004a07ac058875300023f7415b8148804b086400a812f026e2022011c30d207500461958010804305f411740018002166200ec0bb0535005e005821c80230c343d182b904aa1dbc0df8216801f0c8c18e8956801b059c00681a4800f0274003827c8017000416b8017003a255c080893d0016003c00889c30c9a12ec0e6809b043200844d5865f01ee03f41cc839d0346369a010c00105ae005c00e895700421f9c7b592a30cca1584027899880430c3413e8001057209540df82d70202003c00b801d127a255c0e6809b0c9a4d0418880630b5602cc0dc821725364c6a00ec101001e000416b8017003a026c47882910bee251200ec101001e005c00e894512664a343f38f6b25463dec33285e300420b4449c4021801e040400889450976193401a85e10432005c000800b0ac208dc900865f12760aac7b980d9068e0b84136401d843200b4005800f00020b5c00b831d05f60acc00e819312be1d7432684bb197a2b843f387ed0cca3dac377877d0d921a14010802327ee158409980f7074a09dc0a9402383963d642e9805d01ea0de2010c0090396042c09e844f089a0214218849300ba12bc23a86ab1eb205842f18fab27ed00760078017063a0bec19d8fb30e7e257c7b7887b24c2268406480a4802f002c00082d7243a026c0808017127a03440494017863a002c90e809b01a203c483a866700fd003e005800105ae272c007896701a248744dd80d50135003e00580110202253400082d713960acc303819313ee043c4dd82b91c0d003607a82f50139002e004801102fa083c0f1400980120c1c19282510695002613380b504ce026c006800b059a002401a81ef05b2008a004c01d001a0084191800904ce026c00b92990df61ffc007401d801a00bc00e400f899608dc97c800e803b002c00682670136007400b917f0ffe1bec0c3810b04a201fc00a401d84ce0092005c00b007600e400e8021001a0c8c00484cb25461ffc37d81830216009a01dc00d04ce026c08c801702fe250c0f6894480730034017c267013604a406780172679002e006801d2616008400683230012099c04d92bb030e005c085800b004f099c09140218042099c094877300120a92012c00d0646026c18292608043099c094877327aa037400482650656008485785c526360ca42b78025274e073c0f4935704f900960948665018200340028f32804304a406e82670656092200bc1930599003e195826702520a94150877322ad0036133809b02520b34499831d0566046c323800d04a2274a006d1ad10f21fe2004c267090a0024006820f26661b745da400d801a002400880010b1e008400780b7042a00042c78011002e0eec0f34017816e126c2e9904501ea02a41558267013604a403c825101120d7c009907503f6360a007c251001200447138009002201fc006849b001e05a467b814b1a2e42e400b400f801200042c7801100fe)) (q (ReplayFast.packedGroup 4 0x270a002c00b0002017408c80031382179c26d800f0ffa1b2c884802b00c21fec36487f90ef6040401a800d000a26ac41280110b6616b44e182db082a10d41c2857d0eb50046000805d0006270400787f90ece00444e591bf2375003e0058009000a026c08c8fcf062e486c007401180160024001800d1356270426d81190bce001404d800100ba16d425e82ff27b622ec4cc8957026a1532006c00b00062704000805d0232270c25c800d139616d4186827d015608c43b2876b1ed61fbc67d8fce801b002c00189c3138204642f3800501360c3c10c800b0002017408c8033031e02140108eed1c6e3bc2002c003000a272c0008101006a19b402e8fe1062a02ac0068191055e255c088917f023e1fe43fd86470ece3fbca1485ab138200448dd400d800600040808035138607340688956800b000c0008101006a00344e140038006001400f831d0031001600580010232017434680050026018c90189e68027002c34680050d0e000400d80350566046403d895f0326180400989a08007002c08c8331048a018c001868d0d0e001400980308007002c08c824500c60004198805d003e1ae42da80030c9a005c0058001003600d408c8331048a018c00186b90486064c00e8013004e254a001c00b00020464018800312ed004e3868012803f) (q (ReplayFast.packedGroup 2 0x41d434787ed0d92086404d845b01c90026001800703d600140008101006a27dc0d08967039a0752003cc8d0005001600480010006001401982be800b0014058800b0232063c0018101058209ec3c780450cbe41d40268f2902ca09ca002c0030202005416083070f1e03a400340038002000c02e80050972) (ReplayFast.packedGroup 1 0x16000402e8119001216d4001800703d60a540028101006a0684160878f01ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33173 : (runProg 6 (evenMask 217) (s33173,get4 s33173 0) p33173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h20 h40 h44 h60 h63 h64 h72 h78 h80 h83 h88 h91 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,(R (R Z4896 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1967,Z6364,Z1967,Z1967⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7431 u80 80) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4224 u103 103),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1347,(R Z5215 u106 106),Z1347,Z1347⟩,⟨(R u108 (R Z2290 u106 106) 108),Z6664,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R (R Z7604 u64 64) u83 83),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u78 Z491 78),Z4599,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1509 29),(R Z5492 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),Z6843,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3488,(R Z7762 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z746,(R (R Z4799 u8 8) u72 72),Z746,Z746⟩,⟨Z1783,Z5989,Z1783,Z1783⟩,⟨(R u60 Z2645 60),(R Z7169 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3999 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R Z4948 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2003,(R Z6432 u83 83),Z2003,Z2003⟩,⟨Z2874,(R (R Z7463 u40 40) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z221 65),(R Z4308 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u91 (R Z1408 u83 83) 91),(R Z5261 u106 106),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨(R u109 Z2316 109),Z6731,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,(R (R Z7642 u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z544 91),(R Z4667 u106 106),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5561 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),(R Z6877 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,(R Z7795 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,⟨(R u113 Z2708 113),Z7260,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1205,Z4974,Z1205,Z1205⟩,⟨Z2145,Z6500,Z2145,Z2145⟩,⟨(R u113 Z2928 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4382,Z300,Z300⟩,⟨(R u91 Z1447 91),(R Z5330 u20 20),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2358 109),Z6774,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,(R (R Z7686 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z568,(R (R Z4742 u8 8) u72 72),Z568,Z568⟩,⟨(R Z1632 u64 64),(R Z5717 u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2549 113),Z7022,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,Z7835,Z3615,Z3615⟩⟩,⟨⟨Z924,(R (R (R Z4851 u8 8) u72 72) u103 103),Z924,Z924⟩,⟨Z1856,Z6200,Z1856,Z1856⟩,⟨Z2764,(R (R Z7324 u40 40) u83 83),Z2764,Z2764⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4080,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1309,(R Z5030 u103 103),Z1309,Z1309⟩,⟨(R u108 Z2218 108),(R Z6568 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7552,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4463,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1485 93),(R Z5378 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z6803,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3382,(R Z7726 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4778 u8 8) u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1712,(R Z5797 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R (R Z7106 u64 64) u83 83),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3653⟩,⟨⟨Z1035,(R (R Z4871 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1930,(R Z6292 u64 64),Z1930,Z1930⟩,⟨Z2786,(R Z7387 u64 64),Z2786,Z2786⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3982 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,Z4926,Z1116,Z1116⟩,⟨Z1972,Z6380,Z1972,Z1972⟩,⟨Z2841,(R Z7441 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z177,Z4232,Z177,Z177⟩,⟨Z1353,Z5226,Z1353,Z1353⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),Z6676,(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7609 u40 40) u83 83),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z509 u106 106),Z4608,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1530 93),(R Z5535 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2497 49),Z6853,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3495,(R Z7770 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4804 u8 8) u72 72),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1800,(R Z6000 u40 40),Z1800,Z1800⟩,⟨Z2666,(R Z7197 u80 80),Z2666,Z2666⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R (R Z4007 u8 8) u72 72),Z35,Z35⟩,⟨Z1158,Z4957,Z1158,Z1158⟩,⟨Z2073,(R (R Z6448 u64 64) u83 83),Z2073,Z2073⟩,⟨Z2883,(R Z7474 u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z244 u77 77),Z4330,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u91 (R Z1412 u83 83) 91),Z5268,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u109 Z2322 109),Z6745,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7659 u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4688,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1582 93),Z5577,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z6883 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3546,(R Z7805 u40 40),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4824 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6096,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2726 113),(R Z7270 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4030 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1223 u20 20),Z4981,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2157 u44 44),Z6520,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2950 60),(R Z7530 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z320,(R Z4392 u103 103),Z320,Z320⟩,⟨Z1456,(R Z5341 u20 20),Z1456,Z1456⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6780 u80 80) u83 83),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3333,(R Z7696 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z576,(R (R Z4746 u8 8) u72 72),Z576,Z576⟩,⟨(R Z1655 u80 80),(R Z5732 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),Z7063,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,Z7844,Z3619,Z3619⟩⟩,⟨⟨Z931,(R (R Z4855 u8 8) u72 72),Z931,Z931⟩,⟨(R u108 Z1861 108),Z6220,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2773,(R (R Z7342 u64 64) u88 88),Z2773,Z2773⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,(R Z5040 u106 106),Z1323,Z1323⟩,⟨(R u108 Z2223 108),Z6588,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u60 Z3002 60),(R Z7563 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4532,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),(R (R Z5399 u20 20) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z6813 u83 83),Z2435,Z2435⟩,⟨Z3422,Z7736,Z3422,Z3422⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4784 u8 8) u20 20) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1732,(R Z5826 u103 103),Z1732,Z1732⟩,⟨(R u49 Z2590 49),(R Z7120 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3674⟩,⟨⟨(R Z1039 u83 83),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R Z1948 u40 40),(R Z6313 u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2796 63),(R Z7394 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3988 u8 8) u20 20) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z4931,Z1127,Z1127⟩,⟨Z1976,Z6396,Z1976,Z1976⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7447 u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z189 u72 72),Z4248,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1357,Z5231,Z1357,Z1357⟩,⟨(R u45 Z2301 45),(R Z6688 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7622 u64 64) u83 83),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R Z4627 u103 103),Z519,Z519⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5546,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2508 113),(R Z6859 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,(R Z7774 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4808 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1813 u103 103),Z6020,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2675 u124 124),(R (R Z7219 u40 40) u83 83),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4012 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,Z4962,Z1190,Z1190⟩,⟨Z2083,(R (R Z6464 u40 40) u88 88),Z2083,Z2083⟩,⟨(R Z2890 u88 88),(R (R Z7482 u64 64) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4340 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u60 Z1429 60),Z5283,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,Z6755,Z2329,Z2329⟩,⟨Z3305,(R (R Z7664 u40 40) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z555 91),Z4716,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1606,(R Z5601 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z6951 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3566,(R Z7809 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4830 u8 8) u72 72) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1848,(R Z6140 u40 40),Z1848,Z1848⟩,⟨Z2742,Z7285,Z2742,Z2742⟩,Z3774⟩⟩,⟨⟨⟨Z87,(R (R Z4035 u8 8) u72 72),Z87,Z87⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨(R Z2162 u44 44),Z6533,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2961 60),Z7536,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z325 u8 8),Z4432,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1470 29),(R Z5350 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6787 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3352,(R Z7706 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4769 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5753 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7074 u40 40) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,(R Z7848 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R (R Z4861 u8 8) u72 72) u106 106),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1867,(R Z6248 u88 88),Z1867,Z1867⟩,⟨Z2777,Z7357,Z2777,Z2777⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1333,Z5049,Z1333,Z1333⟩,⟨Z2233,(R Z6608 u40 40),Z2233,Z2233⟩,⟨(R u91 Z3045 91),(R (R Z7580 u40 40) u83 83),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u65 Z447 65),Z4556,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1497 93),(R Z5423 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z6821 u40 40) u88 88),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3437,(R Z7744 u40 40),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4789 u8 8) u20 20) u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1751,Z5942,Z1751,Z1751⟩,⟨(R u113 Z2604 113),(R Z7147 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3682⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1954,(R Z6336 u80 80),Z1954,Z1954⟩,⟨(R u63 Z2804 63),(R Z7408 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3994 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),(R Z4941 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,(R Z6412 u83 83),Z1996,Z1996⟩,⟨Z2868,(R Z7455 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z193 u72 72),(R Z4274 u20 20),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1392 91),Z5245,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6704,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3195,(R (R Z7629 u64 64) u83 83),Z3195,Z3195⟩⟩,⟨⟨Z539,(R Z4651 u106 106),Z539,Z539⟩,⟨(R u29 Z1555 29),(R Z5552 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6869,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z7788,Z3528,Z3528⟩⟩,⟨⟨Z796,(R (R Z4815 u8 8) u72 72),Z796,Z796⟩,⟨Z1818,(R Z6052 u83 83),Z1818,Z1818⟩,⟨(R Z2679 u124 124),(R Z7247 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),Z4970,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6484 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z7496 u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z291 78),Z4362,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u91 Z1441 91),(R Z5296 u106 106),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2334 45),(R Z6763 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7680 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R (R Z4737 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1628 u64 64),(R Z5617 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2530 49),(R Z7010 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R (R Z7814 u40 40) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z920,(R (R Z4834 u8 8) u72 72),Z920,Z920⟩,⟨(R u108 Z1852 108),Z6180,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2750,(R (R Z7306 u64 64) u80 80),Z2750,Z2750⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4044 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),(R Z5021 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u44 44),Z6552,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2990,(R Z7542 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4447,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),(R Z5371 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z6797,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,(R Z7710 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z594,(R (R Z4774 u8 8) u72 72),Z594,Z594⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5772 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7087 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3644⟩,⟨⟨(R Z962 u27 27),(R (R Z4866 u8 8) u72 72),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u109 Z1905 109),Z6276,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2782,(R Z7373 u40 40),Z2782,Z2782⟩,Z3860⟩⟩,⟨⟨⟨Z150,Z4203,Z150,Z150⟩,⟨Z1342,Z5208,Z1342,Z1342⟩,⟨(R u108 Z2275 108),(R Z6624 u40 40),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u60 Z3061 60),(R (R Z7596 u64 64) u83 83),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z483,Z4576,Z483,Z483⟩,⟨(R u29 Z1502 29),Z5434,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2467 108),(R Z6831 u40 40),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3464,Z7754,Z3464,Z3464⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R Z4793 u8 8) u20 20) u72 72),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1762 u106 106),Z5976,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2626 u83 83),(R (R Z7151 u40 40) u64 64),(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3707⟩,⟨⟨(R u93 Z1083 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1961,(R (R Z6348 u64 64) u80 80),Z1961,Z1961⟩,⟨Z2820,(R (R Z7418 u80 80) u83 83),Z2820,Z2820⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3974 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1108,(R (R Z4899 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1968,Z6368,Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R (R Z7433 u64 64) u80 80) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4227 u106 106),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1348,Z5220,Z1348,Z1348⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),Z6668,(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7606 u40 40) u83 83),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4603,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 Z1527 93),Z5512,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R Z6847 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R Z7765 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z747,(R (R Z4800 u8 8) u72 72),Z747,Z747⟩,⟨Z1788,Z5992,Z1788,Z1788⟩,⟨(R Z2651 u20 20),(R Z7171 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4000 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z4950 u20 20),Z1148,Z1148⟩,⟨Z2067,(R Z6436 u83 83),Z2067,Z2067⟩,⟨Z2877,(R (R Z7464 u40 40) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z226 65),Z4313,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 Z1409 91),Z5262,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2318 109),Z6734,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R (R Z7644 u40 40) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z545,(R Z4668 u106 106),Z545,Z545⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5564 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),Z6878,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3542,(R Z7796 u64 64),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4820 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6084,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2713 113),(R Z7264 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4026 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,Z4975,Z1210,Z1210⟩,⟨Z2153,(R Z6504 u40 40),Z2153,Z2153⟩,⟨(R u113 Z2933 113),(R Z7514 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z314,Z4384,Z314,Z314⟩,⟨Z1450,(R Z5335 u20 20),Z1450,Z1450⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6776,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3325,Z7688,Z3325,Z3325⟩⟩,⟨⟨Z570,(R (R (R Z4743 u8 8) u72 72) u103 103),Z570,Z570⟩,⟨Z1639,(R Z5718 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2550 113),Z7029,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3616,(R Z7836 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z926,(R (R (R Z4852 u8 8) u72 72) u106 106),Z926,Z926⟩,⟨Z1857,(R Z6204 u40 40),Z1857,Z1857⟩,⟨Z2769,(R Z7327 u83 83),Z2769,Z2769⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1316,(R Z5032 u103 103),Z1316,Z1316⟩,⟨(R u108 Z2219 108),(R Z6572 u40 40),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7556 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z406,Z4464,Z406,Z406⟩,⟨(R u93 Z1486 93),(R Z5380 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R Z6805 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,(R Z7729 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z605,(R (R Z4779 u8 8) u72 72),Z605,Z605⟩,⟨Z1723,(R Z5800 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2587 49),(R (R Z7110 u40 40) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3656⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R (R Z4872 u8 8) u72 72),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1943,(R (R Z6300 u80 80) u83 83),Z1943,Z1943⟩,⟨Z2787,Z7389,Z2787,Z2787⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3983 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1117,Z4928,Z1117,Z1117⟩,⟨Z1973,Z6384,Z1973,Z1973⟩,⟨Z2844,(R (R Z7443 u64 64) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z183,Z4239,Z183,Z183⟩,⟨Z1354,(R Z5227 u103 103),Z1354,Z1354⟩,⟨(R u45 Z2297 45),Z6680,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7610 u40 40) u83 83),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨(R u93 Z1531 93),Z5538,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6855 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,(R Z7771 u40 40),Z3496,Z3496⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R Z4805 u8 8) u72 72) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1801,Z6008,Z1801,Z1801⟩,⟨Z2667,(R (R Z7201 u64 64) u80 80),Z2667,Z2667⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4008 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z4958 u103 103),Z1167,Z1167⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6452 u88 88),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2887,(R (R Z7478 u64 64) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1413,(R Z5269 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6750,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7661 u40 40) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4703,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5582,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2522,(R Z6931 u64 64),Z2522,Z2522⟩,⟨Z3547,(R Z7806 u40 40),Z3547,Z3547⟩⟩,⟨⟨Z883,(R (R Z4827 u8 8) u72 72),Z883,Z883⟩,⟨Z1845,(R Z6100 u64 64),Z1845,Z1845⟩,⟨Z2734,(R (R Z7271 u40 40) u64 64),Z2734,Z2734⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4031 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4983 u103 103),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2158 u44 44),Z6524,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2952,(R Z7531 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R Z321 u8 8),(R Z4395 u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1465 u124 124),(R Z5342 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2382,(R Z6783 u80 80),Z2382,Z2382⟩,⟨Z3335,(R Z7697 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z577,(R (R Z4747 u8 8) u72 72),Z577,Z577⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5734 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z7068 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,(R Z7845 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z932,(R (R Z4857 u8 8) u72 72),Z932,Z932⟩,⟨(R u108 Z1862 108),Z6224,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2774,(R Z7345 u40 40),Z2774,Z2774⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,Z5043,Z1327,Z1327⟩,⟨(R u108 Z2224 108),Z6592,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7565 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4546,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),(R (R Z5401 u20 20) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6815 u83 83),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3424,(R Z7740 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4785 u8 8) u20 20) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1735,(R Z5828 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z7132,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3675⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R (R Z4878 u8 8) u72 72) u103 103),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1949,(R Z6316 u80 80),Z1949,Z1949⟩,⟨Z2797,(R Z7396 u64 64),Z2797,Z2797⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3990 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,Z4933,Z1131,Z1131⟩,⟨Z1989,(R Z6400 u64 64),Z1989,Z1989⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7448 u80 80),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4254 u20 20),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨(R u45 Z2302 45),Z6692,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7624 u83 83),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z533 u27 27),(R Z4628 u103 103),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1535 93),Z5547,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z6860 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3503,(R (R Z7775 u40 40) u64 64),Z3503,Z3503⟩⟩,⟨⟨Z783,(R (R Z4809 u8 8) u72 72),Z783,Z783⟩,⟨(R Z1814 u103 103),Z6024,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2676 u124 124),(R Z7222 u83 83),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4014 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1195 u83 83) u88 88),Z4964,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u45 Z2084 45),(R Z6472 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2891 u88 88),(R (R Z7485 u64 64) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4343 u106 106),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u60 Z1432 60),(R Z5286 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2330 45),(R Z6756 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3306,(R (R Z7665 u40 40) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z556,(R (R Z4734 u8 8) u72 72),Z556,Z556⟩,⟨Z1611,Z5606,Z1611,Z1611⟩,⟨(R u49 Z2526 49),(R Z6971 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3570,(R Z7810 u40 40),Z3570,Z3570⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4831 u8 8) u72 72) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u108 Z1849 108),Z6148,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2746,(R Z7289 u64 64),Z2746,Z2746⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4036 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1278 u27 27),(R Z5004 u103 103),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨(R u60 Z2962 60),(R Z7538 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z340,(R Z4440 u103 103),Z340,Z340⟩,⟨(R u29 Z1471 29),(R Z5363 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R Z6788 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R Z7707 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4770 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5754 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7077 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R Z7850 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z4862 u8 8) u72 72),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1871,Z6252,Z1871,Z1871⟩,⟨Z2778,(R Z7361 u64 64),Z2778,Z2778⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1335,Z5052,Z1335,Z1335⟩,⟨Z2235,(R Z6612 u40 40),Z2235,Z2235⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7589 u40 40) u83 83),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4558 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5424 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R Z6828 u64 64) u88 88),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3460,(R Z7745 u40 40),Z3460,Z3460⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R (R Z4790 u8 8) u20 20) u72 72),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1759 u106 106),Z5956,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2612 113),(R Z7148 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3684⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R Z6340 u80 80),Z1956,Z1956⟩,⟨(R u63 Z2807 63),(R (R Z7410 u64 64) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3995 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1144 u88 88),(R Z4942 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1998 u40 40),(R Z6416 u83 83),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2869,(R Z7456 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z194,(R Z4280 u20 20),Z194,Z194⟩,⟨(R u91 Z1393 91),Z5258,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2313 109),(R Z6708 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3199,(R (R Z7635 u40 40) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z541 91),(R Z4655 u106 106),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1556 29),Z5555,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6873 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3530,Z7789,Z3530,Z3530⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R Z4816 u8 8) u72 72),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1821,(R Z6056 u88 88),Z1821,Z1821⟩,⟨(R Z2680 u124 124),(R Z7249 u40 40),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4971 u103 103),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u109 Z2122 109),(R Z6488 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),(R (R Z7500 u64 64) u83 83),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z292,Z4364,Z292,Z292⟩,⟨(R u91 Z1442 91),(R Z5313 u20 20),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2335 45),(R Z6766 u83 83),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7681 u64 64) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z565,(R (R Z4738 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1629 u64 64),(R Z5630 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2531 49),(R Z7011 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3596,(R (R Z7816 u40 40) u64 64),Z3596,Z3596⟩⟩,⟨⟨Z921,(R (R Z4836 u8 8) u72 72),Z921,Z921⟩,⟨(R u108 Z1853 108),(R Z6184 u83 83),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2754,(R Z7312 u40 40),Z2754,Z2754⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5023,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2211 u44 44),Z6556,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7543 u40 40),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4448,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),(R Z5373 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6798 u40 40),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3372,(R (R Z7711 u40 40) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4775 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5789 u103 103) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7091,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3649⟩,⟨⟨Z1029,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1029,Z1029⟩,⟨(R u109 Z1906 109),Z6280,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2783,(R Z7374 u40 40),Z2783,Z2783⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4204,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1343,Z5209,Z1343,Z1343⟩,⟨(R u108 Z2277 108),(R (R Z6628 u40 40) u64 64),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u60 Z3067 60),(R (R Z7597 u40 40) u83 83),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z484 u14 14),Z4584,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u29 Z1504 29),Z5464,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2472 108),Z6833,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3465,(R Z7758 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4794 u8 8) u20 20) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1763 u106 106),(R Z5980 u83 83),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R Z7162 u64 64),Z2628,Z2628⟩,Z3708⟩,⟨⟨Z1091,(R (R Z4890 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1962,(R Z6352 u83 83),Z1962,Z1962⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7419 u80 80) u83 83),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3975 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1111,Z4922,Z1111,Z1111⟩,⟨Z1969,(R Z6369 u40 40),Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7435 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z175,(R Z4228 u106 106),Z175,Z175⟩,⟨Z1349,Z5222,Z1349,Z1349⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),(R Z6672 u64 64),(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7607 u40 40) u83 83),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z497 78),Z4606,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u93 Z1528 93),Z5533,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),(R Z6848 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,(R Z7767 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z748,(R (R Z4802 u8 8) u72 72),Z748,Z748⟩,⟨Z1789,Z5993,Z1789,Z1789⟩,⟨Z2660,Z7183,Z2660,Z2660⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4005 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,Z4952,Z1154,Z1154⟩,⟨Z2068,(R Z6440 u83 83),Z2068,Z2068⟩,⟨Z2878,(R (R Z7465 u40 40) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z227 65),Z4315,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 (R Z1410 u83 83) 91),Z5264,(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u109 Z2319 109),(R Z6735 u83 83),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 Z3229 63),(R (R Z7651 u64 64) u88 88),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u91 Z546 91),Z4679,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5567 u106 106),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2518 113),(R Z6880 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3543,(R Z7803 u40 40),Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4821 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1842 u44 44),Z6088,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2714 113),(R Z7267 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4027 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1216,Z4977,Z1216,Z1216⟩,⟨Z2154,Z6512,Z2154,Z2154⟩,⟨(R u113 Z2934 113),Z7517,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z315,Z4386,Z315,Z315⟩,⟨Z1451,(R Z5336 u20 20),Z1451,Z1451⟩,⟨(R u109 Z2363 109),(R Z6778 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z7689 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z571,(R (R (R Z4744 u8 8) u72 72) u106 106),Z571,Z571⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5725 u103 103) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z7055 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,(R Z7841 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z927,(R (R Z4853 u8 8) u72 72),Z927,Z927⟩,⟨(R u108 Z1858 108),Z6212,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2771,(R (R Z7331 u64 64) u83 83),Z2771,Z2771⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4091 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,(R Z5034 u103 103),Z1321,Z1321⟩,⟨(R u108 Z2220 108),Z6580,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2999,Z7559,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4516,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),(R (R Z5383 u20 20) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R Z6809 u83 83),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3413,(R Z7731 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4780 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1729,(R (R Z5819 u103 103) u106 106),Z1729,Z1729⟩,⟨(R u49 Z2588 49),(R Z7114 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R (R Z4874 u8 8) u72 72),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R Z1945 u40 40),(R (R Z6304 u80 80) u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2792 63),Z7390,(R u63 Z2792 63),(R u63 Z2792 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3984 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,(R Z4929 u103 103),Z1119,Z1119⟩,⟨Z1974,Z6388,Z1974,Z1974⟩,⟨Z2847,(R Z7444 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z187,Z4246,Z187,Z187⟩,⟨Z1355,(R Z5228 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2298 45),Z6681,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,(R (R (R Z7611 u40 40) u64 64) u83 83),Z3158,Z3158⟩⟩,⟨⟨Z513,Z4615,Z513,Z513⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5540,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2506 113),(R Z6857 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R Z7772 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4806 u8 8) u72 72) u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1811,Z6012,Z1811,Z1811⟩,⟨Z2670,(R Z7207 u40 40),Z2670,Z2670⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1170,(R Z4959 u106 106),Z1170,Z1170⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6456 u88 88),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2888 u88 88),(R Z7480 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4334,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1425,(R Z5277 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2325 109),(R Z6751 u83 83),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7662 u40 40) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z551,Z4714,Z551,Z551⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5599,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2523 49),(R (R Z6945 u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3555,(R (R Z7807 u40 40) u64 64),Z3555,Z3555⟩⟩,⟨⟨Z902,(R (R Z4828 u8 8) u72 72),Z902,Z902⟩,⟨(R u108 Z1846 108),(R Z6120 u83 83),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2737,Z7278,Z2737,Z2737⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4032 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4984 u106 106),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2159 u44 44),Z6528,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2958 60),Z7534,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z323 u8 8),Z4414,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1468 29),(R (R Z5345 u20 20) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R Z6784 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩,⟨⟨Z579,(R (R Z4749 u8 8) u72 72),Z579,Z579⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5736 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z7069 u80 80) u83 83),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,Z7846,Z3632,Z3632⟩⟩,⟨⟨Z933,(R (R Z4859 u8 8) u72 72),Z933,Z933⟩,⟨Z1863,(R Z6232 u64 64),Z1863,Z1863⟩,⟨Z2775,(R Z7352 u64 64),Z2775,Z2775⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,Z5045,Z1329,Z1329⟩,⟨(R u108 Z2225 108),Z6596,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7570 u40 40) u83 83) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4547,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),Z5420,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z6817 u64 64) u83 83),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3427,(R Z7742 u40 40),Z3427,Z3427⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4786 u8 8) u20 20) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R Z5845 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z7144 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3677⟩,⟨⟨(R Z1041 u88 88),(R (R (R Z4879 u8 8) u72 72) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1951,(R (R Z6320 u40 40) u80 80),Z1951,Z1951⟩,⟨(R u63 Z2801 63),(R Z7397 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3991 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z4935,Z1140,Z1140⟩,⟨Z1993,(R (R Z6404 u83 83) u88 88),Z1993,Z1993⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7452 u64 64) u80 80),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z191,(R Z4256 u20 20),Z191,Z191⟩,⟨Z1359,Z5236,Z1359,Z1359⟩,⟨(R u45 Z2303 45),Z6696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7625 u83 83),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z534,(R Z4643 u103 103),Z534,Z534⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5549,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2510 113),(R Z6861 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,Z7782,Z3505,Z3505⟩⟩,⟨⟨Z784,(R (R Z4811 u8 8) u72 72),Z784,Z784⟩,⟨Z1815,(R Z6028 u64 64),Z1815,Z1815⟩,⟨Z2677,(R Z7227 u88 88),Z2677,Z2677⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4015 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1196 u83 83) u88 88),Z4968,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u45 Z2089 45),(R Z6476 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2892 u88 88),(R (R Z7487 u64 64) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z282 78),Z4354,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z5290 u103 103),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u45 Z2331 45),Z6759,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3310,(R (R (R Z7666 u40 40) u64 64) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4735 u8 8) u20 20) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1623,(R Z5610 u106 106),Z1623,Z1623⟩,⟨(R u49 Z2528 49),(R (R Z6974 u40 40) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3581,(R (R Z7811 u40 40) u64 64),Z3581,Z3581⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4832 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1850,Z6156,Z1850,Z1850⟩,⟨Z2748,(R Z7296 u80 80),Z2748,Z2748⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4042 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5008,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2203,(R Z6540 u40 40),Z2203,Z2203⟩,⟨Z2965,(R Z7540 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z343,(R Z4443 u106 106),Z343,Z343⟩,⟨(R u29 Z1473 29),(R Z5364 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3355,(R Z7708 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4771 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5759,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z7078 u80 80),Z2574,Z2574⟩,Z3641⟩,⟨⟨(R Z959 u20 20),(R (R Z4863 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1873 45),Z6260,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2780,(R Z7369 u64 64),Z2780,Z2780⟩,Z3858⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4195,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1336,(R Z5197 u20 20),Z1336,Z1336⟩,⟨Z2241,(R Z6616 u40 40),Z2241,Z2241⟩,⟨(R u60 Z3054 60),(R Z7592 u83 83),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z459,(R Z4564 u106 106),Z459,Z459⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z6829,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3462,(R Z7746 u40 40),Z3462,Z3462⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R Z1760 u106 106),Z5960,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2613 113),(R Z7149 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3686⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,(R Z6344 u80 80),Z1957,Z1957⟩,⟨Z2810,(R (R (R Z7411 u80 80) u83 83) u88 88),Z2810,Z2810⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3996 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),(R (R Z4944 u20 20) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1999 u40 40),(R (R Z6420 u40 40) u83 83),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2871,(R (R Z7460 u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4287 u20 20) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1396 91),Z5259,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2314 109),(R Z6712 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z7638 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z542,(R Z4659 u106 106),Z542,Z542⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5557,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),Z6875,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3531,(R Z7790 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4817 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z6068,Z1822,Z1822⟩,⟨Z2681,(R Z7256 u64 64),Z2681,Z2681⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1200 u83 83),(R Z4972 u106 106),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R Z2133 u106 106),(R (R Z6492 u64 64) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),(R Z7501 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4372,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u91 Z1444 91),(R Z5314 u20 20),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2337 45),Z6770,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7682 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z566,(R (R Z4740 u8 8) u72 72),Z566,Z566⟩,⟨(R Z1630 u64 64),(R Z5633 u106 106),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2532 49),(R Z7012 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R Z7817 u40 40) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z922,(R (R Z4849 u8 8) u72 72),Z922,Z922⟩,⟨Z1854,(R Z6188 u88 88),Z1854,Z1854⟩,⟨Z2757,(R Z7319 u64 64),Z2757,Z2757⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4065,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5024,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2212 u44 44),Z6560,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2994 u124 124),(R Z7544 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4451,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5375 u20 20) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2397 45),Z6801,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3373,(R Z7722 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R (R Z4776 u8 8) u72 72) u103 103),Z599,Z599⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5792 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7099 u40 40) u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3651⟩,⟨⟨Z1030,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1030,Z1030⟩,⟨(R Z1920 u103 103),Z6284,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2784,(R (R Z7376 u40 40) u64 64),Z2784,Z2784⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4212,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1344,Z5211,Z1344,Z1344⟩,⟨(R u108 Z2286 108),Z6656,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7600 u83 83),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4591 u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 Z1505 29),Z5471,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2473 108),(R Z6838 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3467,Z7760,Z3467,Z3467⟩⟩,⟨⟨Z724,(R (R (R Z4795 u8 8) u20 20) u72 72),Z724,Z724⟩,⟨Z1765,(R Z5984 u88 88),Z1765,Z1765⟩,⟨(R u60 Z2633 60),Z7165,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3710⟩,⟨⟨Z1095,(R (R Z4892 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1963,(R Z6356 u88 88),Z1963,Z1963⟩,⟨(R Z2835 u127 127),(R (R (R Z7422 u64 64) u80 80) u83 83),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3976 u8 8) u72 72),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,Z4923,Z1114,Z1114⟩,⟨Z1971,(R Z6372 u40 40),Z1971,Z1971⟩,⟨Z2840,(R (R Z7436 u40 40) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z176,Z4231,Z176,Z176⟩,⟨Z1350,Z5224,Z1350,Z1350⟩,⟨(R (R u108 Z2293 108) u124 124),Z6673,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7608 u40 40) u83 83),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u78 Z502 78),Z4607,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5534 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2495 49),Z6851,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3493,(R Z7768 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z750,(R (R Z4803 u8 8) u72 72),Z750,Z750⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨Z2661,(R Z7187 u64 64),Z2661,Z2661⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,Z4955,Z1155,Z1155⟩,⟨Z2070,(R Z6444 u83 83),Z2070,Z2070⟩,⟨Z2880,(R (R (R Z7467 u40 40) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z233 65),Z4318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u91 (R Z1411 u83 83) 91),Z5266,(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨(R u109 Z2320 109),Z6743,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7652 u40 40) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,Z4687,Z547,Z547⟩,⟨(R u93 Z1581 93),(R Z5570 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z6882 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3545,(R Z7804 u40 40),Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4822 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6092,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2719 113),(R Z7269 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4028 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4980,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2156,Z6516,Z2156,Z2156⟩,⟨Z2946,(R Z7523 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z318,Z4387,Z318,Z318⟩,⟨Z1453,(R Z5338 u20 20),Z1453,Z1453⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6779 u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3331,Z7691,Z3331,Z3331⟩⟩,⟨⟨Z573,(R (R Z4745 u8 8) u72 72),Z573,Z573⟩,⟨(R Z1654 u88 88),(R Z5728 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),(R Z7060 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3618,(R Z7842 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z930,(R (R Z4854 u8 8) u72 72),Z930,Z930⟩,⟨(R u108 Z1859 108),Z6216,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2772,(R (R Z7335 u40 40) u88 88),Z2772,Z2772⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4095 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,(R Z5038 u106 106),Z1322,Z1322⟩,⟨(R u108 Z2222 108),Z6584,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7560 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4527 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1489 93),(R Z5388 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6810 u40 40) u83 83),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3417,(R Z7733 u40 40),Z3417,Z3417⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4782 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1730,(R (R Z5821 u103 103) u106 106),Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3672⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R Z1946 u40 40),(R Z6309 u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2795 63),(R Z7391 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,(R Z4930 u106 106),Z1120,Z1120⟩,⟨Z1975,Z6392,Z1975,Z1975⟩,⟨Z2853,(R (R Z7445 u40 40) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R Z188 u72 72),Z4247,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z6684,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7618 u83 83),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z517,Z4616,Z517,Z517⟩,⟨(R u93 Z1533 93),(R Z5543 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z6858 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,(R Z7773 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4807 u8 8) u72 72),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1812 u103 103),Z6016,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2673,Z7210,Z2673,Z2673⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4011 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1172,Z4960,Z1172,Z1172⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6460 u88 88),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2889 u88 88),(R Z7481 u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4336,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u60 Z1426 60),(R Z5278 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6752 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3304,(R (R Z7663 u40 40) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z554 91),Z4715,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1593 93),(R Z5600 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6948,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,(R Z7808 u40 40),Z3564,Z3564⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4829 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1847,Z6136,Z1847,Z1847⟩,⟨Z2738,(R Z7282 u64 64),Z2738,Z2738⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4034 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4987,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2160 u44 44),(R Z6532 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2959 60),Z7535,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z324 u8 8),Z4431,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u29 Z1469 29),(R Z5347 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2384 45),(R (R Z6785 u40 40) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,(R Z7704 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z582,(R (R (R Z4768 u8 8) u20 20) u72 72),Z582,Z582⟩,⟨(R (R Z1658 u80 80) u88 88),Z5748,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R Z7847 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z934,(R (R (R Z4860 u8 8) u72 72) u103 103),Z934,Z934⟩,⟨(R u108 Z1864 108),(R Z6244 u83 83),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2776,(R Z7354 u40 40),Z2776,Z2776⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4107,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,Z5047,Z1330,Z1330⟩,⟨Z2230,(R Z6600 u64 64),Z2230,Z2230⟩,⟨(R u91 Z3041 91),(R (R (R Z7577 u64 64) u83 83) u88 88),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u65 Z446 65),Z4548,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),Z5422,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6818 u88 88),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3434,(R Z7743 u40 40),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z714 78),(R (R (R Z4788 u8 8) u20 20) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1737,(R Z5848 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z7146 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3680⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1953,(R Z6328 u80 80),Z1953,Z1953⟩,⟨Z2803,(R (R Z7403 u40 40) u80 80),Z2803,Z2803⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3992 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),(R Z4939 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,(R Z6408 u83 83),Z1994,Z1994⟩,⟨Z2867,(R (R Z7453 u40 40) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z192 u72 72),(R Z4273 u20 20),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1390 91),(R Z5240 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2306 45),(R Z6700 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3183 u61 61),(R (R Z7626 u64 64) u83 83),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4644 u103 103),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1553,(R Z5551 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,(R Z7786 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z787,(R (R Z4813 u8 8) u72 72),Z787,Z787⟩,⟨(R Z1817 u103 103),Z6048,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2678 u124 124),(R (R Z7237 u64 64) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4016 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1197 u83 83) u88 88),Z4969,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u45 Z2090 45),(R Z6480 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2893,(R (R Z7493 u40 40) u83 83),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z290 78),Z4356,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u91 Z1440 91),(R Z5292 u106 106),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2332 45),Z6760,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7677 u64 64) u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4736 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1627,Z5615,Z1627,Z1627⟩,⟨(R u49 Z2529 49),Z6987,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7813 u40 40),Z3589,Z3589⟩⟩,⟨⟨Z908,(R (R Z4833 u8 8) u72 72),Z908,Z908⟩,⟨Z1851,(R Z6168 u64 64),Z1851,Z1851⟩,⟨Z2749,(R Z7302 u80 80),Z2749,Z2749⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4043 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1286 93),Z5010,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z6548,Z2209,Z2209⟩,⟨Z2979,(R Z7541 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R Z347 u72 72),(R Z4444 u106 106),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1474 29),(R Z5368 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6793 u83 83),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3357,(R Z7709 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z593,(R (R Z4773 u8 8) u72 72),Z593,Z593⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5764 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R Z7082 u83 83),Z2575,Z2575⟩,Z3642⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z4864 u8 8) u72 72),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u45 Z1886 45),Z6272,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2781,(R Z7372 u40 40),Z2781,Z2781⟩,Z3859⟩⟩,⟨⟨⟨Z141,Z4200,Z141,Z141⟩,⟨Z1341,(R (R Z5200 u20 20) u103 103),Z1341,Z1341⟩,⟨(R u108 Z2273 108),(R Z6620 u40 40),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u60 Z3056 60),(R Z7593 u83 83),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z475,Z4568,Z475,Z475⟩,⟨(R u29 Z1501 29),Z5433,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2466 108),Z6830,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3463,(R (R Z7747 u40 40) u64 64),Z3463,Z3463⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1761,Z5968,Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R Z7150 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3688⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,(R (R Z6345 u64 64) u80 80),Z1960,Z1960⟩,⟨Z2817,(R (R (R Z7415 u40 40) u80 80) u83 83),Z2817,Z2817⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3998 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,(R (R Z4945 u20 20) u106 106),Z1146,Z1146⟩,⟨(R Z2001 u40 40),(R Z6428 u83 83),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2872,(R (R Z7462 u40 40) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4288 u20 20) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u91 (R Z1407 u83 83) 91),(R Z5260 u103 103),(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R u109 Z2315 109),Z6726,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,(R Z7640 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z543,(R Z4660 u106 106),Z543,Z543⟩,⟨(R u29 Z1567 29),(R (R Z5559 u103 103) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6876,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,(R Z7793 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R Z6072 u40 40),Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z7257 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1203,Z4973,Z1203,Z1203⟩,⟨Z2144,Z6496,Z2144,Z2144⟩,⟨(R u113 Z2927 113),(R (R Z7504 u40 40) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4377,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1445 91),(R Z5317 u20 20),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2357 109),(R Z6771 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R (R Z7684 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z567,(R (R Z4741 u8 8) u72 72),Z567,Z567⟩,⟨(R Z1631 u64 64),Z5645,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2548,(R (R Z7015 u40 40) u64 64),Z2548,Z2548⟩,⟨Z3614,Z7834,Z3614,Z3614⟩⟩,⟨⟨Z923,(R (R Z4850 u8 8) u72 72),Z923,Z923⟩,⟨(R u108 Z1855 108),Z6192,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2763,(R Z7323 u83 83),Z2763,Z2763⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4079,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,(R (R Z5029 u103 103) u106 106),Z1307,Z1307⟩,⟨(R u108 Z2217 108),Z6564,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7545 u40 40) u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4462,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R Z5377 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6802,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3375,Z7725,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5794 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7102 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3652⟩,⟨⟨Z1031,(R (R Z4870 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1924,(R Z6289 u64 64),Z1924,Z1924⟩,⟨Z2785,Z7383,Z2785,Z2785⟩,Z3863⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4219,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1345,Z5213,Z1345,Z1345⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),Z6660,(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7601 u83 83),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z488,(R Z4595 u106 106),Z488,Z488⟩,⟨(R u29 Z1507 29),Z5479,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2478 108),(R Z6840 u40 40),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3469,Z7761,Z3469,Z3469⟩⟩,⟨⟨Z729,(R (R (R Z4797 u8 8) u20 20) u72 72),Z729,Z729⟩,⟨Z1770,Z5988,Z1770,Z1770⟩,⟨(R u60 Z2642 60),Z7168,(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3712⟩,⟨⟨Z1099,(R (R Z4894 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1966,Z6360,Z1966,Z1966⟩,⟨(R Z2836 u103 103),(R (R Z7430 u80 80) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33173 ok33173)
