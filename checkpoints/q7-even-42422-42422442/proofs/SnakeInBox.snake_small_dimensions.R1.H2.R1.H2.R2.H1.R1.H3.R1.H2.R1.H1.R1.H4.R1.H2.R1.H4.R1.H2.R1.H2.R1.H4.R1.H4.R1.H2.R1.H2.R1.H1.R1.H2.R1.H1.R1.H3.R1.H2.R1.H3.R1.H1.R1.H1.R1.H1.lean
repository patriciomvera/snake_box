import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 1044916484390125588) (lf 57349)) (node (lf 303139) (lf 105562780467216) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 138551887888456) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 1130494776941264932) (lf 16443547813) (lf 16443547813))) (node (node (lf 13355901063) (lf 3309933) (lf 9076870023447705403414) (lf 13355901063)) (node (lf 61026184060943) (lf 131951596797976) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 1008901980485697582) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 1098979474550980664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783705509597364358) (lf 95662008287262) (lf 15838576688) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 9298167903037351002136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 954868679890862144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513849524) (lf 1099009161364930670) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615582834835) (lf 1008906383028650038) (lf 9002983994349209714758) (lf 100615582834835)) (node (lf 2056383) (lf 1008918473160097822) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 972862741059141644) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 972854491231944716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3342661) (lf 9002902902068126203924) (lf 1204359)) (node (lf 1368103) (lf 7822203192758487072784) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 138553498501216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 1130534359360454692) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 3375485) (lf 130852890460196) (lf 110511187435657)) (node (lf 1071961176664260750) (lf 783709903817916440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322848423038629232654) (lf 7527172400960118521908) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110620845065368920025317422) (lf 1098986071620747332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473609) (lf 138546787147806) (lf 140753863868464) (lf 3288473609)) (node (lf 101717107957911) (lf 819749693805658142) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 8855392030659290234956) (lf 6510288981) (lf 6510288981)) (node (lf 7986913369) (lf 9076437670186895654920) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 109956934729795) (lf 134155988795496) (lf 31337759301641)) (node (lf 499757) (lf 1135039055815114782) (lf 499757) (lf 499757)) (node (lf 141302345490649) (lf 882790748645785614) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162383) (lf 1153051256375050252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 90170020102166) (lf 4630618117)) (node (lf 11745468587) (lf 8855355968876922372112) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 918828887218683948) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 1130531060959739942) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 107212047630352) (lf 8560181054193896308774) (lf 1155085)) (node (lf 1466419) (lf 7527091320773662916632) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 7527136373262611120182) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 1098987171132375110) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 1335382) (lf 9002983986652628320312) (lf 1220629)) (node (lf 1515577) (lf 1135002771930857502) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 698139315229851656) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 972852292208689160) (lf 2056427) (lf 2056427))) (node (node (lf 119307280507017) (lf 131954482479190) (lf 9076843038133824847960) (lf 119307280507017)) (node (lf 516143) (lf 116559910174766) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1130493676355878932) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 7969822180245194080270) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 8707754997987748134934) (lf 1543577607)) (node (lf 95119232770189) (lf 83568118448152) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296242312) (lf 7527136368864564609070) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930637) (lf 138004279394352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918813498284261508) (lf 819744752580083736) (lf 1071957873766367280) (lf 918813498284261508)) (node (lf 64324987297813) (lf 9298059816646293913624) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 1008906378532274230) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 16846340214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 1080971124496269356) (lf 134153572876356) (lf 954846693886673028)) (node (lf 105565532897432) (lf 1008906378532012062) (lf 105565532897432) (lf 105565532897432)) (node (lf 1663131) (lf 1107970729612066824) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 135249057988616) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777367054) (lf 8264825971336519286800) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441906360) (lf 131953610063926) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 1130493676490096662) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 9076770939857856561166) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548869) (lf 3440955) (lf 101165002326036) (lf 548869)) (node (lf 1400995) (lf 116557896908816) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 138552156323916) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 1130504672546062372) (lf 7986815079) (lf 7986815079))) (node (node (lf 9739988966106397196292) (lf 3342703) (lf 828752495148138532) (lf 9739988966106397196292)) (node (lf 91277957943850287122169894) (lf 7379472332187444281368) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 8855392014166615818286) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 140749837656120) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95667176464518) (lf 107215269134366) (lf 2097200) (lf 95667176464518)) (node (lf 9002857884217955877012) (lf 12080021534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 1008911876090413120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974935) (lf 1108019659154571380) (lf 974935) (lf 974935))) (node (node (lf 100065759912082) (lf 900827140743299136) (lf 9076843028238220197958) (lf 100065759912082)) (node (lf 1400987) (lf 5772001310) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 1071941932861472780) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 8707691942095406694412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3260743) (lf 130851816718356) (lf 1335435)) (node (lf 10847144912192639614982) (lf 7379508356586416799760) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035937878814244998) (lf 8855220876281263800364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 1130538757407031332) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 3473789) (lf 8707836070477622345764) (lf 900803497552822404)) (node (lf 62125695688749) (lf 6715425574329711493144) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 7822338320538517733428) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 140750642962500) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948684) (lf 11678277678) (lf 108863999754296) (lf 9731948684)) (node (lf 135802505339063) (lf 94563771711518) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973286937) (lf 1008922871206674510) (lf 5973286937) (lf 5973286937)) (node (lf 7986683961) (lf 7969660047360073564168) (lf 7986683961) (lf 7986683961))) (node (node (lf 5972893717) (lf 1080976073842098252) (lf 134156257230956) (lf 5972893717)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 16845488142) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277077) (lf 82472901722126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9076545764274534137878) (lf 9463472261)) (node (lf 15772016811) (lf 1134986279256702992) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 8855392013067104190508) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 1098969578946330662) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167521805) (lf 774698305241579536) (lf 130853024677926) (lf 5167521805)) (node (lf 16308936883) (lf 8855256894083166552088) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 8855301946572114755638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 140754334302278) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704458261) (lf 15033983072) (lf 9003074058645175894072) (lf 5704458261)) (node (lf 3825655833) (lf 918833285130780702) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 828747552714588168) (lf 1810643) (lf 1810643)) (node (lf 1711436585662906428) (lf 7305793433487435923464) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 119309428007061) (lf 1135039060579942512) (lf 1153056759033544792) (lf 119309428007061)) (node (lf 12819292335) (lf 138550143057966) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1130504671472320532) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 9076626824669780443150) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 127553416003606) (lf 4764852231)) (node (lf 130303739076749) (lf 1080947480969068568) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8265006131814288850990) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 135250333057072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 954870333587488792) (lf 13153894448) (lf 1171471)) (node (lf 101716973740197) (lf 9298077831044803428376) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 9298059838636526469184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 1130533263338471512) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813060) (lf 95663283527726) (lf 9076770969544670511172) (lf 954862087250813060)) (node (lf 516147) (lf 105558351282206) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 698139315498287116) (lf 8389402717) (lf 8389402717)) (node (lf 210014103650366) (lf 9076842994153359736840) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 794655) (lf 774698303697960976) (lf 794655) (lf 794655)) (node (lf 680003) (lf 12885540928) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 891797948437413910) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 1153052356020912142) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 7305793440084505690132) (lf 286739)) (node (lf 10773348927598900822020) (lf 138548129792016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 16912449614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1130512369127571492) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205143287027277830) (lf 3482023) (lf 8707691955289546227748) (lf 9740205143287027277830)) (node (lf 131403384971431) (lf 8264916047727113371672) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 9298167915131978907694) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 13154607172) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140973581) (lf 13086867486) (lf 1098997064119550000) (lf 1140973581)) (node (lf 31339772698647) (lf 13690830878) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 1080973869248528456) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 140754334695542) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 954870336271843392) (lf 127557845188696) (lf 1253401)) (node (lf 1548349) (lf 116554004594718) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 140747891376140) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 118756651761676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 8560262109091584475156) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 819734302253563920) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 7822230229749414133804) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 137999849750566) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3383707) (lf 11140464678) (lf 1006739467)) (node (lf 35737416605713) (lf 810731501045317656) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1008905279020580916) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 972886381565771846) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 12215148598) (lf 127555697705016) (lf 1543675923)) (node (lf 100617327796375) (lf 810743593928343582) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307448473) (lf 1080980466318360660) (lf 119311307448473) (lf 119311307448473)) (node (lf 7047159865) (lf 82472499068936) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972893705) (lf 138546787237955) (lf 135255903092846) (lf 5972893705)) (node (lf 16980091053) (lf 11543429164) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1062934733740933134) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 7969741115451901263886) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 1071939182068629526) (lf 10000375941)) (node (lf 24741897609229) (lf 10200793112) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 9298239971626505338924) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 101165472088112) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 107212048089104) (lf 8781623047872106397734) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 864774697110732824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 8855337975369133785142) (lf 134704738771155) (lf 134704738771155)) (node (lf 1990771) (lf 16846225512) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 16913031292) (lf 108864805060676) (lf 99516071190675)) (node (lf 11511056563710617616408) (lf 1008905279020367902) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827027) (lf 891797947497889800) (lf 1827027) (lf 1827027)) (node (lf 141304224719069) (lf 108860778528776) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 972878684850667668) (lf 6420151563962208682000) (lf 1153055660864077932) (lf 972878684850667668)) (node (lf 11806208975238779568176) (lf 123157382692916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 16845537300) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 118756785979406) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 135249997512726) (lf 9597689991)) (node (lf 1062944631225090188) (lf 100065759117336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 7822320302841473335342) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1130512370469748792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750411) (lf 1080947480969371672) (lf 1107993268392067120) (lf 25840603750411)) (node (lf 103916265447589) (lf 1080947480969461784) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587207) (lf 8265060184905422045248) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576181) (lf 140751985139800) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447000599) (lf 954870335466537012) (lf 118760544075846) (lf 47832447000599)) (node (lf 1564861) (lf 1080969471201902622) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 747682759690207244) (lf 761941) (lf 761941)) (node (lf 141304224555201) (lf 9076437672385918910476) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 204817) (lf 79170071937040) (lf 204817) (lf 204817)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1130531059885998102) (lf 15906709733) (lf 15906709733)) (node (lf 3326257) (lf 82473304375316) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 9002893894868871446548) (lf 1204357)) (node (lf 810742502000967812) (lf 8855211853688846254096) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 138552693194836) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 1044925283906158628) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370119) (lf 3424633) (lf 108862657576996) (lf 110511187370119)) (node (lf 131403384938639) (lf 7084333434206809341976) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 864790089736650804) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 1044942876092203076) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3288473615) (lf 13086933022) (lf 1099009158747635760) (lf 3288473615)) (node (lf 65424633159703) (lf 15033171998) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1080973869248593992) (lf 6510288983) (lf 6510288983)) (node (lf 135805928259766) (lf 7969624018563054534664) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48929945346069) (lf 1080969471201927232) (lf 135254426697816) (lf 48929945346069)) (node (lf 8389140541) (lf 123151745466398) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 747682759824424974) (lf 778271) (lf 778271)) (node (lf 3391755) (lf 135249326424076) (lf 3391755) (lf 3391755)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 1153051256911921172) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 8264961094718503436332) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 1130512369261789222) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3506559) (lf 9002839861568947552294) (lf 13624254603)) (node (lf 11216124826914795126800) (lf 8855247886883911794712) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 9298113875234985246772) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913457) (lf 1062958374113345606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 13691805772) (lf 135252279214136) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 95662746484766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311240331416) (lf 1135030259721961558) (lf 119311240331416) (lf 119311240331416)) (node (lf 1693418338057388088) (lf 9076473698983914684424) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 84122774184073) (lf 1008922877850550356) (lf 17181884534) (lf 84122774184073)) (node (lf 4228309039) (lf 100067235512366) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 1107970730014720014) (lf 843811) (lf 843811)) (node (lf 3490077) (lf 1071934784022118414) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 107762206408726) (lf 13221666949)) (node (lf 59926403915789) (lf 819738698689265688) (lf 59926403915789) (lf 59926403915789)) (node (lf 972888033719779464) (lf 819750794927980590) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 1269808) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 107212584501272) (lf 12348489776) (lf 112709673787525)) (node (lf 64324987412501) (lf 900803493592891416) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510599237781) (lf 1008906378532208694) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662515) (lf 16846274670) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 94568939372588) (lf 118760409858116) (lf 117108257235077)) (node (lf 106115288703129) (lf 918834384642424862) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 1044920334828765192) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 127552476479496) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269899) (lf 7526956208386795044880) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 109963377180726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1130537656821645332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 17181032462) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 9076770944255903072278) (lf 10134610055)) (node (lf 1433647) (lf 10201186328) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153092) (lf 918829987267182638) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057823917) (lf 1130531062167699512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81605370723237347941498886) (lf 1335326) (lf 1071965570347876400) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 9298113859841822457880) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 105558888267840) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 1108013062084804712) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84022336846697872777953286) (lf 1135014320561684532) (lf 134153707094086) (lf 84022336846697872777953286)) (node (lf 2056381) (lf 1080973869248479262) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 882790748511567884) (lf 15101305045) (lf 15101305045)) (node (lf 141304157438144) (lf 90169349013516) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 794641) (lf 94567664025616) (lf 794641) (lf 794641)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1098963531296833558) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 90169885884436) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3309881) (lf 1098959680723877908) (lf 90117)) (node (lf 319523) (lf 109960827043856) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 116561923440716) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 90170355744804) (lf 15369543845) (lf 15369543845))) (node (node (lf 13356032135) (lf 3342701) (lf 9076897045045469675542) (lf 13356032135)) (node (lf 25841409253391) (lf 138548666662936) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1080959575597367342) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1130537659237564472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79174434898054) (lf 98960543219742) (lf 15972810800) (lf 79174434898054)) (node (lf 9002857885867424759972) (lf 9298239960631389061144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 8265096213702441074752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 1108016360619688046) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834823) (lf 1080963973643788342) (lf 9076770970644182138950) (lf 100615582834823)) (node (lf 1466539) (lf 1080976068271767582) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1044920335097200652) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 1044912086343614476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 3162439) (lf 118757188632596) (lf 1335431)) (node (lf 30239724199943) (lf 8855220860888101011472) (lf 30239724199943) (lf 30239724199943)) (node (lf 126457260597442) (lf 138554572243056) (lf 126457260597442) (lf 126457260597442)) (node (lf 16577847527) (lf 1098968479434702884) (lf 16577847527) (lf 16577847527))) (node (node (lf 684626317392527492) (lf 3391869) (lf 134151425392676) (lf 684626317392527492)) (node (lf 1071961176664227982) (lf 8264925054926368129048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879339945998) (lf 7822320306140008218676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192090799) (lf 1130537660042870852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 138551552344094) (lf 107764488110136) (lf 79724190736521)) (node (lf 135802102669491) (lf 900814488306286622) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 1008918473160179788) (lf 5973385289) (lf 5973385289)) (node (lf 7986913337) (lf 5534689829625983565832) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 109964249710664) (lf 135255500439656) (lf 48929945346057)) (node (lf 8389107757) (lf 95669054717996) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 891797947900542990) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244303) (lf 9076870017950147264524) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 747680004737122326) (lf 2483200005)) (node (lf 11611234443) (lf 9298077826646756917264) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 9298077842039919706156) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033582792) (lf 1062940781927301158) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3020005387) (lf 9663963152) (lf 118758396592166) (lf 3020005387)) (node (lf 3691421747) (lf 819738700300075032) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 864791189248278582) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1107994370387132486) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677893651) (lf 1597526) (lf 9076770962947600744504) (lf 1677893651)) (node (lf 31339772813337) (lf 819754091852234782) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 698140414741495816) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 1107960283043069960) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007063) (lf 138546787303491) (lf 8781713147352444665944) (lf 119309428007063)) (node (lf 516127) (lf 11677646894) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 747682760227078164) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 8560117990604973473806) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 8781541974282720559126) (lf 2617319431)) (node (lf 130303739125925) (lf 954846689523646488) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 864786791201767470) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 138004547862576) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891648401546) (lf 900803493190197272) (lf 1098979471933243440) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 918817892102406168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1080963973643943990) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 2097307) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 1135014320024813612) (lf 135253084520516) (lf 954862087250813074)) (node (lf 105565532881048) (lf 1080963973643681822) (lf 105565532881048) (lf 105565532881048)) (node (lf 9224371956932425629850) (lf 140747891343368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014640652382) (lf 17180983304) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 253977) (lf 8855121781696298680336) (lf 253977) (lf 253977)) (node (lf 565315) (lf 138550679928886) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 747682760361295894) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 9003056021156922195982) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3522875) (lf 7969822183543728963604) (lf 90119)) (node (lf 1466531) (lf 9664380944) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 704590) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 882795697320525860) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760533807327459983364) (lf 3375473) (lf 11006246948) (lf 79791760533807327459983364)) (node (lf 91277957943850287122169870) (lf 7527046284777389129752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 1008901980485763118) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 140754334187576) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95667109314694) (lf 109955995164702) (lf 1044953867785797680) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 12214255646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 1080969471202082880) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974903) (lf 1130538762775740532) (lf 974903) (lf 974903))) (node (node (lf 819738705199775878) (lf 918841539252813888) (lf 9003083073541012045894) (lf 819738705199775878)) (node (lf 2056363) (lf 123151745400862) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 1098963530625744908) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 107761535320076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3293511) (lf 134150351650836) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 810727102998806544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 7084360466799689891884) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781927) (lf 140748495478820) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803498022609030) (lf 3506557) (lf 9076843009546522525732) (lf 900803498022609030)) (node (lf 35737416622097) (lf 7084360455804573614104) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 918833285802065972) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 140754334285892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948680) (lf 13087653934) (lf 7969885253729721565240) (lf 9731948680)) (node (lf 101717107859607) (lf 1008900880973791262) (lf 101717107859607) (lf 101717107859607)) (node (lf 103971162662587912732344344) (lf 1080980466318344270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852597337) (lf 9002677715489687502856) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759285257) (lf 1135019269370642508) (lf 135255768875116) (lf 31337759285257)) (node (lf 16980123837) (lf 109962706092076) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 972862741193359374) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162391) (lf 8781325797102559870990) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 891795194289455126) (lf 10000343173)) (node (lf 15771984011) (lf 9298113855443775946768) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 1008900880974135340) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742795) (lf 1130537658029604902) (lf 7315742795) (lf 7315742795))) (node (node (lf 42334217707533) (lf 878300893047848976) (lf 134151559610406) (lf 42334217707533)) (node (lf 12282388627) (lf 9297978751853001097240) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 9298023804341949300790) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663541484) (lf 14496784472) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46732801155093) (lf 16107462768) (lf 9003083065844430651448) (lf 46732801155093)) (node (lf 4362543157) (lf 98961281417246) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 1130504670667014152) (lf 1810635) (lf 1810635)) (node (lf 1711436585126035516) (lf 107761266884616) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119309428007049) (lf 684626310210977808) (lf 9076870068527682142312) (lf 119309428007049)) (node (lf 105565935550638) (lf 105565196386356) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892547) (lf 882790749048438804) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 107761669537806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 129752439291926) (lf 2617434119)) (node (lf 130304812884109) (lf 1134990677302820888) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 8855301942174068244526) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 882806692436803640) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 25840603766799) (lf 83568655622168) (lf 972885277557686320) (lf 25840603766799)) (node (lf 101716973740181) (lf 954846689524039704) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 918839882334961728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566517) (lf 1130537661385048152) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 9076843027138708570180) (lf 1237015)) (node (lf 516139) (lf 954868679756480542) (lf 516139) (lf 516139)) (node (lf 794717) (lf 698140415009931276) (lf 794717) (lf 794717)) (node (lf 1720439936224313406) (lf 9076870015751124008968) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 4362330137) (lf 819734300642754576) (lf 4362330137) (lf 4362330137)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 10403102742) (lf 7852564549) (lf 7852564549)) (node (lf 3211569) (lf 9076897040647423164430) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 107762072190996) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 7084324422609508073488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 14227783764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 11007123492) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205143287027277828) (lf 3252619) (lf 9002839860469435924516) (lf 9740205143287027277828)) (node (lf 131403384971407) (lf 8855211858086892765208) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 7084369478396991160372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 16845930564) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 116553870237726) (lf 1108004263508508720) (lf 26939175854093)) (node (lf 65424767508519) (lf 639006) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 1135017065582280776) (lf 5973401685) (lf 5973401685)) (node (lf 16577872102) (lf 5534653800828964536328) (lf 16577872102) (lf 16577872102))) (node (node (lf 1677910037) (lf 105558888177728) (lf 129756868477016) (lf 1677910037)) (node (lf 4362575925) (lf 1008922871206674462) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 698139315632504846) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 127552744914956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3440973) (lf 8781623037976501747732) (lf 1089541)) (node (lf 1035927981531652258) (lf 7527136352371890192400) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 1130504672680280102) (lf 7584161865) (lf 7584161865))) (node (node (lf 9814001136676590682123) (lf 3408255) (lf 972868784883105830) (lf 9814001136676590682123)) (node (lf 62126769446957) (lf 7822230218754297856024) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309182611) (lf 1135006070466002996) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 1130522267014070342) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 12886237248) (lf 129754720993336) (lf 10134659219)) (node (lf 135801968320663) (lf 819750793317302302) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 8855446078252865290324) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693418338862825560) (lf 7969669054559328321544) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5973155865) (lf 138551552344142) (lf 17181818990) (lf 5973155865)) (node (lf 1135012671898681516) (lf 123156845821996) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 827459) (lf 1071941932995690510) (lf 827459) (lf 827459)) (node (lf 3391773) (lf 1153012773601722382) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 1107967979624464406) (lf 11074117765)) (node (lf 26941055082509) (lf 774702701744472088) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 8264952088618760306734) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 138001057775664) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 1134986279256612880) (lf 9003083055948826001446) (lf 112709673787531)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 9298059833138968330294) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 15838961772) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235091) (lf 900814488306475052) (lf 7969885260326791331908) (lf 117108257235091)) (node (lf 106115288719541) (lf 1080962874132037662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130512367248523272) (lf 1827019) (lf 1827019)) (node (lf 141304224653533) (lf 7969885227341442498568) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 972878684850667656) (lf 6641512492847125954576) (lf 9076897093423981297774) (lf 972878684850667656)) (node (lf 141300197744825) (lf 131953475846196) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 1044920335634071572) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 127552879132686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 17181098006) (lf 10134560903)) (node (lf 1062952877763674252) (lf 105563317338136) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 42336231399437) (lf 8855337970971087274030) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 12349300792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789794827) (lf 1080971123154092056) (lf 13288128560) (lf 43432789794827)) (node (lf 103916265447573) (lf 1134990677303214104) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 8855355995265201438784) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 140754334449752) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650327059) (lf 98966985949236) (lf 127556637229126) (lf 30238650327059)) (node (lf 1548467) (lf 1135012667535654942) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 85221546786828) (lf 8389369933) (lf 8389369933)) (node (lf 141303419248833) (lf 81373255860236) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 532505) (lf 954842291477135376) (lf 532505) (lf 532505)) (node (lf 1613893) (lf 138551351017536) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130533258909286422) (lf 16443580645) (lf 16443580645)) (node (lf 3375413) (lf 7969669061156398088212) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 108861583835156) (lf 1335429)) (node (lf 1026919682631049378) (lf 9297933711458680799248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 15033172054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927463) (lf 1062939682415673380) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 3449251) (lf 118758262374436) (lf 84122371432581)) (node (lf 855780147877691534) (lf 7379481339386699038744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61029271330887) (lf 7822284277342989189172) (lf 61029271330887) (lf 61029271330887)) (node (lf 61030076637231) (lf 1130531062973005892) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1140957193) (lf 123158389325854) (lf 1108016358136594480) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 16107044894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 1135017065582346312) (lf 5973401673) (lf 5973401673)) (node (lf 16577773750) (lf 9076428662987640897544) (lf 16577773750) (lf 16577773750))) (node (node (lf 1677910025) (lf 1080971125838446656) (lf 17181638744) (lf 1677910025)) (node (lf 4094074925) (lf 131948912230430) (lf 4094074925) (lf 4094074925)) (node (lf 1835231) (lf 85221681004558) (lf 1835231) (lf 1835231)) (node (lf 3522827) (lf 17181016076) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 9076870022348193775636) (lf 4630585349)) (node (lf 1400875) (lf 9298023783451228373008) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 7527136367765052981292) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 11141341222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476787339) (lf 3539327) (lf 107763280150566) (lf 11476787339)) (node (lf 91882494649641645491191824) (lf 9297969744653746339864) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 64327403610181) (lf 1008905279020646452) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 1130533262130511942) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161207443) (lf 1335374) (lf 17181376568) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 95663283355678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 1135039055815114838) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693417238545760312) (lf 90169080578056) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715094462613) (lf 1080980466318344259) (lf 8707908156658962727000) (lf 101715094462613)) (node (lf 4228309023) (lf 105564793733166) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 140747891392526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 1107963581577953294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 108861718052886) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 864774695634059288) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044945627757707400) (lf 819750795464851502) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712141) (lf 2056240) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112711552868493) (lf 10939990040) (lf 972878680487821360) (lf 112711552868493)) (node (lf 31339638464533) (lf 900803494129762328) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 1080963973643878454) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 16375832692) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136316053) (lf 94568939438124) (lf 127556503011396) (lf 117110136316053)) (node (lf 105565532897460) (lf 100060793061406) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 1130531058946473992) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 129751499767816) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 172045) (lf 684626313432203280) (lf 172045) (lf 172045)) (node (lf 1153027620231151800) (lf 12214452278) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 140747891441684) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 8560262105793049591822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 8781695096670051434518) (lf 11208351879)) (node (lf 26941189349415) (lf 116558433779736) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052438445024641036) (lf 8265060175009817395246) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091597) (lf 1130533261190987832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81605370723245044590043142) (lf 548894) (lf 1107994367903711280) (lf 81605370723245044590043142)) (node (lf 134702591025301) (lf 1008889885857857560) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 1008911876090347584) (lf 47834326425623) (lf 47834326425623)) (node (lf 134705544077493) (lf 1130538761970434152) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84023517438318590189256710) (lf 100066497511478) (lf 135253218738246) (lf 84023517438318590189256710)) (node (lf 1564851) (lf 112155421147166) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 891797947766325260) (lf 15101305037) (lf 15101305037)) (node (lf 141303352131776) (lf 7969732107153134878732) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 794689) (lf 95667175669776) (lf 794689) (lf 794689)) (node (lf 97926681115941660810297348) (lf 13422477384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1107970730551590934) (lf 15906676933) (lf 15906676933)) (node (lf 3408183) (lf 91269397528596) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 1107966880112836628) (lf 155653)) (node (lf 1351843) (lf 112159850332176) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 123158993305676) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 137999715532836) (lf 1892455) (lf 1892455))) (node (node (lf 7305658333200028598407) (lf 3244399) (lf 1153056754604359702) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 6420241640352802766872) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 1135002771931119662) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 1107986673805738040) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783705509597364358) (lf 100060054863902) (lf 16375513136) (lf 783705509597364358)) (node (lf 9002857885867424759956) (lf 11543085086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 8855392024062220468288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 1130538762373087342) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 819738705199775878) (lf 1135007172595253302) (lf 8707908146763358076998) (lf 819738705199775878)) (node (lf 1466523) (lf 1135019264605519902) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 1062934733606715404) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1107962482066325516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3211591) (lf 127553281785876) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9297942718657935556624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 109964519030918) (lf 7084333445201925619756) (lf 109964519030918) (lf 109964519030918)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 135250937036836) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 8855220865286147522584) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879339913230) (lf 8855337974269622157364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192058031) (lf 1107993270875504708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724123619464) (lf 11544059948) (lf 7969876246530466807864) (lf 79724123619464)) (node (lf 105015777091751) (lf 918828887084204062) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385241) (lf 1080976068271849548) (lf 5973385241) (lf 5973385241)) (node (lf 7986815065) (lf 6789068426640514777096) (lf 7986815065) (lf 7986815065))) (node (node (lf 1677893641) (lf 1135017065582231619) (lf 17181769832) (lf 1677893641)) (node (lf 1024061) (lf 98967589650476) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942040) (lf 1130512367651176462) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326223) (lf 6124994650483552600078) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 91269531746326) (lf 4630683653)) (node (lf 15772000427) (lf 954842291477528592) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1080958476085739564) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033566408) (lf 1130533259983028262) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5167489035) (lf 10939924496) (lf 127554489745446) (lf 5167489035)) (node (lf 12282405043) (lf 819738700836945944) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 864791189785149494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 1130538759688732742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5704425491) (lf 15033720928) (lf 9003056044246666379320) (lf 5704425491)) (node (lf 3825655861) (lf 864790088797028382) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154291384394) (lf 738675560167014408) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1711436585663037532) (lf 101164197019656) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101715094446217) (lf 138551552344150) (lf 9076870059731589120088) (lf 101715094446217)) (node (lf 12953575607) (lf 123156980039726) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 85222083657748) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 8781478919489890746382) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 9002902903167637831702) (lf 4764803079)) (node (lf 130303739125901) (lf 83568655319064) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 7822284274044454305838) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 138004682096688) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 89620398850072) (lf 1107986671322202160) (lf 918828891447050372)) (node (lf 93091568025196665124454420) (lf 918817892639277080) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 9298167919530025418806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679221) (lf 2097403) (lf 7852679221) (lf 7852679221))) (node (node (lf 7822230218758660702340) (lf 918841538044854318) (lf 17181474884) (lf 7822230218758660702340)) (node (lf 516157) (lf 1135007169977434142) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 140754333794312) (lf 6510321749) (lf 6510321749)) (node (lf 210014640652350) (lf 8560262102494514708488) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 253969) (lf 9297843639466133225488) (lf 253969) (lf 253969)) (node (lf 581699) (lf 109964048269376) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 85222217875478) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 9003083042754686468110) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 8560117993903508357140) (lf 548871)) (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 15033172046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1130511269615927332) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 3408241) (lf 972867685371478052) (lf 9740205138888510980100)) (node (lf 91277957943849737030778894) (lf 774702704026288152) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097464516) (lf 1080959575597432878) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 891820488761327684) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1187857) (lf 112155286855710) (lf 1062968266563715120) (lf 1187857)) (node (lf 1499191) (lf 12885426206) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1135012667535835200) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 140753864188020) (lf 7986667575) (lf 7986667575))) (node (node (lf 100065759912070) (lf 105558351306816) (lf 9076897071433748742214) (lf 100065759912070)) (node (lf 2056347) (lf 131948912164894) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1130537656284774412) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 108861046964236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3342663) (lf 135249863294996) (lf 1335443)) (node (lf 100617059360903) (lf 7822230214356251344912) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 7527082324569524437036) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 140754334023716) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609028) (lf 3539325) (lf 9076870031144286797860) (lf 900803498022609028)) (node (lf 62126769446959) (lf 7379508360984463310872) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933395) (lf 8265060178308352278580) (lf 5704933395) (lf 5704933395)) (node (lf 131957436268718) (lf 13288824902) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9731932296) (lf 12080930868) (lf 9002902921859335503928) (lf 9731932296)) (node (lf 135802102669479) (lf 1080958476085461022) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 123151745466446) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852597305) (lf 9076464691784659927048) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945329673) (lf 116561319460942) (lf 17181802604) (lf 48929945329673)) (node (lf 12685058221) (lf 112161729380396) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 1044920335231418382) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277079) (lf 90169483231246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 10066722838) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 8855446040869469945872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 1080958476085805100) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 1107976778201088038) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167751181) (lf 878301992559493136) (lf 135251071254566) (lf 5167751181)) (node (lf 16308953267) (lf 864774696573861912) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 900819986267308086) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663541480) (lf 16846094424) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5704687637) (lf 16107724912) (lf 9076870042139403075640) (lf 5704687637)) (node (lf 3825639449) (lf 954862082686615582) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 882790748243132424) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 7969876220142187741192) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 828746454143238280) (lf 83572547584016) (lf 9076897090125446414440) (lf 828746454143238280)) (node (lf 1581121) (lf 109963242962996) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 891797948303196180) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 108861181181966) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 130851950936086) (lf 4764917767)) (node (lf 846771849111306380) (lf 95667712540696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 9298023799943902789678) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873101) (lf 1130511270958104632) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789811215) (lf 107212584960024) (lf 1044942872669356080) (lf 43432789811215)) (node (lf 134702591025331) (lf 83568655712280) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 7822338327135587500096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 1108004265991782488) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650343447) (lf 819754099167117364) (lf 9003083072441500418116) (lf 30238650343447)) (node (lf 417835) (lf 105558888153118) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 738675560435449868) (lf 6241820749) (lf 6241820749)) (node (lf 141304224686305) (lf 78074720927756) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 4362330129) (lf 864770297587548176) (lf 4362330129) (lf 4362330129)) (node (lf 1630403) (lf 12885606464) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 16845553686) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 1153056754067488782) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7969876226739257507860) (lf 1106053)) (node (lf 99517413499013) (lf 7527046280379342618640) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 16845668388) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432583) (lf 3375481) (lf 107763145932836) (lf 84122371432583)) (node (lf 105015105872015) (lf 9297933715856727310360) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 7527091336166825705524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 972885282054144068) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973577) (lf 116561319460894) (lf 1099005860212703280) (lf 1140973577)) (node (lf 65424767508503) (lf 14227767326) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 8855392028460266979400) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805928259766) (lf 7305541231908302716936) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13745439023113) (lf 107215269314624) (lf 130856380121176) (lf 13745439023113)) (node (lf 4362575917) (lf 1080980466318344222) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 698140415144149006) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 129751768203276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3457357) (lf 9076843000750429503508) (lf 872488965)) (node (lf 1035923583015338118) (lf 864770298527350800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 9297969755648862617644) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 882796796832153638) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 3441023) (lf 1107976775717486630) (lf 9597722763)) (node (lf 62125695672337) (lf 810731501582188568) (lf 62125695672337) (lf 62125695672337)) (node (lf 1089987672217763986) (lf 954862082821095476) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 62129856946281) (lf 1044943975603830854) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 13087801408) (lf 130854232637496) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 864786790262095902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866671304) (lf 9298167936022699835476) (lf 123159866671304) (lf 123159866671304)) (node (lf 1693418338862825528) (lf 8781325793804024987656) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48932092846089) (lf 116554004594755) (lf 135256305746036) (lf 48932092846089)) (node (lf 1564735) (lf 131952938975276) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1130534357884059662) (lf 827427) (lf 827427)) (node (lf 3440925) (lf 9529851918) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 101165136543766) (lf 13221601413)) (node (lf 59926672416805) (lf 783709901133430808) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 7084369475098456277038) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 108862053597232) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 1135014318145765392) (lf 1153052357631524902) (lf 112711552835723)) (node (lf 31339638579221) (lf 8855301930079440338968) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 8855355989767643299894) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 16846258284) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 918828892922937388) (lf 8560181070686570725444) (lf 117110136283283)) (node (lf 101717107974297) (lf 1135006070465789982) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 10402988040) (lf 2056415) (lf 2056415)) (node (lf 141304224653501) (lf 8560181037701221892104) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 972878684850651272) (lf 6715299469142098378768) (lf 1153056760509939822) (lf 972878684850651272)) (node (lf 141300197728441) (lf 138550545711156) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1071941933398343700) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 130851414065166) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 8560262110191096102934) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 109961363914776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 9298059828740921819182) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091621) (lf 16845832248) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 1134990677303123992) (lf 972886377069330480) (lf 43433863667727)) (node (lf 134702859493557) (lf 954846689658306584) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 9298077853035035983936) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 1099005862830047336) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836371475) (lf 107214464008244) (lf 129755660517446) (lf 47830836371475)) (node (lf 1548459) (lf 918844280247222302) (lf 1548459) (lf 1548459)) (node (lf 761933) (lf 137998104920076) (lf 761933) (lf 761933)) (node (lf 141304157569248) (lf 82472767504396) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 794649) (lf 1008885487810887696) (lf 794649) (lf 794649)) (node (lf 46734412161093) (lf 112163608428616) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1071941933532561430) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 9002686729286012026900) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 7969885233938512265236) (lf 1597573)) (node (lf 1026915284114751620) (lf 6715398548333900709904) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 16107044950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 1130533259848810532) (lf 16577798375) (lf 16577798375))) (node (node (lf 110510650499205) (lf 3187075) (lf 127554355527716) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 7527055291976643887128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 864790090273521716) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927759) (lf 1062957274601717828) (lf 7449927759) (lf 7449927759))) (node (node (lf 26939175837705) (lf 131948912074782) (lf 140753461166128) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 16912449566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 9298239987019668127816) (lf 48934106505241) (lf 48934106505241)) (node (lf 135805928259766) (lf 7305550239107557474312) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3825410071) (lf 1135012667535679552) (lf 129757942218856) (lf 3825410071)) (node (lf 499765) (lf 138546787303454) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 137998239137806) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 8707836057283482812428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 9076897043945958047764) (lf 1409392645)) (node (lf 3154485291) (lf 7527172381168909221904) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 864785692227010604) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582820) (lf 16845684774) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624270987) (lf 116561319460899) (lf 9076680881059448520742) (lf 13624270987)) (node (lf 11216124835161333678096) (lf 7084369463003828371480) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 1135006070466068532) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171752) (lf 1071965573368102982) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161436819) (lf 14228414548) (lf 8560262128882793775160) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 1008901980485435422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 9298240000213807661152) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 91268592222216) (lf 2072827) (lf 2072827))) (node (node (lf 119307280507029) (lf 1135023667417153620) (lf 8781695132953935151192) (lf 119307280507029)) (node (lf 516151) (lf 109962840309806) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 698140415546802196) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 140747018207246) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3490139) (lf 7969885235038023893014) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 900803493189894168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262138234951729288) (lf 8264961095818015064110) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712109) (lf 138003205521456) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 112711552835717) (lf 10201096216) (lf 1044936275599491120) (lf 112711552835717)) (node (lf 64325255864357) (lf 8265042148516679974936) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 8265096208204882935862) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 16846323828) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 94563771899948) (lf 129755526299716) (lf 117110136283269)) (node (lf 864792845495992472) (lf 954863182198259742) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 1071941932593037320) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 130851011411976) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1279072875734794252) (lf 7822104113566684741648) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 140750441922748) (lf 12214517814) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 140754333892628) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 8781623034677966864398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 9076843001849941131286) (lf 13355835527)) (node (lf 26941189316623) (lf 10201251864) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 8855355985369596788782) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091565) (lf 1071957876786708536) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96216999387275) (lf 1597470) (lf 14496235568) (lf 96216999387275)) (node (lf 134702859460773) (lf 1080947480969527320) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003799) (lf 1080969471202017344) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980628) (lf 1130534364192292972) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84023517546404981246148614) (lf 100066497577014) (lf 17181491270) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 954875276826345502) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 10403020812) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 828739301008605196) (lf 3162371) (lf 3162371))) (node (node (lf 4362280977) (lf 98965710602256) (lf 4362280977) (lf 4362280977)) (node (lf 97926681115943859833552900) (lf 123158724870216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 1130538756467507222) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 9932505108) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 7305739396888977145876) (lf 286725)) (node (lf 1368227) (lf 9664315408) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 131955086458956) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 828752501791981604) (lf 7449944167) (lf 7449944167))) (node (node (lf 1122313) (lf 3285391) (lf 91270471270436) (lf 1122313)) (node (lf 61026049777679) (lf 6641602569237720039448) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 8265096203806836424750) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 1130538758749208632) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95667176464522) (lf 105557613084702) (lf 16509747248) (lf 95667176464522)) (node (lf 9002839869819446395028) (lf 11677319198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 9298113881832055013440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 140753461534830) (lf 2023543) (lf 2023543))) (node (node (lf 83573018345606) (lf 900825483422752832) (lf 8781695123058330501190) (lf 83573018345606)) (node (lf 2056371) (lf 116553870327838) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1130533258238197772) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 101164465455116) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3227975) (lf 129752305074196) (lf 1204363)) (node (lf 10847144907794593103878) (lf 7084360451406527102992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035937878814244998) (lf 7527055302971760164908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 1107975678689460260) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3441021) (lf 17181212708) (lf 900799099506311300)) (node (lf 26941189365777) (lf 9297942723055982067736) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644899552838074382) (lf 9298059832039456702516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436268774) (lf 1130538759554515012) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 79724123619464) (lf 13087637548) (lf 9002893914660080746552) (lf 79724123619464)) (node (lf 105015777091735) (lf 954857684640038942) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 9298167931624653324364) (lf 6510288969) (lf 6510288969)) (node (lf 7986815033) (lf 81372987424776) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825410069) (lf 112163272966220) (lf 130857722298476) (lf 3825410069)) (node (lf 12953559221) (lf 100067101294636) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 10403037198) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195157) (lf 675618012652552206) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 8781397859094644441110) (lf 4630814725)) (node (lf 11745452171) (lf 1080943082922950672) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 8265096202707324796972) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1071947981182058534) (lf 1925227) (lf 1925227))) (node (node (lf 3020038157) (lf 13087408144) (lf 129753513033766) (lf 3020038157)) (node (lf 12148170899) (lf 8264961083723387158552) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 8265006136212335362102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347177) (lf 140750777180230) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3556974613) (lf 15033172035) (lf 9076843020541638803512) (lf 3556974613)) (node (lf 4362543159) (lf 900818886352863262) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 85221278351368) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037500) (lf 7969822176946659196936) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 119307280490633) (lf 1135039055815114819) (lf 9076897081329353392216) (lf 119307280490633)) (node (lf 12953575599) (lf 131953073193006) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 828747553519894548) (lf 1925351) (lf 1925351)) (node (lf 3244321) (lf 9002839848374808018958) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 118757322850326) (lf 2617368583)) (node (lf 130304812884133) (lf 1008889885857398808) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214667) (lf 864786791738638382) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 138005084799024) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401540) (lf 107212584894488) (lf 891820483057057840) (lf 918828891648401540)) (node (lf 93091568025198314593222676) (lf 8855355973274968883224) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 8855337980866691924032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 1044953871208480856) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087049461892) (lf 107214061289518) (lf 8560262135479863541828) (lf 954862087049461892)) (node (lf 499755) (lf 918839882200645662) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 698136016963354636) (lf 6510321741) (lf 6510321741)) (node (lf 210014640521278) (lf 8781623031379431981064) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 532511) (lf 9663922192) (lf 532511) (lf 532511)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 882790749182656534) (lf 7315693637) (lf 7315693637)) (node (lf 3522863) (lf 9076870019049658892302) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 9002839851673342902292) (lf 155659)) (node (lf 10773348923200854310916) (lf 131951059927056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 16107044942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 891802896575283236) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205143286557491204) (lf 3457393) (lf 101166076067876) (lf 9740205143286557491204)) (node (lf 96218744414351) (lf 774702704563159064) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 1135002771931185198) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 1130512371275055172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9346855575561) (lf 5235040286) (lf 1071975465952673840) (lf 9346855575561)) (node (lf 31339772796967) (lf 13422362654) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 9298167925027583557696) (lf 53332287348821) (lf 53332287348821)) (node (lf 65428660084791) (lf 140753998405750) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100065692762246) (lf 107215269249088) (lf 1153056757825585222) (lf 100065692762246)) (node (lf 9224227824150015983770) (lf 138546787237918) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 1107970729880502284) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 7969885229540465754124) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3375437) (lf 17181081620) (lf 1597587)) (node (lf 127005875364007) (lf 9297969740255699828752) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 810742496161595436) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 91269867372582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3359103) (lf 1153055656032239652) (lf 1138699)) (node (lf 62125695688721) (lf 7527082313574408159256) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309199059) (lf 9298077846437966217268) (lf 16309199059) (lf 16309199059)) (node (lf 131957436235950) (lf 16845946950) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 12214255651) (lf 118759604551736) (lf 1204243)) (node (lf 135802102669463) (lf 1135001672419213342) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493337) (lf 131948912230478) (lf 123709622493337) (lf 123709622493337)) (node (lf 7852466233) (lf 6789077433839769534472) (lf 7852466233) (lf 7852466233))) (node (node (lf 3825410057) (lf 5772001347) (lf 134156391448686) (lf 3825410057)) (node (lf 16980091061) (lf 11543363628) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652184) (lf 1130531059349127182) (lf 140752589652184) (lf 140752589652184)) (node (lf 3408153) (lf 91268994875406) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 972859988790083606) (lf 13221568645)) (node (lf 1417261) (lf 9298239956233342550032) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 9298167914032467279916) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 140748629696550) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 878307490117713936) (lf 17181229094) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 7822284261949826400280) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530437) (lf 900819986804178998) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753663525096) (lf 15570526312) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 83418980840614172431630340) (lf 16912769148) (lf 9076897063737167347768) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 98961818288158) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 1130511267736879112) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 8560172030501967134728) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 972861642219094152) (lf 6346364587667236257808) (lf 9003083094431732973676) (lf 972861642219094152)) (node (lf 4362543153) (lf 116560312827956) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 10403086356) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 7969885230639977381902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 134150485868566) (lf 4765048839)) (node (lf 1062952877763674276) (lf 98966247473176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 900815588220796974) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 891813891691561016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863553039) (lf 1008913529116033048) (lf 1071964470836232240) (lf 43433863553039)) (node (lf 134702322573461) (lf 1008889885857792024) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 918839882871832640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329169461) (lf 1130538760896692312) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836387863) (lf 98966985883700) (lf 9076870048736472842308) (lf 47830836387863)) (node (lf 1414164371881738282) (lf 1008911876090232862) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389369941) (lf 1130493675819008012) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686273) (lf 8781289767206029213708) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6510092319) (lf 918813493921300496) (lf 6510092319) (lf 6510092319)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1044920335768289302) (lf 6778560549) (lf 6778560549)) (node (lf 3309873) (lf 6789077440436839301140) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 8560172037099036901396) (lf 1138821)) (node (lf 125906229436549) (lf 8264916043329066860560) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1130522264732368932) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499207) (lf 3408249) (lf 9002893903664964468772) (lf 110510650499207)) (node (lf 131404458746023) (lf 6715398552731947221016) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097415308) (lf 8264961099116549947444) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 1130522266879852612) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175854089) (lf 5771911198) (lf 1108013059601662000) (lf 26939175854089)) (node (lf 30239992635415) (lf 704542) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 9298113886230101524552) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577872054) (lf 76974940848136) (lf 16577872054) (lf 16577872054))) (node (node (lf 31337759301653) (lf 1008913531800387648) (lf 134154915053656) (lf 31337759301653)) (node (lf 532541) (lf 1135023662652096542) (lf 532541) (lf 532541)) (node (lf 6375989279) (lf 738675560569667598) (lf 6375989279) (lf 6375989279)) (node (lf 3326217) (lf 134149814779916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 8781713109969049321492) (lf 1409359877)) (node (lf 1035927981061849222) (lf 7822284257551779889168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 819749695953223724) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 891803996086911014) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3473791) (lf 140748628820006) (lf 11476770955)) (node (lf 11215908654132681342992) (lf 8264952076524132401176) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 1130531063107223622) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 13422362659) (lf 134152767569976) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 918829986595848222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866671256) (lf 9298239993616737894484) (lf 123159866671256) (lf 123159866671256)) (node (lf 1693418338862694456) (lf 9002686722688942260232) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 84628054252196339615170568) (lf 116561319477332) (lf 17181868148) (lf 84628054252196339615170568)) (node (lf 532543) (lf 138550008840236) (lf 532543) (lf 532543)) (node (lf 843843) (lf 1098963530759962638) (lf 843843) (lf 843843)) (node (lf 3473693) (lf 972855590743572494) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 8781478923887937257494) (lf 11074183301)) (node (lf 59926672416781) (lf 810731499300306968) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258756) (lf 7379517380278345973806) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 138001997414448) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 83567380250648) (lf 1153056755678101542) (lf 95117487743109)) (node (lf 29140480991253) (lf 9298023787849274884120) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510599237829) (lf 100061330128950) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662547) (lf 15973179502) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 918841537910636588) (lf 9076689904751377694788) (lf 99516071190661)) (node (lf 106115288719513) (lf 864791188308672542) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 16845438984) (lf 1826971) (lf 1826971)) (node (lf 139104664527037) (lf 118756383326216) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269907) (lf 7084234350616960499728) (lf 1153056760912593012) (lf 1269907)) (node (lf 106115624304824) (lf 105565330604086) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 1098963531162615828) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 135249460641806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 8781623039076013375510) (lf 13355786375)) (node (lf 1062952877763625100) (lf 112160387203096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 918829986730311726) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 1130522266074546232) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81604190059559036492267526) (lf 1135014318682636312) (lf 1044943972181000240) (lf 81604190059559036492267526)) (node (lf 101716973625493) (lf 8855392002071987912728) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 954868679756595264) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 1130537662458789992) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 1080962874132160564) (lf 130855172161606) (lf 47832447049751)) (node (lf 1548443) (lf 109956934729758) (lf 1548443) (lf 1548443)) (node (lf 1024093) (lf 828747552983023628) (lf 1024093) (lf 1024093)) (node (lf 141304157569216) (lf 6789140486433576091660) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 532497) (lf 1134986279256309776) (lf 532497) (lf 532497)) (node (lf 97926090784102505085681668) (lf 13422411848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 1130534358420930582) (lf 15638241445) (lf 15638241445)) (node (lf 3522869) (lf 9076473705580984451092) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 8560181044298291658772) (lf 1138823)) (node (lf 1026919682161262724) (lf 783705505234534416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 131956428636256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1071946881670430756) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 3219847) (lf 129753378816036) (lf 110511187370117)) (node (lf 1071952929991475342) (lf 783709903281045528) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339946054) (lf 9298023803242437673012) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 1071964473856475204) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 131954482479134) (lf 1108019656671526960) (lf 3288473613)) (node (lf 101717107957927) (lf 810742494416699422) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 1080976068271784012) (lf 5973401625) (lf 5973401625)) (node (lf 7986913385) (lf 78074452492296) (lf 7986913385) (lf 7986913385))) (node (node (lf 5972893719) (lf 918844280247222339) (lf 130857453863016) (lf 5972893719)) (node (lf 8389107765) (lf 1135030259721961502) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 828747553117241358) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 9076770938758344933388) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 1153055654958497812) (lf 2483134469)) (node (lf 3154468875) (lf 8265060158517142978576) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 1044926383417786406) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 878285499884830736) (lf 108862791794726) (lf 7453250302387237781643)) (node (lf 11216124835161333661712) (lf 7379517368183718068248) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327403610133) (lf 9298167918430513791028) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792662171696) (lf 1130534361642156102) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 8781623057767711047736) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1080959575597105182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 698134917183275016) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 9127198728) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 131948912230467) (lf 9003056061838852423768) (lf 101715094462601)) (node (lf 4228243487) (lf 11677581358) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 738675560972320788) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 101164599672846) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 8560181045397803286550) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 918817891967811608) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296258696) (lf 8855256906177794457646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478797) (lf 127553751547952) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 774698310208405636) (lf 13087473688) (lf 1062950674377408560) (lf 774698310208405636)) (node (lf 64325255864341) (lf 8855337958876459368472) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 8855392018564662329398) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 16510050422) (lf 16309182643) (lf 16309182643))) (node (node (lf 810731505810817156) (lf 1008900885470511148) (lf 130855037943876) (lf 810731505810817156)) (node (lf 101717040857240) (lf 100061329932318) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056395) (lf 1098963530357309448) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 134149546344456) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080563215) (lf 684626313969074192) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922744) (lf 123157516910646) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 738675561106538518) (lf 7852597349) (lf 7852597349)) (node (lf 3375405) (lf 9002983963562884136974) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 9003074039953478221846) (lf 11208417415)) (node (lf 61026184060967) (lf 123155503644696) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939107644646129676) (lf 95663283617838) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 1130534360702631992) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387271) (lf 95668450738206) (lf 15570108464) (lf 96216999387271)) (node (lf 134702322458773) (lf 1134990677303279640) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1135012667535769664) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 1130537662727225452) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84023517546408279781031942) (lf 107214598225974) (lf 8560262136579375169606) (lf 84023517546408279781031942)) (node (lf 1564827) (lf 112155958018078) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 16845471756) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 9395634188) (lf 3187075) (lf 3187075))) (node (node (lf 10625756967207314849808) (lf 100065222246416) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 117111747322053) (lf 131954818023496) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 747687708499165220) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 972858889278455828) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p37657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cbe88091030d6a43fa996c1f103ca29a2995c3c724b94ca688290ff0e5643f2992c3eb0af215ec20a45af83f24c922d6c5af0a8e16b245dc8bb10170dbc40a880aa64f0c7445a87fd91361ff2992c1f103ca299a991c5bd0d514c860fb81f103ca296a98fc11902223dfa98ec0b501c14c6e0ec80e0a63312bc3705317816a040a969d2d321fd4a7e175815ea53b4a7494f53158412090c0185313a5ce0242975c06525d54c461898228a61f0f1c1eb530d84f21aaa8e3c619229f0f9420e5143a29e1cb43959142a29f453c39891c6a6170b141c753098e461c8489e530786ee0e241365305840e189c2ec530387a61dda980c20303360c6404492ff84524bf6356878ea5f704ec25a52f98c4e01d411a4a4b80e204a2517ca4b145e1ba45164a4b8dd61bb452552f7899e4b4297ac08d0f971f2c979c89f0f211fb644987eca5e318d411392ef8d5a21ca976c89d0fd14b9695892e501194bae1f2841d25d30234973c82325cb22743c748af915e22c442052e383d2279a970c021004e040a96fcedd0e3e3b8296ec24105354b6e74182db1bb14b6637586e9179d4b5e26292d5914e211644d8844a5a7441438f9106a5a30fac22892cf809e104a966c5d90e7e1b6c2b152b187ca080c3e9882304521c3420f44d18bf21b0c3a7868709a2122c9588688a597113c31d52c98c3618f244cc8a70e6e1e1e3c38898a58f0f8c1fc52c5913a208a961c54f0ac2123a960c31317b14afe100820ea57b01cc05252bb823604847bf4fef834a066c0d78feea573272c0f389d6a56f077c4f352b585361aaa959cdd3034a064c6ac80731bdd350e9598d4303263502959c1a5033636f2445c61b0c75134695a86c30bf21d3c34486870eee1dd41d485a309a20dfc2b0848f01b60f5c91986fd0dfe14bc1a981d70dfa14b40c487171116081c31385d9004a08da445c0ab1cb23b7c6aa8deb1c76048418c89fe89a31d3c36187750b4616843bb83a90bf21344247855f021248cc445921b04824aca268c3a90bf2036c24282650dae1bf437f84d10ac60e0495b83d68daf1cfc36b52b785da48641c7873f0dfa14b405586431da2396c7498d57024210fc50152b58d8617e43a786890d0e1ddc3ba83a90af64ac42d382650aaa155c08492331116486c959c6ff05da0e3a958c77707520424919888b2436090437f82f904d91b5e36b8562a55f1be43ae52ad82660582073c4650ace11ea071c0e3002e039a955c57f07fe123a954c7090ec54a9e1d186670e9547962b9866123c91d7e92487c087c3160c3af41698e7a1d743af86d50bf217620b1c163003205a21efc205009a180417c821e815b0f841b883de815702b400a80aaa54b0164207478380261e0c3c052a381024962950d1e110c14a7e88590dd0e52445a94ed29d21b61c9c889529d8e621c94872529b8bea103294cc207065608da94bc5e3041d4a563108236a52717cc31e52918c521b541978718a51f0b341c7528d8afe124a945d28b225e44c43929138a5174a2c8c8872923454a2e398872723314a260138186a50f20641fd528587d6081402d80309b6b09041364db39b6a36cc2b15283a4fa21d2940c60300b6104293fc85f103d49f644f87caa4f71b5438c52798c3e49ca3e8c135071d1e163c287d0817f076405f5277817a040a93ac3ed084949ce1f68426a4e31894316829ca4d70fb493551f186ea0a8241ed1f1107949be32786a6a4db128440e88a0a4d718b421352698c5608da933c2070471499609c8184a4c704cc0c2526182a60564018525f8b9e1bfa92ec2410541496e2bf84e6a4b318a492bc3ed085549561f6862d08551e7e449879e90730eac1ee481d916220e23d4c81d110e1ea243fc89310fd494e36a86fc8fef15ec247478d8f1a1fda928c57d075e493e39e875ea49b227c40c481b8c5a08da006c00d0002179c33483f910fe224c40d4849916221223c4c7891079492e4518862909f219c42752498f0e2132923c81f10be1f3a922c3a924291ed63fa889b0f69490e40c889f10e949060ec8102a47f1bac1cf8748a47b193c344523b86820f5a91cc7f51136229a91bc241053948d630e863a8c8b16f438a46438c8616f432252338b92173c35352318b7a16fc353522f8b2a47a2916c78b115548ae3118714a453186c3215227a402198c45486bf111f1e24447520187424802912c7672447478445052219166487e451920ca43b165434a8762a4370ea41eb520d873a483290cc35923b9485e104820b071d48561208272a42711ac2b152118e7a0ec43428760a41f01c40538017020548362bb86eb0e911ece45287b2a4170fbc1f88562a413144c25584c8a40f12ac2825205881600c2901c081084d48062bb86630e9547fe16291fd84820eb41c751fb875a09ca8fcc2c3063947de2bb8748a3eb056c0ea51f38bfe104a357c7c90d5b22743e941098d5a171c3574107820e007c084481391760f443c688128fcf1e343f3486b8d2e1c2c3b2477f8efe21ac2dd51f1912222da8f7c76923db0a2c45b87e591221f928f5c5990ed147a634a876891170f1c3bb47e38516222c45887e2a3cf04cc01851e58d7e1d2c44688a3914a228a3dec8b10f79478e45c87c390ce1f0a8f0c8b1115d477e1b98336a3bb0e9c1eb51db875a09ba3dcc5bb10e62274435478b8f161ee28ecc4690919) (ReplayFast.packedGroup 6 0x4f9636a874f0df94f8e36390a6a7c31c641999040847342743a88238a7ab09fc845475587c600ec1fd9397097a1d5485182fb1ff14cc6124838ea5e7111421352e7a5e62062401c03b272d1d5601d83fb272e12dc85185f326611d4630f925689c313843a886fc8dcb080c30b83190451197630f83ed0892109a11cd09f213a42641f2806525ce4f3c04687970f2a203442f882d0fb608e4186864b210e1974847832d065642949be90408cbb427403293cf011a1e5442f87db04720c3432590870c42197430890a1214e1b14918863c8cbb019484e93cf011a1e5c406882d07ca1d54820937d03421e5442f87db04720c3432590870fde200c3c8889f103221b4852909d0c42081c18683e5046a09e4845931321460f3c1a882bd056e197437253cda1464c4e36a8712917b0f3c1a846e58dda0b7c37283fb1ff216ec84a93df117a17d43ccc05926251d5603293cf011a1e5442f87db04720c3432590870f2e203441683e527aa429430a8709083d1c3e2dd86c52799192e1018619045108e603293cf011a1e5c406882d07ca021c11c904126fa4f0a11cc79510be1fbc3c8889f10321e3c44e8239211e070c325870f210e193631092988c971e5442f87db0f2e20344168791113e1e0443683e50c3a4f5484387190316080c30c91c70da2009c09785bb083e089c84580130c92192c326858f04f209f47d684a3020a20ec09688a501821e64059423987ca1c5c852861525621c8c84390a30be6422c1e78621040e422c11c8279057a0adc35986650c761d541fc9094a7bf12dc26e83fb21294f760bc8013015e03cc0858faca7ab0ccc38b53cf806600ec01b93ce8e1f429430c820307ca1e443cb8795113e203442f886d105a1f6c20f8229044e1c3c13c85bb0c8e1924850861b0d614f3e7fc909509ba0fac2fa9313889e104a97fc20303420c4497f8090a5cf4264032909f21364f548479313210e081c3109299046e410419681a3214a024497393c8a627426c84c806507ca18649d0931321164f54847832f0c3a18641018065036202443ca93cf10be1f6c113827f27b742849ecc6c5214d4f5e13e8226a7ab01941f281b50e521cbc04890a7214a428c3cb87950c3a17cc36a880d10be20b43ed93d3210e1c64199904109ea107c30890a10d8a18f29e9c2030c3208a41868718a627410427a81a32626107a9e8c27902154f3e30c820307ca1e443ca889f10be21b43ed822704f24f3a9d0d0992136019485293c9104622743c793a0a79f1c642e786d10d5616ec9e6c64921411c7613c849d0e3a42829e5c05125594f261f2861509e6107a9e3c20320821f4c9b19385278b0c349e1c71721494f0600a80250bfe136c20953bf89ba05829ded24d10494eee406882ca773137c9dbc2fb02c94ed642f87daa76706440e581c521363fe427a813127014ec62a9848c8cb7080c21883e30c6a1acc35a90a1275e1f543ee889f101a21b440c882d07f24df432d90a50b76188c3688712a75f080c1149385044e0c348528279275b188c91593ab8b9e1aa29d4c03b07f14e9e1018619086e0f947d681b1022a02443cb8795101a217c41687db229e107c113849d09e609e485090a50e3b188c38e93a58b9e1ac2004d2c510e5001e03f90870102426430c80791f5a0004003800904fa089c3ee880d105a107c279818927470cbc85253a1836202429cfc12121154e7613f8226a737173c37e539787c617ac25d83fa8eab422c79d8279085a38547098445089e426484d83e500ca06d49cb90a10c220f3c09080910f2e1e54406885f105a1fbc20f914f057a0adc279849d0d6e093c8528fad213e429c38c8295051e173c36e86890eaa0e3a9ccc2df029d4e5e79d909b036a019484582991f5a045c0488797101a20b479d806507ca426c9cc841f0c2a4e5a9ccd09b09e64e5e85287150daa1cbc8515395a62e3eb2967c3ed088e4b3a9c9c08324d54e4636a85ff0bb14e3e25e83faa71b017c7d6538b87c601b421884ff27134df49ad817ca70f17fc26d92d0a3e70fac8f9538586324dba9c1c7310e56423c17d90a2a7030f9420f817b26b74d6c414537f834613d456d537d8c2a13fc20f537b90be1e529bcc1c126ef01cc05453758c520cf603b842886770cec1bd833ca6e717cc32053718dfa0b24348536f84064d8a9b6c20304fa089c07b87d726d7224c3d15369803200540c25367802a061a9b2c203044e4bf404753638c1a01ac114536187da108a9afc2030262065c188822926bb05f43ec935b910e1eb29acc45501550c2e03e8426860f0c2c1b983069037020c40d418d831a327c1d18c2a831b0e641c98395186906260c6802103114d5e102805304311c16099815e8e0315e429685a68d231c142e087008d1b1a442df868ca6ab15f43b685aaa6a722a43f0c8910fc14d4637586ed1a0d4d3e3bb85aca69b193c3545227856a489a9a5c0b501bd4d2636a86fea68f1b542ff86fea68b15f43bb432986520c8c1c7534387920cd27f1c5d700613f0e7f18fc2a68304cc0c3533f8b7e1aa27e1cfc11f861cac7e34fe39fc61cc43968fde9fc73f6c3978fe2a67b17ec2458690a67706cc0d49008a673203443d53378bf648f285fc60b0c1a42fa107c201007e0964107531fa63e3db408f8fb4a66b02d408053338e7a1de2998c6d50e051c5e38b85c90e35)) (q (ReplayFast.packedGroup 6 0x425441483f7037e028c00c89df0a5713cc9d1818a87ef426c11c8f3b21320f94820806d09ea4e241018619083e209444f88190f0214ac0518033009601247fc8f79026212f400980c507ed14ae27a83e500da107c411889d10a607149d98ff9097a07a42955389a132426c82084f500da427411c8f3b07ca421ca2382070c4208dc0e2830d065a3fe48528131271120a684e82391e76426415d801108a6425422a909b014220a4a25908b0c9a421c30c806f1ef201041f2944f06be510c17d93f12146107c9de9396a89f01bc19793bb214a09fc9e490a1104a227c40c93972146429ca26c5f30d8a4b22a25d09d04723cec84c82bb0022028422a9447a132426c82084f514f920a684c82bb00220284229909508aa426c091908b1f5a01a441490870c3209f494c9041288e4eec1af82d32896498c7fc544b80d20f9402284bd272e428ca25841f104a208c413889f113a224c3d388530f46053c295800f03d203daa25c4f3214a187493d53bb8c32080c186832f045642943ee93bb2791511e30c82031f5a01a440f881710be22743ed882304564f249e2529980d20f9427a81df083e4e04413800f11261e8c07b48299f5a426c84c86212532410427a81df14c900460088829014d00460089041037e5026054882980960124a2140118022421c30c806f10523de4a0480a90096510ea038ff8a8130714a04486d87d6104a414c049024602a47d6870f83be4eca008c64307ca081c3109299046e19049b99041061a0cb42ed85f1214601b4852909f0da6185427f937d104a20a444f888710da1eb40be80110e1e429a15dd08f0576510ca2354498d82427aa23c1910152012ca22c1a71ff1510e22a81b3213550ee9da841e8fe3192c323c30d03150aee84782bb0bb6191c22a8453213642542f387f1213d50be07c936ba6d6209a3f8c729214e4294363943c8c8f423c32086210c3a421c8528313285e50ca15dd08f21320f943f882bb208250bc22a8453213642548458f792876191aa20c5f3287b187431e464791be236c3978729214e428c85285f30daa1874a1e863d0bb2207c35986c70c8e217c84f888104ae11dc334542fa85e280c04d8a74a87f1c8c851543d80820fe41fd8477096e4f9484f543b837250260ed8ff88577423c84c83e502d601b415d90870c320c44a198455213613d4a04841e812718740495433a11e422c1e78bd928562f92a12d343079213861c1829a8577426403687f11ef2423c1f282070c4250a411b8235212a0c3415d8455213613d4a128ff908aa426ca1490950c423de439787292146429485385f30daa138431e86c72116427c24b825708ee2eb41208270857750a484a80410c42081c11a827907ca190c32086b30be2427c23b83f9103e217c3f7908b04ae0f3c15d47f1a132012484787f1210e080c037861928664104a17845521361ca439790a5214e428c30e85f30c7a1acc362908b21420f3c13f9439844e0af4976d2ed0fa550be9bc942f21364294397861d26e6428aa1bd22b214150d61ba829aa867421c30c806f211e0f94a058311214a192c30e87dd101a20b420f84f521361154a18c6410b821c4aa15c3c5066a0dcc1eb47f18092081c31082370fe2410419990a5285e1154a15542fa6f250ae394909a8fe31884103823504f201b4a158455213613d439790a30be618f484583cf07ca1acc15e87f1101a20b420f942d8c224f6aa15ca0302463eb40ef8b0ea8531884a13c4532801509602284bd02620fec0be8817113a1eaa11cd39f0471508e188822889130fac02a8488a623137426f93112129508617d8362a83f0bcc175838ea83b4f249da86178406185aa0dc6490cd1506617d8162a82f18f4a0ac643282717d422c54118962158aa07c5cb0b9a00c2a06c321071d502e1f2831926fa502632593b5a76a20aa9fbc1151f594fa61f685f100aa1114244c48b0821120e24484830ac54f8e2fa93f6a7c318641f2830d065e192c82087dd09ea2034416841e8bcb130c8514239a13a179411c53d3a7c6427a988c5eb21454b9603293c88bcb179498892e4a5e71b641c752e58b62426403292e525e54e8693790a0a69b1b049a652f38bca176c9f445e5a13e179c84a83eb0bca187c97945e58b62426403285e525cb188430e9087214a4e849e792e48bcb019484f85e7212a179485185db2812426c9f08797101a20b49e490a50daa4f4a9f0c1b101214f4e2d985b10f2e1e54406885f105a1f6c20f93d309ea4f84843540987d6113c26d879908263fe402a940783b63de29fdc1a30c2a4feaa02c207046d500e30f8445280317d432053ff89c60bec38153fb80ca0f9427a841f104620a444e88870f1e1eb49fd53fd834a3fe29fdc08b000a05f234dc02701c908e684e823926221a6a9fcc64f21414c4630f85f127d1185e30b931081271ca485240918122000404953f7888a18ea9fac32d046d4fce1f1803b07f54fc627a904127db06ec93153eb8d8249ba34dd09d0d3608e23ccc3eb0f311a6e84c806527d6421c30c93ed0c960c3434d93cf0e2e4e8234dc619040601949f6822704f20f9404692eb0f221e3c44f889d10da4ac4852861d27a6173c36885bb0d3642849f7c6c10d554fb603283e50fba1f4c406889d105a1e3c20f8091011a147c9e7909aa7d717c431093e9a7c618f29f3d39b0d0d) (q (ReplayFast.packedGroup 6 0x3cec002842d213a421c845806f272a1f4c44e87e90c3a18ec2098239029d104e359810d02463de41e782bd057e09fc12b94492141053e84e861d01e6421c037908f20824e543ea889f0f4e3fe40cb80450262053ca0e91c6829f4104098908f032e12dc0a782df27990046843908f211601bc002842d213a10cc84a864307d617d435986410c36187485090a504fe185c3e9889d0fd2004420983cf00aa0af408e8f788e1f001484e8437085e3ceca14909481e74274310908f000a10b4079909d0c42001421694308bcb13743cc41a1916220141b740118022423a079d0a526e650fa008c4db287d001e0989398800b42740088005034201f47d680771e7602048208083210e0174012908b0bca426c0d18117000e024418c87910f2a429444f885f10321f6c9b285b10c261d54850909527b203ca2f2c4490c3e108a0d0c08100ee020c79d805d00fa3eb4843908f208206841888007211503ce30f93e2800f080c08b827d01224bf411240058022427484c8005000e01d484380711f5a422c13e861900e6410402e811901e6426c0cf929881e7422c7d681192082077c13e86190e1e080c22a8a5d03263fe4079822b061a0c64852861d0c82170438a40f387ca1f543eb889f112620643d180f700064e8c29c408ba6224b4484a4007a13a00440028f3b01e6421c84c86190bca022c003908aa73f0eb4184400780f23eb402e811726ca1f4c44e878f011a4f3c003909aa6cb080c9eb408b9e7641040cd80f320824264843861907ca0174045909b09ea107c411889d0f1e422c79d871d82420242045cf3b273e3cec9e780f32082179484c90870c320f9402e808b0f2e1e54406885f105a1f6c20f805d0c9605dc52845e58322426479d800500ba179403c81c3030606ec7d6909b1ff2045401b808b0f2e203441693c92785179684c80f3210e3cec002805d208217949cf8f3b213218641f2909b09ea107c411889d0f1e064404845e583224f3c04781c91ff24f3c82083e50f221e5c3ca889f101a217c40c882d0fb64df4852861d0c960c3493d871921461704320844f28764252175c5f50be6179484a40f39e76001402e802300fe01ec38e807f20824ecc84d807b1f5a0014310909900ba008c08a84f503463854709936501e6000c7fc93bb06be0d8411982eb05e60f1c13c838f0522428424e942f0b714eee186832d27f642929d9c07f2082066c00293cf00f63eb403f90410c42426402e8023022a4d961f28e151c26022c3cb880d105a4df42dc90a521420cb41af836104660e9c1e38291071e0b2438c471d9f5a41043108f3b21321c74a0b811520823cec7d6871d21360644310812b26ca0c341198279285a4a629b2d0411f5a077c9fd90a5065a27aa079c037026203cc045471d83224f3c0e48ff9022a04c404580f309fe06d6852817b865a1c5a002d099000a01d48438619211e01cc82083e500ba06d40bd807500e201cc820908f08aa0674843908f20820c447d68abf211609f4a128a9a82f701d4039809902f506d684d84f5276505ee843908f20820c44a194005a11e426402e8f3b0e3a05ec84d81b5000a421c9b2904100f23eb408a80792132426c79d805d01221e5442f87db0c960c349d3536589ea4eea002cf3b00f63eb408a90991e761c740bd909b00fe410427a807b1f5a423c0da805d27ee00140ef93810c224d929fbd0991e761c740bd909b00f63eb484781b500ba022c3cb880d105a16e49b2d0a10c424f64a0b417ba11e01740bd807f00f2421c7d693cf035e18649b2417ba79e423c02e904127ee05ec84353f7834250220bdd08f208206849e783e500ba0054010807b1f5a0454045879102f6227c40c93a302c14f7e2f8864f0d821a2a9d1d31127bd471e85189df85be130c0a745b98c2212748a7417b9ff204c403d8fad0c42423c1f2805d004600943c88797113e203440c87a7105a4df485289df089e4254a2184b707f6053c16f85b10bb6179c851914f213e1b5424e93f90bb103ce3c7889d0f561e5c406882d0f22227c3c083e5083e05ec20d85b901e6004a4efc62126e60aea38ed09900ba4e8c03f80790306421c8478f3b1f5a4fdc84d89df214a18641018191022a02443cb8795101a217c41687db238e1c7411353f78c3206449e79365a6ca09f484553a39e76426482093a327ed4eee1f293baa7ef4264847904100ba3cec9fb908700f6511e8208fad03be04ac4f354439ff25074851943b8bd6130c1fd541d8be61b5438186fd0e320b141d78300a747074c0c8908f00ba4f3c9d190872813023c97e9394a7ef186497f53bb8c324ecea1d9394a74701ec9fb53958622192a11cc1c700960292008c011021a422c08f8119272a3de2008c2391e764274008842787da187c2268426a713081c40d5295837202a2277c207252913ae275854909dd277e037941c905303f4018452b83be3eb215dcff9211e428c18382df1559004684c82391e76427415d8011032220a4820864d210e277c22a84532136425429580a3009606a47fc452b8c3201bc0c883e5013a06a47fc81330a56107c412889f10324e247bc8041272e428c17d8704a71301bc091908b1f5a09f49dd818a93bf0644a044853865e1c248524829905211540cf909a90530644054804b07ef064c7fc4011a13a08e479d82bb2132004422a84532136) (ReplayFast.packedGroup 6 0x1421c80652816429401b808f0f2a217c3ed864b117b0c3438b4889800a10e40cd8a74910b3cec84c8827000a18c4442845b035e001439687272146429485386d50bfe136c9f286fd0a6e427c3b686bb150122160028439035e29d23ebc62b27e906d6400908f036a1f5c82041b59e76066c400908f21323cec032800508720f94350937d0369209e79d8065000a10e40c886a1104e1e5c3ca878f101a217c44e887b0fb62214843864b061a222484781c3278d222630b93c2910b001430583e5083e200484781c3208213fc85288818c560cb443ec81f24f618d42ef90a290531c9c85248278322001421c871c903f001435986bb0d724e8484f4801800a1cb439390a3214a1fc636a87e98c561c4a3ebc32b038606223d3c03b10f2217c3ca87a5824202323d1c005088642542f0842d0c1218d438f86b30d761ae485390a3213e42843d0c5f90f33193c3a786868eab1e5c99c86348e1f4ce43cb46a1800a10e44118669913a1e3c38e44d38d7618d20ccc00508720f9425b84dd2622425401d83fb25ce023a0bec131033205f2008c1c50021108e97e80888843187c1a8c42d24e50cf6040865c856f134c2b140fb87da480a07cc57f09d1024e30f800787da0cf2002c005213a001c30f83ed085a108a003c00700ba42641f2909d01263cec039807500e241048438fad0406186407c861b0c3a42848528287093a13fc18c82b681f3422c0498f3b06a242740029099284e4254217909b03964d64086842d0c8217c484f8643000e01c47d68075210e01cc820805d27b609f430c820307ca127407c88851112224c40688270fae1e94210822b02ee03ea1a8d099000e024c79d8075210e18640388fad00e6410402e83e5213a423c9ca87dd101a20b41a8861b0c3a4284852849d09fe10821a8c00700ba42640498f3b00e6410403a9087211e422c9ca87dd101a22240388fad04fa1864002842d213a190c32085f1213e4f6c07cc49d0c921adc3504093800e017484c8005213a10dc219909b212a4f3c0078ff901f21814310861b0c3a421c85090a50406422c13f8093044e41043e98079113a3eb43c7811706a103e607c90988bcb227c43e42b784564ed42104007a1320014216909d000e0adc84d8437085e1c3c79d9095210e013ca13820300de1864054861b0c3a06440df81c5214242948208ff909e604c418c817d0f5a221c3ec93d504550bae44e87a0856f0f94002842d213a422c15b81cb0c8602bc05486b31ff2013c02490951ef20bac30286210c36187484390a1214a080c13f806f0e1608ac3ea889f10fa4f4c209c2570bce11dca0d42eb800a10b484e86430d6619042ed85f1213e095c23b82eb103e217c44086690c924f6a15bd08b000a427479d806508664f3c84a800f1ff20adc30286210c36421c850820304fe089c3e9889d0f1e04841a8c1a50111024e03281950262024a15bcf3b01f34274002842d086603e20bfd2ed0571053e013810a81270c6427f935d0c95001e84c8007211e426c84e8093000a10b484e909b085e03e6a00909481e7080ca1c4007800e4262057c1c70023012c054400f8bea1792003c0f3210e18640378203211e0f94002842d213a422c0088f3b000e070400785c30b8a17c484f814f1f5a09f40bf82270faa1f4c3eb889f113a224c40c87e90f461d5415b82eb1ff204cc0258031015e03e424e923121410bae2fa90950bb60bac02283fc856f0f3c15b86650579053e84e800f0be2427c2fa90950b8a170c07980111e76001c0e090872116001421683510266012c11c814f0062043409187d5015e3de444f804104ae11dc3ce80ce86a3427400785f30bea001c07980111e76001421681c10a7214ec2bc84ed0962061a007c0f300223cec00381c1210e423c845861900de080c002842d213a003c7d6827d044e1f4c44e87e902fe1d5431d861d0312061c09c8337078a0f241e78a99268251120bfc10d022602940248f78801f03cc0088f3b000e07049a0800e829f01bc3f8400f81e6004479d80070382421c847908b00de0014216909d1ff2003c0a790a50626185c3e9889d0fd220040bf810d082618ec1e781a70b92186c1a890a10e460b4c13f90a721461bfc15e874f0d6e427a0bfc0a50092501a0a7c1c10c3a14e429d85790e261b5436d84ec801f3fe402780a50246501a003c0f300223cec843908f2116186403783e5000a10b484e904106224e543ea87d30fae1f6444f889d1126221c40c87a710021e8c3d6814f0bb617d42f985f1212a428c84f80071ff208e408687991f5a09f40ef936d01f6003c20c817e900b095c23b80ce8f33048c7bc819d079e010423b83510dda0ff2003c5f3214617d484a819705d60114003414f81e6421c037908f211641049ca87d9110e1eb43e9889d0fd21f74406882d00223cec30c83e5000a10b484e814f214a0cec27f935f08423fe40e3804b047204343cc8fad04fa12743aa888b21411e661888005085a4274209863b0b96173430d819d214205f413f812f10522a5a0a7c0f3210e01bc847908b20824e543e9889d0fd20014216909d0c3a18ec0a78fad04fa04643aac6b3079e0af20a7c005085a427430e863b01e6421c037908f211641049ca87d3113a20043f4831100223cec20982391ff2065c0a79095270e428c16f88bc829f410484780f30022)))) (q (q (ReplayFast.packedGroup 6 0x4c438b830d06464dbc3ec88870f5a05e429c853b09ae133c2d08563027e077c7d68071017a00c42eb85cd0e2503c60cc82bb2136072c29590871ff2001484c860b07ca107482080f12146177c38f90a521160fec40f90a1061a188c38d481f800a177c0cc8a7526de11443ea9095113e011426192869033188c38940f181e2422a3d5c0050c16196e43d881e81e3502c8528131000a182c0cc93870daa42542f0804501e20c34a1b83fb84061eaa078c0050bc2502c852860b07ca4dbc07887d50cb6227c84f88190bf2429c1fd84b727c910760cc909b039629f420e81992136072c4298a709047222485247ab84fe1ae49784781a5de18d220ec30d0e1a4f0a078c203000a182c1f2819910ea21cc44f889d0f021eac3e98823002605e4115841d01e209e49ee80711f591e9e027845126f114ae15d8005033201d43eb90a524f6066415d8075213200140e5852b085a10c4054804f212914ae0cc82bb039601d43eb90a5040e3fe400290990c163854709871f21464e1c84a84c1208204c427f938127160c34118835f06c20e9c17683c7071e0a3c29544c1800a066403a87d7214a1c7c85181cb040e426470a8e13065608c411b835f06c2189c1d382ed078e42841c7828f1f5a12743858ac285770aec21443338e62426a15dd08f000a42640cc82bb086242549c387a6857714348478ff9000a42643058199253241040e082bb212a1784199908704061c9c85284b9117a08a225cc04507ca1f543ee889f101a206441683f907f6107c20e84c10972163c2328545104e1412199c199253241040028073211e20a4103833324d10aee0cc938708a20aea94cd0991ff2423c94c90871002423a94cc0050c160f940cc940b11ba1cb485287d50fba428c44f880d270e206443d90950bc2011432d83fb213e12dc40d90a6903f207c31a4233840e0cb43158232a4f71c9484d47d7840e1f5a421c8a51085498e35a8634a4070f8c2f0938e9ef30f947bc44298852426a84ec08324a93cee09b856295334eac3894a5d87c60fea46ec2030c1a508a440c8bd26dd2136087808c88570ccc21541998332422a215c0050e5a10aa40dc5f927c91e8e43e80048d430014395842ba4f6428a214c84d000906660028f3b033211043508a5d0f4610ac82080810cd2421c21487d3113a1e3c3ca8ff927da0cbc43e4669840e2372215c7a3000a11040d1881b210e10a433487d28853001430683ed153210a4215481b800a081c40d832d10fb1c948524795806e06b404746a1800a3cec0cc84410a1a18c484c845f0c16019452e86a1210e080c5fd84f509e64104852832f11023fe401b81ad011e1e5c3ca880d10be21ec3ed822704fe4284311887c910300142208bfb09e6429427a9041065e1a84843806527e201e49d346a180ca00143058441213a3fe401b81ad011e1a843cb93c9101a429443d8880a13b0014220909d26fe41048e3c07f0656498a84ec065000a182c1f28441032206ec35090411ef313d420f4a5d800a0664426c731211d10a63168625210e42840dac203273906664268f3b000a06d421f9095085a426c52e8ff9034a3cec84d81b5085a001421f9095109a29747fc803703321e8c1f6842920820204212442987da0484044879510be1f6c54c84290c0a18a431690a52602421a54cc005010601f484388851f59297626e81c90a71213679d8005036a10fc84a842d0332426c84783ed000a213421486291051213600293c10f4f1cb485141b59e7606643d38ff9109a423c01b81a503691e8e0318a5d040e421a0dac19921363cec54c88db14ea297404781b50f221e5c852889f101a206443d87a2836b06d40474a998332426c79d800503864104090806101221e443cb8795113e203442f881910f61f6c0da90a50f464e145019087025618b438e41b58c5206d48438207065a206a426c1ab109a410409080911ef242943148a990e3a4e327bcc72700092a6631481b5210e081c199881a909b001441481ab006e018404783ed0c5206d484380830855209e426889b10b11e9e84d8827211e07240cc8f3b000a1e9c0cd9041010204cc0c5830d06560cbc84390a50406183403182290faa1f7444f880d103221ec3d1853909be1c7c85147a3800a110c3d1909508e20f8c2f093a8836b0014306879510be1f6c38e81b48f4f426c413908f0392066479d88db0f4e29760318061210e410446ec32b10351e9e79d81992136209c84781c9000a29d422190950076178446e87a7011e1e4444f881907f211c43d190a50c521c747d6811702562732442c60d26c9209e4138199110a02049a0488583323cec0028727214a18a438e8fad022e511a413c19921363cec0de90410242511c38e80610c0a18b497f90868e3b01f492b45378bc2181c35c86348333066484d41b5a6ca3eb20ccc1b5210e426479d871d27fa06648208885211e06d48439099104e3cec0028631026614dc22d84dd00b2059417d90a311121c7c8524889865e1c5a29bc065000a10e429c84dd0a6e4254090803b01191c7600284390e3a14de03280050872182c3ca878f10be22743ed92b1278a192a0ccc885211e06d48439099104e3cec00286311112116c0cd800508720194a0590a514ba3fe40cc8a7b0a6e2a5c85186e9214e2a0c3b68a810d72207c31190a0952f1b542ff93fe94bb) (q (ReplayFast.packedGroup 6 0x17c4360863e913722042f0804510ea493452e489383ce03ca448c60b229d22160338884910f183411348818bc218d243ed3b50c9521ee2fd841090e32194321486f8d8a190a433d233103121963b980ac90bf22cc451920090bb189c11a485b95a6079c53343fb8c1a0fea269c5dd09a521663118a9889a3193c268485780be2212209c6b7082521561f5939090a701bca05483787ca4df241ac135253d20c638f93089057080494b48298e7a4aba413c591255120562fa92ca842708041094211840208421fec3e307f908ae101822a844b080c112441f87ca107a113c203044d106e1f2841a883b10ec20e40b3902a02ca3ffc8150ffd1f1640a87c48f7720543dd47d390ce1f4a411c86710c9203643388368f2f20343cb481f90be20aa404c89110691fd644d87f48f3722943cd477d914a1df2403c8a510611f6645887d88ff322c43fc47c791261f1a3cec89f0f39004e44e80128b7721c42dd480190de16ea2a2c8590a891f7642d85448fb321542a247d390ba15123cdc8570a890dbe404836e8efb201c1b740b38f3602ca009c77d00251eb62e786888f5718949b045b980d216e23d1c1cb26b1192e037864a8f4310dc972430b87da0c2a3b0c73f2631083e2f4820e8ebb0fc497d43e18e7a0f823adc3eb25491d661e3921a8dc30fac94d413f83ae04fa350c73f0dc10936104824c846b081c11a446f87de11ba10fc205043d086e102821a843b081410e4231840e08c2207c3eb081d10561f584148caf1d0432b465b8e7a1d72326c73d0eb5191e39e875885a3082c16844b587e212d210cc205043114ae39e8760884b0e948fb441187d61042206c3eb08190cce31480fa852b01fc326422987d64a02045c583242100261c1837d066d00161998005213200240379087040e01a47d68199045201cc7098e150116423c1958231052a0a3c932838f06be0e9c1b0408b8452001484c800900de022c84343518062172c11a4333800a4264004806f210e08a40cc81bf0116423a002c199045201cc1f680052136112c21240058452001439887250e56423c8529291214509de09993b6845306642958075208208a403690990c5a49cc0028647211e0664820822900da426422583328453191c0cc852b00ea0024114862d06a109c6138837504ed191e35081990c8e426c2958075208201b432d90988d430664323909b0a5601d4004865b8c5a112c9394647833214ac21587a28a574104843806b0012001430682030332191c2168447212a1784295908b07f64d8c85087dd0c4a203432d452ba082421c03580090a56426c1868319214a18a4350471b80ee495a323c06b001214ac84d819900ee49cc002862910f914ae03580090332135e225842980ee49d2114c229085112e608c92b6883b01149014323804e037a114c1990012001419180f1214a182420e90a10452421c1fd908a883b112c1fcc077057718949394229889601dc93540f188960fb49ba40098332001484c800901e210d4218909b212a4e1c851872d0e3e208c84740f180120014114908f01e2426c392882281e3422c0048229211e10747fc8323000a426430583e503320aec852871f214e428c9c39095008a03c484383fb2562428444e881710e60fe4269863508e2427c35987a087ef193c34340f1801208a484780f10322191a15dc229211e22240044229801205ac07880052132182c0cc87310e5a1c9c1a4909b21460c8c9c390950116421c114864b09723fe2045c2bb00090026078904107ee422c078819121320014004842d086a10c4295909a8013410484c80050012421ca0590a509ae176c2ef85e10116428c84a909b09c61b549c1870289af4264002940b214a03c430583e507f6428431187ab101a1f743258171083e20ac42f887909ad00260cc80f103220014004908f0856429438f87252146426c26f94188013001484c860b0e62426c38d800906460014396872709a6428c85290a7213e137c40d471b90021c6c84744898bf6122215ec3c923fd0a5e3f682bc82fb01d410392f90c4e0a4414b817c8e37066421590a501e2064484c83e526fa4104323c32b03110c8e0cc80050bbe17848519387212903c684c8199000a03c484d84350e621c9484790a50856421c9f0871681e303c484c8199000a071c191842d086214ae84a84dd0a7110ae03a87d6864703c404590990646421c114908f083a4104a0590a508562274439908b09af001430583fb0c6a42843598623275e1eac260c80d0fb910ae114908f083a4104a0590a50fa62204002441d8332071c025800500e604cc9dc90a30e3e429419793ec8453022c002860b0e5a1c9c85190a5214e137c36a881b213e08a482088dd0fba203443d86350d6a20648504229811606640e380050c1601cc099822910322274850887324c50c8e0cc80f1038e012c84c800500ea0c8c8208801211e1f5c05790a508a21c7c84a90a309be0bec1af8165061a04bc9c54323800a130484782bb8e4e4294315842a8453080c3e98647045108de235849282fb08dc0bcc31f071d022e0cc80050bb6178404540f1800a42647fc82bb01e21c948528717000a10d430583e5061a0cbc82084f502fa4d6c20f40f18a56421c15d9099000a426c078842d086242540028199270e428c853871f214a013c1f581cb1ff2385470988892082) (ReplayFast.packedGroup 6 0x1cda652c15b0dc60c12514d4b11a3a28a465283a9285e02b41ac8ca38b5a14bc0e187170d2233446518ccf23ad33466698ca71a36345c38581770dda420a652c3a9285e0f343a1857d249e19f466894a10e1602b42d68359039214bc65287171a2a51ac084814d207528a60f283a929623474a17859907860ea4a5a88b3116a228c3c380ad06820d64514857d0cb61b8ca628ccf8e121c2c66754c58e6e14342d64a2998020ea451454b58ed21d9c34b870b28d2315a68ec599078652c43b88773296a0d5c1ac8d1d298a1da43b386950e163332a62c8b3114616643b88773296252d41ab83591a3a0d041d481e51452329c6698ca1916a1ff41e1870b05860c740bb8d1a94530e942bb920d0e9628a432c86611942036c90a8273025204b412194c3812a042a68ecd1d19a23294910945ea96b1dcc3b88599075252d468e83d706f60f14668945f1166228c212920d0dc61ba4652830502b63452a5ac7590b320f0ca5a8c6f0ed1530690c815b06f60c12a5ac771296a3002a5fc465094552d645988a3296a0e942bb874b0cb24c22a5bc8bd092552d606088b311461ecc1d483d706f652f4a5b80db074a0794212920d0aee077437194b5145152f62b9866129770e943a554b982b60c12a5bc8a30f66109490683a50aee07743718ca1296b050418254b380f600c2637c6970d2a31baa1dc5c12875328e37486eb194552c60f18a7484f709ec18d54af80e2042aa56c67d249d2b760f48adca95722ac411859ea95319fca53c0db04e552962b7923ea9470bec348425b8cc648049a9825aa8db1c44161946ca9433474673949f875651a23e2c62926c113f607a85970d3e128c41d883f0f121e6c3e288b703c213f43b5483d907a127aa4ec59529371194a4854998d3e1da2a3fd47f093d525e4599495914648faa49cc0f0d3e2f1aa48c769107a128aa47c309291b0e0c137548b81820772a44c70b0dd216541de8767290f488c21254858ade1ba43a454838dd21092a40c3f30282139aa3fc83d0ed551f638591d4a8f72bdca3cc1e3172951de9118748a8eb1cdca39c787116951c6255876b28df1f4c45c546d91761daaa35cd110d3e31caa34c3c707b9519e1e382a0a8cb12ac28054638e221d9aa30c59528bf0ef4172c70b0ecd094612882e4a8bb1544272545b873615b40669459829a07723f3c7e7107d515e02680a8a8ab078c5965453909e22e2406c80d1155514645387870e75513e0f18b1aa8973f6c0ef9074a89311bc2b154479152202423e544584da0914343544389d21394a1fc05910f550ee2e78686a3bb0f141a991dca873015c10c5437878607843b3816b0e0e0ce2a19c0f5178d50c60409274a85f0f141ab83daa85b06e49a0542593b6274407a89caa84717dca0ec04d0439505e02f811701114e360d5938d0f9602428f3c07923cd502e30c8226a81300fc08e92f4a80f04d41685401816a04b20a7c079029e063a9ffc039023a4bd49ec53fd823602429fdc07d05754fe62fb863ca14b130c85247dd89461e243ee46dd80f61b729fbc05304394f0e30193c2a7eb1f6c216937b01194fc62f682e101121f2c10853af80ae4eba34dc69b02cd4fb6127812b01c54f9636c82d0a7c701440b353e18042057a9eec0570c020bfc10f53db80aa103a9ecc5e3007d4f5e301805b08294f561e29218a7a7182c21c8039279f178c3aa53cd8b9e16fc38153c78bc6181c35c936d007d213601a805f10994f16221926aa787016c43647558eaa02329ddc5e1276d4ee626e875aa6bb17bc9ae48a580b222929dbca5d258e15b425593b588fa4ece40487dc836b184c0da53af8bee4eae17b821ea753020493c53a78bde4b1a9d1c2c506714e8630f830aa73b023497e82268893187c2248640a73318843205395864e0d829c8c2d304254af60e092bca71f01340535243a58e490c31a403f807e094c95f538d808a0b6c1084545908a15129c5c601043d4e0e16283c906714e062de9272a6ff0eb490a537d81b612429bac073037e02a29b7c5f704394db693e88750c694d8e2a885a6a6bf20843c28210a6bb12f452e5339885a4ce29adc06704fa18340794ff98c363fe29acc04d04e14ce62f792bf248e297298cc6210bee501411a821f057a0872988c603043d4c261d483d726030df413952fb91761d9297cc60304394bc60268218a5df49f410852e580ee1134053442780ee109a965c34106760c445ee449780c61e52248c4910a96125a95bc2990c4e499a36ec29910b9136625986dd027d0ade26c82b69ef301b47bc52b186ae0f5a948c2650ca64a421ecc3c507b14abe03485b9050250ba954c62b04694a9612485d8a53f04fc018529b83be13fc5c4529989c6105294bc5c70d0d4a4605b824ca50f48c496452818c364faa93dc5f10c7949a62be8646a4cb17ec20a5263878e0f6a908c62524ad480e36d8818a3ff15e427351f78af61232853c155027d42962f58a5ca14729d45fd816f161d42861b8833ea13f013c84dc5f5082142662a985aaa12b01d4054508f8c3a1902845cbff10ca421e0f48bfca0831874a184ff98d8a18ea7d6cc7f02ee316270ac075014d384e30e942695a70b2c09f4a998ab2123a46ec57b091e22f62a985a69163104420785ff09d100f6098803d01621e0a452c4e323e5227e23580be913b383c70885628c7f))) (q (ReplayFast.packedGroup 6 0x54de21687551af554c635b825705721fac2f284131d1a1d56316830a8bbb00cc2b085570a9e15746c28d6d1c3e047435b85dd05721fac3f785e526f6104c70580591b7e386c9fe8089085a01943aa4e1b83ae06440d581951c0e377c1958184984f309c70d8377071209cc4aa95311b0a54da3aac30b11391776302862d0c42383c70c80650bba10e43aa470f8e1e0232a9bc1d917460a040858d969c37386c1bb838904e6255461395311b0a1adc10787cd10fe1fb4a9b841303b254e40858da0aa73255402c81d90216076c6c94e1b86ee0e241398955184e54c46c28377071209cc0ec8e1b174554de1408113057154c66c29530aa6b013ca9a55319b1215842a795311baa0164a9ac4951d3e54ce23b8bacaa63076c6c44c2792aa015c6138d8903b63752620c6210469309e2a7856103b2075c942849506ee0e241398d7d04ae3a4423b8c270d3e3102976c27f0c26018c15c92ed044d0d4610383509c370a040858d669b0b386ca988d849c37094c12b8e1a9d733ae4140827d1c8d3ae62b085570a9e15746cc827f1b6536c60ec810a92ab39646d88377071209cc0eb81d912aa095412b8eb91ad94f460ec810b248209e4086939c9c874bf404649559b620ddc1c482730ac2153c72184951d3a255275cc21d040a170c018495583ae07644aa895700613a76a9a8d7c924f249449380309c870ddc1c4827303ae07641f58925006136c61bb838904e6075c0ec8d851b6200c41028e1b04a624926d8c377071209cca998e431b0a07641f583ed1d3a3ae4020861900de4f4470d82530bde4afc6d887c8a7a3170c10e4db18d5a4d9411393d11b6154ce0eb81d9040e00c4769854f0ac20fac24a95372a654db69b6882aaa6f153c2b083eb092a09544ab8d7d07d654d2a99c5c307d654cc12b89572a6b11dc7485533843a35b2a98c2551ad954be0869240905316041d788288cef19b433b85d8aa5b17ec2fc84e4aa570824103829aaa53162c2b5879aaa4b091c150552387d60fbc24655158ace11f2a88c6750cd6176237bc6f10dee1762a76c5c90b7a1c0a3a8c4610ea21162a74c1e913d952ae8ad8f59086645caa37c65108dd511e2558515099148e62b994472a050b9e1e19510854748e4173429f85460df414f52a78ace52ac953508b8cf61232843c59329d1333e25587d899471d9ca39834b199d2ffe38494fc979b212c4519482945328a4a768b0e95131c2425584650ada51bc3b34a29961e2a245149087179a0eac1d38bff0ee6422c1ab8ca29a2f1bac3768d16a1172c3c514908a979b2c3c5448a29210e2f341ac886517fd2f365878a891452421ca8a8bff0ee64ac443285ad0682072c09580e9179a2f645fd87c185861f02a8acb0f03ca280a56cc57d15b147b634f91ed0ed5517e349822124770f1c14e50018dde0b8a689c04b014d334e1d58771285d33361e3923a994f0eac9274ca187561dc41ee4c578b320f0c388951494532a245878a2918ae2eaa63ac3a706b20f6a637c07b0461315e8008c75285e51a46508c6f07760efc62b4ca18fca22dca914c6fa8d231bca348bbd17ee0aa411e80f5051531d68009087199a1dc445988a32402328463a82a91a2532869588cd315ba4c3c653834119413336a9283570b3247a4a2f8cccaa4f0ccc9358336aa4b4004987952398de47aaa7dd4fb114d47ae1e191ea9a2716641e1823d0d2e1da445b87e5051603d468950018756300490083c30b3222848f087670e122fea7c1cf8303b64002a90c52f0b59547e3ba80acaa3b17f410e4adf81ea1f9e14587e709452b761e3921895b70e84a2d86ef0f7622b4a814ad98ee2493a55fc5730e952ab617d86fe91771c2c16188bb0ecd2a6e116835e95132ab45878a2915ba078c5448a9b15c2480445091e123d22b6254dc3c307561dc4a348ad918de2a6c917823d055203d48f64aad961e2ab40f18ade955b2c3c56e886506821dcc2d6850d157e0eac1d38aad03c62b6c570951b8dd65466384889991321092a8bc73728e61d9a55fcb0f28d20f741e28abf03c616641e18ad915b62a6c38580f50d3e54560bb95138ed654468f181e0aa1f01fc118550d8bfa086a56ec1e315b92afe0f18abe955b078c556436f8ffa0dba16bc2d703b9542e31186a8aa131dbc05655078aca14842cf550586b202b2a81c6670ae61d32a80d1e1245d53fe2b992a688fb119423e54fd8956144c28254fb908a13229a1c22d268553e6297934ea9ef19e433785d8a9eb026c09654f3876e52c62c894b0a5630f149584a2994522c3aa78d4530a0953be2c5945e945328a4a76c1e717c953ae25585130e1213244578766a9d30f0ca5852258b260f0c3849225290552b61d894aca9cf15ec2d354e381ae538a8f4c597078647a2a72c6970ed1538e0688030a9c3036c34294b6a9bf154c24954dd908a118c26294db87e6123aa6cc7bd03c1535e24794d58bf621b2423c78d108d534e2cc945ea9a3036c09654cf88ca11e268ec39f1a391f061dd859302ee1c340f0831d0ffa1f02a56c57d295953362ff8410a99701ec15054c9896204faa63c22d01fe0a6aa62c7bb108d52b63b694aca96b1db42d654b18e121d9aa50c8a1247d51ae2cb80f503c1475e136903b8bfa087a68ec2e30fea346e45387489a2b0e942bb86590e9533461d49468945328a48434ccf8dda) (q (ReplayFast.packedGroup 6 0x35869fe800d03221e7c6f54d5f9102181492b4d5d8d662ab462183ed006a075c0ec864f0d8618946a2879126f6493443c8e2b040a17f49428d490bb23aa444090a50c123b6c36a8ede9a93075c0ec82050062015c6e74d45806a4ff4426808d0322018c030879f1bc6083c6ca4c4384a64f649ff87cd0f9e017c03087ed26f60ae49fe827903221e7c6d88d948e1f1c3c4404aad823a35f24aacd6d1af6232603293d2902b04b4920480380de0fea3f8c0b1022619a624e92ae883b189c35341438d86188c937403f9cb2002c1c481d706ee07640a1803f1a7e35342fd928504da35149e38d5d0c9e1cac6af8d630e9e1b0c344403f9cb21434005838903ae0ddc0ec87310e561c9420e928504da19a401f8d8b1d02388c9ff93c700c6017c7808e491b6e0cb495b46699b1e389c9ff93c700c6017c7818e4d041e36e201fc1d903ae4a141f5803f1036364471593ff278e018c464403f83b2075c94284e30cd23a246c88e2b12aa00fc9ec466989c61b540ec81d7250a17ec1bb83850e9e1bfc18086690d661b0c3f88803102a25560eb8191034606b46de832f030920569fe8d7c9007181c9bd88790c6a178c00247f19b12387c6ea93d9035a00fa334c5fb07d6075c0ec86890d1a174c902441d8a9e15747358ea11d52107475241438a1a002c1f987310e561c940a1854f0aba35246af8d631ac210762fc881b0daa1d3c55684e68287002c72c87250e561cc401d86690286205c92686ad258a21d429b8803110220544aa87f100ca107428f808e8fe31fc47604c27984e189c3118e4c984f3c0c3158e4692ab495c31286291e0520560318227055e0232401c7250e560fcc286854f0aba1814305860d1006139492b87f19d861fc471b48038016495c40a466980761c9439585e10f224dec926887914ba14dc25b851312aa19a4302860b0c1a20541f688030d863c3c4648f0c900700ec2f08a5d096e20541f688028cd34dec43c8537007617843c8924d14ba12dc4aa878f258a220420e86b30cd220524aacf031e0e206c78046698c4a193c1f6937b10f214dc3c786ad0f2249342f0880300c64c34113441d80ca107a0a1c03b0bc2107452e9397096e19a40a18d768cd3255408e93fd011a064433480631c9250646e146698cd225566b48d8b05f6058c0c881bb011e01846b54669823a4ff404681910346019433491c702c60bec6fc46699b9a19a46de48038076200c9638a5d08e212dc3ccc79924de3c023ccc5f911923c0c3cc8f0e919317e436a881b1e0e393c463c64f260920567618ec710363b02402c8c703ee24d23f5c32d0e291e7e0eb81868f3b0854136475583ae07642ea8fe28bbb075c0ec940e892b171c347414383624ff2067c5f10c81002e0058e5881131f2c044400b80163b4a006c061032a0222005c377071209cc4aa800b1aaa35f4027804b001a076c6e5400d8a9e158402784950ea9002e6be800b023a095c043895500660ddc1c482730ac2153c249800d1d3a3b3c02d86bb000a08049ec87c90f9a1f3c3f6937b057209e46d881271b4e017c3ce9416801b15842a78493023a095c0438377071209cc006403f8f9e4dec9fe400d825a2852005c11d04ae00344aa803306ee0e2413985610a9e0e142ee820d040217a401f87c90f9e4dec3f5849300160f940329409011210cc7488edb00b20c246e782e1185a03140a18012801715842a784930fd617a401f87cf26f61f24100861b023a095c043803306ee0e24139800b085a033c044879d024e4fec40286c51d8d1e760198a1511923a7406280590026050c6e740cf80be1e72005c5e9007e1f3c9bd87cd0f3e047412b9409109a002c0678e9d1b4e3ab422293fa900b153c1bb852b0bd200fc3e7927f04ae00cc1c482731d8220142b0854f102a1254746847707fa1ba462148059d8208341bb854f070a1574758843d1d1a01641848dcd09d20b8425f8c308fd717a401f87cd0f3e047412b80330fd6033c0059409085a17cc7fc8ee28fdf3ab421b8eca8fd717a40198e9d00b21fac21684452812019475647eb88e217a401f87cf26f61b8426d8dcf1d9606b49fe9417086e1e766d393fb1d591796973808c8bbb001412b8377071209cc2b081d70a9e076494284951d3a2eb2107c1d90532042a006c38906fe309c150827912aa0ddc13981d9001a1e7401985dd0d6e083c69f804f009a35e46c28d6d0bce0ae495f8413a4fa1faa107c6b704ae0ae43f585e524fa104c10787ef00b6013c6a247ef9a9a013470545dd8ac2153c6c48d5d04ae54d2006c38906fe309c14e82a104f22554019800d1b0a17742f492bf0f9a1fb43f782b90d6e3b5a3f7c38906fe54bc150400d87120dfc613829d054225541bb82730ac2075c2a781d9250a1254006879d821a040a006c05703b2075c9428279006600343ce86b7100a37d412b82b90fd61fbc2f2937b082602246e58191032a06ac6f38e6b2a630cac9b44df59af210cca9b48058d6e07640eb9285011a1e443c9924d0fda37d23cecd891d3e1d5612b9532801b07640eb928500161d5400680910f221e4c926879d0fda54c46c488051d3d54c635b8df58572095c6bc85e71d3a4b1a006c06103b2075c94281911bea061c35b86491ad6379c12b8477001937d603080651baa3af46fa81ab0cd239f23aac065085a54dca9887551d79) (ReplayFast.packedGroup 6 0x1aac005805d1a7e3b3c21c860b010a35f401a808d25d61e443c7937b249a4b1443c8da7001601fc24e8deb00ba008c41b82330442309c7698e911dae3b7c32788551db61cb40bd8e7284670884613860b1da617f400a8025070a15742f08881258e29743598471096e185c175821f05f208cc35088c71e0508ce43382328c2f309c769872d0f310bae359926f1cf9021604280351af902161bf83890536021c00580850872017469f8ed30ac2155c2a7855d011a1e3c35682eb1b3636640da864b1b660c340c486171b72188c0588dba8c2f02343c786ad0f42185c6d581c31b3d0bae21c800b00ba34fc046878f0d5a39644428e3a82eb178496340b18c9e1b0c35440138d56002c02e8d3f07120dfc9838c432a7202343c8878f24fa4b146f383e51d2a09e414d822d00fe004c72f8e191b0636b46f782012812094c05887830b622c140ba841e80270f9469f800b00ba310c046878f05d64b14305841f1caa365c6b68ddf016203dc0ba8177125e004a72acd3f00160174046878f258a182c20f83e505d61e441008e551b3635cc6f280b10f0605d407b4e55a7fe35f26f3ceb51caa379c4158e0eaa733ab4a9bc4391d9d3a560438e94aa6b12749754e959a7e049c5038e9513cd21364fc82a9141d05ce6d38deb1afa38ec4268035016209f40b9484d81222134a9746ab801601f469f8087024e3a741bf800b00fa0e24041829b1da6193c31286ab024e2832a65ce3b04fa369a3f8c7f11c5d52ee02994ba9c4717c4711423387120dfc11994cb0fad54ce06f8015262d54be0cd8d6a9d333ad42198e98aa4f06e405154bb8bfa09a410e54198e260ce2a0bc1e71221265e0f38996923724240fd891aa81f49049fec12300153eb6143849d1f5a2ce29e9c1e313e14f1e00a804900154ae699092b89d13075c0ec8e88a78b075c0ec85d10ba600c20b9c1730f1d4efe1c4837703b20384071805304dd4e5e02480a6a61b075c0ec8207010600c297ac5ef008e4bd495f45b78ac2153c0ec80e301be0154246422585ee13a20b9c20305d61ab4113822501ee16dc0b98012a5d314cc9b052b78bba49ca566d2b716d2078c56652b783e6079c53052af821a041a942c015021549ae6c282591c05497e0f48b66a40b01ec08551c797de079c58c4ff983c627d27f1ce591dae06d471d4f0f8aee52ea786c1770e2237ea780c12d020d2fde5fb8bbd01ea2c3a773c1e714013b8e0eb93be941b34fc4f38a0d0d86155c2a785aa9d3b279c1c4837f0542281c74ac9fb01ea369a6b3c9e7141b07a4506495592aa360a209d3d908260ae20bfc27f02fe06d26acc33506222ee26a3c5b31ab134fe0058d3f1ae6046c0888d4700e2366a69fc121023e046469f80711acd393e74a8e4f086210ec7584e959d1a3a6421a8e949c9f393c75a4e898b8617140184e6b835212f453d4e4f885e3b9a724c14d042138ae47e81e91291265e0f489969c471b1c31e4df583c6236a6f3c5610aae153c2ae8d7b04a622726eac1d703b20fac02780309b63281406689f89abf236c556c1e311f1249e1c4837f1abd23be050881591fa078c46f442191de078c48d403f88aa1902005c03f0016075c1bf81d9084208142fe804d0062087c47e81e303ce237c90c8934884335f401f8e590712075c1bb81d904da001412989270096076c6e7403f9cb20e241bf81d9084235547568aad1b623b5c01f829d1c76042c13f81271b4e127450f403f807e3b3c3108db107120dfc11a8815054136de14a87d71bd620dc76f4db1801600fc9408ece911717c4360888a9b1337a40ca8dcc884349542104d799d9610f47484d6184da1a32210cd551afa35842108d788847018c21181b49af339645568d6100164a0401a8e3b00c602343c786ad036a3b5a6b0c03f1d9d1fc66b88e471c6e1fc46cc4d5f853a36c26aec035007635e26a8c6210c7935361e78e889a930ddc1bf83d69a8b497c3444c43807200d46b647a180ca4ba43d045b39aa210c46a6403f9aaa00fc2d9842d08720aec75645b3807e075c0ec85b3250a29de6aa843f1d2116ce01f8e591aaa110421f8439155a3a447658d7d1dae001475686b904a64f643e687ed057209fc9e28e3a801b00346e7403f9afa18c40eb81d90b664a1401f870f88b628a201fc5610a9e07640eb85b3250a123c00585fd1aaa00d472c8aad007e0fb4387864f0d0e35143c8924d1a923a4477190a50e9e3b6a387ce591aaa2ab438785b290370334549470f83b2075c9428ed71d221ae46af45b39cb23554556800527b24f1c3e7937b1a8a3b5a01fce591aaa1acc5568d7d007e16cc38788c900091c3e2b085570a9e157444e93ff278e018c02f8ebd1c6e1b746d145b59d1a232470545b3955a075c0ec92851d2200d4756860b00ca1c3a01fc03f1d9639646aa8d7d155a1acc62180050c62002c72c8d551afa357436686b3155a0fb401a856103ae153c0ec8205250a00c424780571abe3a7c6e586071ac218d42d985b50bbe3a846c48de7032a018400681310f221e3c3c186ad14ee06d440d8e349b23173c3474a77818a29da40dc00b0e9e07640eb92851cb23554556881b1d4a1c9c73582f90d2204b42988a029037206c298926a9b13075c1bf83850f3e070c0c78e6b2a4e1c9c298881b1d49358601a887926f635826afc3ed006a357c43c937b1a92))))) (q (q (q (ReplayFast.packedGroup 6 0xc0a28617041e00540ec92410216043413c86ab0d8e1acc0198ec700ca02440468d4d052e1e4a048c065002a002c0288033052a02443c792c51b6d0246046809100ca3622355c62124f63b4a334c0030c2e188432ed3eb1da5185e30b81451da6000c94080150016015471a8e37086600cc72389270c22366408b95348c2f05147698003041e4a041108033002a249c6d385b580c6088408b84ad811a1e3c175c6ad1fc5083e00a800b00aa066674884331d59051600a800b0006051432e805100aa3a446e780551af2018c029803303321e44926800526ba3b2a0ccc7951d9505d60a6814913a5051600a92551c75004e15082348007021c7698013000610b42448a771d9d020e10280530061000e7678013010e3b4c0ec8003006600ec01c81448007000c00981750106083c1f6930d00aa3a42041c05d010606620bac00302ea0bac02e819980fa39640cc8e3a85d705d4107ce3b00c6396430693d10333369c08b8e4310ad05d600183ed0026020c986805102ea04341078117033249046c9420f821a020c92081151b350666107810d07da4c3402980830bc23b5c2da86070d7221d443c889b24fa4dec0cc808f24820baa107c083041e3964119c1171b4d05d6009800307da4c340288dcf00060fb4986801300a2014c2f082330106021c76984ad0f22493493e817514ba185c107800527da20aa30bc3ed261a014c2f086171c92380a30bc5371dad16d676b85371cb112b60d2809085d7017c6d34233802a21d443c924d24fa4dec52e808d012201840c881990f3e36f20ccce1b0187052c10840038026021c76980031cb2030c019803b007200dc11981d901ca09a47058dbf0bf6122420a84dd08bd05160a280e504d20662061c0871da607642da82eb021a038406f8175049e09a441080c303310bae2da80c11da607647568065011a1e44926927d02ea0394127882b095a0baa0bac47102e916d6769864f002a19a42da847101b2185c926817582ea0512334c05300aa005406085610aae153c2ae824f01ae185c926927d1056227470581210959185e30b87910f49185e0ec806500c6017c71b8da3053204022dac05300a2015406080e3021a16d43c8808d01220194031806103223a346e68e0f1c6e37a42f0938d2a6239ba2daced324fa185c6e585b51c161acc2f182110d160b842fc8ea08c2f49f49268ed30bc2297425b84ad1b9a383c85282111d820b4c0a585f901221c0c345937b0daa1acc43c8ec30c122202256c0650c160234975878f258a19a420f40c38f0a20aa001c013000639640868ead01863b5a0bdc0152481030e3058ed30d72030c0a2931b01c600cc02a8053049e382c2f1936c8187182c03280c1007614dc43a8873249a4b148a7841f093612649dd40038026075c06182071cb2000c2568ebd0c0e1ae40bd85370bc221d443c924d26f629740468091096e017403081911bd206141958e6f03564f2c6e6417b9da6075c0ec8e8d07d60154018817b00ba4f3a256c0c11da60764032860b25d602343c8878f26f6493493e92c510f2107c30b86ab0cd23a7c256848b10561e6612780e48cd3163c2f08669258d1aae2c780c100aa014c74f8e1f0bc24e9c334c465276d185e76986b90a6e2324175805500a616d2175c14503b2039413480048007081c76981d703b200cc001803b007212b40bd866905d601ec01883eb1d2105ee2b085570a9e15740ec889d02f63a32256c1d91d3e05ec70f42eb83b236840bd8d968187030c72c417b891609a407240c38186004c0bd8ed6846728a4245845a82f7018c76981d90d7206d41fd817f0fb61784127937b011a00cc072814589163a42061c0131da638bc71b8e470d722324a5d8dfe8027004c061808580160e241bf807b053a0212061c0c31da6193c005801300f201ec3559539028a05ec75a8e3f1bde214ca858ef882f71aac0099539001601e402e80151a7e05ec3ed937b103e02340488d5d006a00dc0c88d7b1ad635a4771860b1ef236020bdc6ab0026030ca9c81451da6193c005807900f6542c0bd8e371bd24e14761417b8016004c03c807b1c7637ac4298ede828b002c03c807b00ba09e40a28eb51c6e05ec44341458016017469f81451b0638fc01a861927390516005805d1a7e05120bdc00b00ba34fc3ed937b011a024401a952e828b35f471d80351c86221a061ced30c9e1a4c005801300f201ec355805d1a7e1b0c17586171d8e05ec13c80ff2a6e002c02e86ab002601ec03c86b31d8e17040618d831ae208cc30588870daa1ab46c588730bbe18d2061c6b30016004c03d80e90d56017469f80870ac2153c01a808d0f221e3c3c986ad258a1fb40618145091e116c51e80cd0572397c4438e2e828b28a4355808708be002c00a8d3f1da6087433f93d70a5a359a061c3e50016017469f8ed3260e27e44f38db1140e280c46180c30b2e4b0c33d83ff08be0f0c3c183f31422282428681450aee12b426388410f7a47840f088370ed5185e359800b0d56008c0128d3f010e3b4c33b85d90bf617f433c845b2a7225545d580cd17e90bae35986231d5a08cc01a8ecf0c0a10e4464808d0f1e4dec96288790c6a22042ef8deb0c0a20dc7bc8e271c9a3bb47528f0925fe136c74282f929d908ce6c18d6b1ae2363c21c885282f7004c042c0871e01004e3558ead0026) (ReplayFast.packedGroup 6 0x20e602290a4906f01cca1647f18746540a3f7c5f7043d1f6e03688368c7f450c38f87270e4a4502177c2ef0c7d17962ff85e48f4b016c97c479f87562b623ccc453213d1e56114848904d91e4e1e187668f031644a3145a58af616923aac37d06e209ba355c76f10711a6e28792068ce70a7415080b5296519a61cc9484890f1a141f044818902121c2b1465d80a21a6a31fc13527c9185e03188868c2317f4133821c8bcb016494c45b9808e17bc52e45b580e604cc0dc818a8107075c0ec80828b6317e49f344ad887210fc746449b8d2a31621fdc01524e5089e3c0822685d701e40c7429780f2042a0ccc1e71625049e2798c0a8027079c678400d8bc210ec1fd4003800635540068013012301c49fe405f83c62c1a009c0131d963b4c009805f012201d4039807706fe0e2414d8ead052e37ac27a8bc2812310b49e3800b0bba12249398ead1d2210bc765405f801a004c2ab854f00be169c51493c703ae07640508d5f1c5600c202fc38906fe025c03a8073012a0a6c5de90a301210036093800b278e3b4c2d8800d085a017c98d4127801a10b49e38ed300ea02640388073024e34fc98d85b100bf122c02f8004824f0dfc1c4829b13f627344f38a0b02de02460488de4801b00340058d3f06fe01d41c480710536126a048cde304fa3652006d3c700263b4c0ec80df0b621224127800d0bba017403b8075000a017c727861b024d017e0ec80df049e4c6c238803d1d21003676993c709120034053403d8bde0242006d3c726363b4c0ec80df0ce6093c006805d00ea01c402f812680270664009807708964f1c95b403381b61a1a009c0031aaa004c0198ed3007a002c2448a2904673ab42188e90807b3ab40388da70066004c72c837f00ea0e24038829b00e601745fb83e51da610c47488e3b1bd617ec96884890406221426e8d7d0faa00f46e7401380263b3a019c0130066066422893c71d9e3b4c1c4837f05d608cc2d8800b00ea01c414d84ac8b6307642d84233812e08cc00544ad9da6076425685b184d2037a256c00b1a7e01c424dc29713f50bae1c4837f05d6002c69f8e59260e025c03a8071109a0a6c4fd42eb885a08cc0ec80e108e2037c1278e910bc20014048c047012108ce09180a1012e3a243aa93c50bba08cc72c86b91dae017c40a93048467075c0ec894d129600c2019c0031aaa08cc0198ed3001634fc04b8071141a3a72019ced307120dfc024800d0246025c14d8033052f532c72c42339da6075c0ec8207033201d40058049001a23bc018419980063552009c003002611546aa41458be23542009c0130c85049e76981d901be09a40028e91010a0bac3e44085808e17bc95f401380063b4c1c4837f070a1b0400986210c3a0a74042800b1aaa01c4039833f024e3ae472c4127960e2f0c7868bb8810b004c3108ed30d821b1c0018085002a00346aa85570a9e02542d5853a810b3964493838906fe0a740058d551d720124019c1d703b224a449580308027033c769400d83b2037c33f80e080073b4c0eb81d9010e000c0098033085a021400682070c42049c0cc83eb091200c469f807b0289049e216863e801b3b4c0018033085a222c01980850fde38ec72c8ed704fe3b4c01980851dae0e241bf829d085a000c04381990912003c0058d3f00ba08cc09380791fc61f6c9bd800d006a00dc6b4400d801a37aa119c107143e369c0b9c49d1d5902160098003010e3b4c1c4837f07da4c34042800b1a7e01f414d8297028b049c74e4085806610b472c8003028a021402e9278828b043408b8da700fa4902042c033085a3b4c1f68013261a000c30f8e590be20e240eb837f03b2021403e93fb1c763b5c018829d04fe184c47f863b0d66224a042ced307da004c986800307120dfc14d8297006610b47698489000605149d48084828b00ec748408587da004c9868e591c763b5c211819b1bd500ce04280331d59017e1c4837f256900ce0a2801300063b4c1f6930d27d2126c02f9241021a05cc74883ed261a07640eb8031040a00cc01d808d0f2249349e885b1258e11c4072824f25ea0012019c0331c6905ce0318e3a80bf0fb4009930d02e6018c02f8d9882e70dfc1f68013261a0e2414d8e5909364f140a280031da64fa430f93ef046500ce0ec8dff02e600cc97a449b828a000c76993e907da004c9868e5907120dfc02e807d053608cc14bc61f269908ce1198e911fc600ec72141739bfe38d401c85e5274d05160098e59010a002c69f805d004a3ab4986808100fa05ca042c0130006075c0428035006e05146ae8c431ad2003c9d78d811aee126c0b382ff052d126e0018145010a00d401b8d691aba003c6c08c43275e35dc27182978e5e362a0a2c08500720014a5d8ed2810b051404280651cb2004c14b849b046602343c792c51b4e16e476b449b9da652ec10380c103ae076403d9317006204341f58065011a1e3c9628791249a3b5c74880050c224e9c2f792eb083e119424d93b6852f01941c4837f053a0a5c083810d09590a5e6d385b51c750516001861b0cb9021676980032502019469f808d0f1e1ab472c8ed3000617c404281450c420a5c308863d0d8e3c1a14bd2eb1dae12746d3420f810e04b20a2c4170fe23ae4a054091a58e491c95f403388e21e62009ce59002a000c1c4837f0c2e188433480131da6)) (q (ReplayFast.packedGroup 6 0x296aa85c5fb081925562fd8954aa070dec1b88308aa032c341a38b0aa9d3503c586529f838a06fc94f54e5946e1ba451d538f80ee4e3aa70c04d1aed23fe17888fe94e329c41a38a72a9970e0c1ba8308a9430b1ca5054b38dd22262a50c151027d526e03c807b1b7152660fc81fb29d10ac61588b0497ef485c5fb838ea92301dc0955463822e3d5a868c28104fa4342a2cc287221d42362e485bd0df90c3e102820b061d0aae4f38b0d05562c1a187c5d70b8a0c3a7c0cf8104b24232a16cb230a462c9aa07cb07054a2c12a05c3050daa35a670f8d68a473199c1d19238a813008400a8166a7ff164c0bb81e090270edc40994b0a7fb17542e187029d4b3a9491f53f78f4a54349ab849095232cac0f18a90a67f4b2430d933ea7df215c911889c9fc71bac7f153a9a4461d2a97ec2c327952bee1c7831f05352b1e57d8ac6892f185c97e8496997f180437f4cb7996e4ea465f4cb78dd632da74fc079030d0bae9f782ea95f73a7c57d4f738e5a46920d6cf171f2206b47b952bba5763c5c08f8f3e9c7701c471d8102a7e3005c00a8102a7df009c01081008db7482c36d8562a7db0e742b89458a7d708c44a6807f03990e7e1cf94a0a7d307dc0f28b6ea7cf165434a949aa7cb079458c53d183ca2cf29e7c35701594bd60bb92f4996f1ba465b50b7850e42da1ccc3990e950e7e1cf8284a59b18a496653cb847a0e6c3be53c78ae648fa18ec2c306860c729d2c5c927494f1691e864f26454eee91883f6890f0ec424353b787620e3a406c80d08f94ea63768d348db31b6437f53a789661a829cecfd92212045c7b1538d8e7e0b3c1c75385804e0064070537b804e03829b2c5910b2a34b29aec77519a10a161618284a6a716fc35847b5829a1ed2640c69519014d3602480e0a68705c497a533185960ce2993c3a907b90a163858284a63719ec323530d86ea3b7a983c14d0dda0b8a97fc61f0bb14bee1b98338a5f312ac26352f5877a1c4499387809a8b17e46a252eb8bfa4902961c22d05350cc6198829a9abb357445452b785960e3a952c241242a4a66137927980a61fba92ac18129914906026821ea45b2284906521fa41a481e91194b0a3db427c13851e38be618f42e486fea3b717dc1385143a43e1efa800c14d20014506025815ea14b16f437f50a38aee525ca69509f80b64c42844c5f30dfd1ed63da82e29fc715dc68e4f7d84e609bc7bcc05327153c1e707877a9e07014c028830099c31c2c6704ee38df2056c7718eda9e030f1c3554ef9876e48ba20ec64f08393bb600a8160984f0ebc613852a9dc752ec1834edf85420a7403d93169db70ebc37c85810a553b3e73e804d06013b2e21688529d8717cc75ec6fd1d73172431e4eb5874e4c3a752c53f0a093a862fb85f3060d13be03a84ee9d3f05c40b68b989d3b0ffc92d4e958bf21a22746c209040e0a72742d0df211209647be4e7d8602387c10e4e6fa6a6097a72cc741266139562f8863d1c9b171c3444e499c8601fc14d4e4780a2014c1834e4385420a6c71fc627280938ee00b80a29c6f36c4024801f01bd38d679f8fb5021e3dfa322c6d50c8a1bf2717d4530a01389e70f93f70601387e180860106091f9e1e080ef0d3e165423287e6984f0c0c2fe8c269c3716548f64e0f8b0619ec2954dbfa3c21e4a1dccdbf06050a161dc91e10ff20a140d0428b87821a5c1454e0b8afe1232701c6290e2937fe38684ab0a2605dc2824def8f1622e26f5c55b0a9a139a6f4c6370d91379e2ca94909bcb01c403a829a9bc7060c9a1486b877221aa6dbc3ad05d236da6efc149288d373620a93d700aa09b26e5c5cb0ba21a9a6cfc3ad042a367a6dfc37b07b533863848ce09b7b0ef4a804dbb88623d426dcc2c5066936de131838e9b6722848f087809b630124051430f8dfa0c0a141c30f050536b61c1826c9b57187438a4da3896a158a38cc3c129610c4e30e87190b8218f2141c3b906260a0c97d4da180e6062a6cfc04904d91ebe42187ae9b3701d49544d9985420a6c3138d9780ea501235ad10f22161ad48864d95a3c647aa6c9c515240d0c760b6831c9b1f0b1c0998300850b0a143b24d8b82b60c1a6c4c67f04e10f8633d83e09b071654a4c4d8180aa139a6bec07100f2073a6bdc20b17ed35e62a394de9aef01c40534d7183aa074403980a6850b0db4142831a9adb075c16391fc819753fc40680ca9ad748b42124d698dfa0c126aec0c9101211f2497c57f125d35361ff8490819715cc33380ca98b3193c1374a3d87060dd41c48a3c95f72bec0bb8a66958f2b1c670816f16c1310e16486a0984f0c0c182805704392fde163803095b315fc1ff88c309c9280e14e8a0305412afe2a785610b6e124a53bc05508c128f690b92a5071d2836029936e940701eca0249fb8b8219124e9c38f242e09142ec4927875a249a4aac05508291b6e36d85d88e37118438d8456929b01d4118492f87fe1232495c3ff0a6213aa493c26f11ff0ba41c740cb819611f2477c2450cad230e2ac848c913b198455f48938482476a445c24104dd1a8e35186a50bb1096e1d2825a910f010c9f847a1886e1e82440c57d29c1215e1e094e48d37161c34d423384663b3a2d9c07b281d12b625685b2892f110424b485580ce4d923c9c5990f251e061de878090a7011c9d340b18c4602c2426c06f2815) (q (ReplayFast.packedGroup 6 0xf5c18293e90df9089672d8c6f00ea38f40388da91b5e10b47538c6f0f4a3bbc1148d9d01560fcc1c0838b00e201d414d8073070e09f46f68bbf093a3b6430d8d5917b608926d7cea71d5d3676127838b00e201d40398379021a0254a548eaf00cf0e041c5829b0212019c6f6838107160a6c08483871b5e39846ce8e311cca187419f8fac9b5f38f46d481091db209f424e8b39153e05bc63f40679cb636a471e80671db12f6e1a08311066a27fc58580ed17b508961bc8387044a072c0e38e6d270e0c12112cea7085a15342ad8e971e164f0c1ef82249ab30e041c5829b1b5e39847208df104fa35641ac81df055535666f88e4107020e1c6ac8e7898df0134753842d015231bc1f585c30b96087c2168379070e570cad195c126e63b42637c42d009a02a41bc838718de5714ac5909e98df10b402680a72b6e009c0548ea706f20e1c10295c3015e072c63794e31c4e0862637c04d085a02a4753855f0716029cadb95c3039602bc9bc95a3021a1d0439f83790702153439e8387040a02fc24780fd2b7a31bc7678e1f049e09cc2ec86870d6605fe7688e5b1c7a568430d817f1db156de026842d070e156c10280312b6e5716216804d014e3a9c1c583792b861e9411494a90c863b3475784351da1570e7498ecd085e3abaadec38b06f2086410f85fd04e556de9bc80af027d562e9c395c09d4f56f4ae18ea71dde56dc393871f2b1632fc76e55b78aaa0fb4102854d0e82157c1c68603259a3b82753c73f2b8a56dc75355c58e4e1c7c7368cbf1d45570eade843f085a10a46ab40678d72019c0bf55c1815e072c18245bb84061b4c18c85bb098208aaadfc281185156f67688eeb840a17dc97f4e839dd63a0c3958e769ecb1d0439f83ed1ec955b626e956cab771cfc3f455b98e7e56da701c73f1c0520e62188838ab6f18a438955b58e3e46aaad9ce5b110a06d476c8eaf27f636a265fc73f0e7a0be465f55b18e123c42173c59905cd4bfe3a0873f07da4bfa775c7310e5a3baaad7c73f0e7a1bf2ad6c72d1db9569e301873f0e7a569aac5c73d0e3e562c74184db211956aeab693c2ab5311dc96355a789b61bf2747c439087e3a3a62dc70918b5359675584331ac925fe384897eab4b0de41c0873d2a1b0f5c3bb4dab8e7e36aaa4cd4991d993c2e73b84351ce13a6e26f86fc9d0f3a6c743872d1e153a6e3938e9aa93310ec74953e98a5e28e6a4c93e913ea079c51c4eb7aa1a216e42d81e303e62dba6adceb71ab5568e75784311d253ace77087271ce9356e6ad8e769d2f3acc21884351d2d3ace759843b1d1d568671e806f1d5d567e2d39332ab171c9c3928e76a57f16f43894eef8e821cfc10283eb0c061762269c4d30e5a3bfa75bc7310e4a3a1a74dc71f1d05356e3938eee90ab3adc74d84331ab51abe30c88550d5e02127bdc3ab2b1531d612a92be949f09547bd4a4382c231d40b34a419486293c3338a40948719943318a42953315fc54c84ec844f1834113433187060cc2acec67f0d953de617c8f78a52b01cc0259294ab37106467f5599800a44dcacbc2e12011084e02382129a431a545794c499892199c6905397aad24e5a40dc81b15cd56562bf84e4ab2701d411a4eed80423bb2ac8c0db04e10ee61d383b8ab1f19945db546588325192ac6c3ab0c99562e3b8865aa49715dc2cf924b08494d0e1619342ab130d64a8f54b9858a0d54a5c558787524ac2ac2c3ab0ede0f82ac1c7092331560630f936090270d2c40946818d021bd4295477b8b3a1dec24354fba94a1bbca7d557f878607829ffc7090a1137fe2c98dfea74f0eec9ff53658b164d926c1c3c11b050b3e16793a6aafb0204908557b8712000c32c837704e550de01c80049d1b1664a1b46739d1a19caa75c59129d551b61de946c91770ef445d44fd878613f2965c16b259555e603c934099470edc6514c55877a31529c6c1d7271955660f481f511b151660f481f514a14346abc80e4a1670fb410395589f6342cc7d88fdd04fe3eda859d0d128b242caabcc02702c155de1b88338aaeb1e045ab5573803e0054072557189ba382aab7c5ff082955b626d83049e2f3d8408a8fd6822738d408b81131e2d55ae1e5838eaad3007c00a80dea8c72844504922513cd3d9631685d892ab0154208465789162552125c24b0cad3d4ea318fd09e9b454c7a68f531ec9559e1d7852aaacb04dc0b0555d840a5572ab1c53108bd100622d83eb08021762723ce472639558681281db1f25557e00c82c702aa39f2853c4b1214d1bce16486f2a2cf10fc8ac5153a2a6459c219917eaabb08241374f5388623d4a8a9c439087e454a158cb0d0562279aaadd3c309214b8e0fc92e2aab318b433b4c6f98de4aa49d1555784aa094c7ca5555896635a23adc229081a1d6c2ff8306a73717e49cd868eaaa717cc2fb8302aaa309fc30980f2aa9f17d4436554da7ae0c0aaa5c70d20f155260f4859d0b5e07d44e545218a3214845c85547875e1bdc29555458b061232aa1c2c72a8536462e08d90aa870e1c1648da2aa83139c27486fb082154fe06c8030a14f0b1c853553d8b8a174c347553b8bfa507224ac5bd09291bce3798760aa730eb418249d3875a274aa9bc6f309d154c60fd9530aa6b210c262553183d22c32a97d171232210e47ab525f83f6497aa47c3ad291d54360f481fb03ea) (ReplayFast.packedGroup 6 0x11c2f583f109da390416989a3085a4d7c2ef49a38b9617546b287132b62268a6b2c3ed1d920fac012801d01523592720c02f003a057a4bac5cb0baa1c4cad8897482cb0004716802f003a0b4c17081651bb9387e1f58eab07e2139477984bb1de6201470f89b89353478490e4967a542167a4b0c3ed07d6390249ac3ef07d6422a402c9a912c216b43b983ed07d6116440280a111bf24d40f988de900b26a42d68773100907b634a89110d2e07b44b38cd1131d3a5e864849d1f5d26a67a785c30b9618f24b0ce971451255e4ab89a90cce25824abc6610cc6255a7a7ce9707da0fac22b8a289bd737ac87a4f418e7a1dda777ce7913293a9e1e392dc87fb11c41fe4e979e8210b47538e971ddd3d06753843b085e10b42e585c307da19048b94f0ba1ee10ec8734eef87da0fac8a8843522b53bae12a80849dd30954357498b93160fd44c84421aab21082762cec521e93a9e1f68ea722e13b16885843121d53a9e21685cb0b8619041f58ea69d5f094c7ce4ea7a2b210c48c84e978b96170c3204e8fa2a610dc220843d22a939ee21784351e9d39e620c898e92f326f437689789383130c1708970934f269c4e086611389399621d8f549cc315eca914dbb887e36ea723d1e11b05390605084589c63168c2d0920a9c4f0e9c1ee4e1f8a3226da6f8c4c307f929de0248a769bd7444c27f904e864b3e44002825321f905e619281789ba3193c32982a09b6316f42e3868a9ab32f3c0a48a6e9aa701d40084cbfa3ba3ada63acf531f6e04547a04c038bf21d3c9a44bfd83ce07cc5284bf58a36148c5c84bc98c662c6a4cbc4e7299a13a249cc5e918e924de11480db0f49246e48d81df1fa63f4421a8fcc923741a482d843520cd226e2bc85a6912354c48e34877932e246a439c64f26461a1a401cc1f0c662ff22efc04714b9019e2be8f7a8003019c76680011dde427c4018e7505f23b7439587210bbd200e39487310bbf3b8430e8ed080cf019c2ef8ed080cf019c000909f06f20e1c227800f2b55177e0338e752b5a569c000406780023bbc84f82f900ce18ac96f80011dde019c3108ed080cf000403385df1da2113c51445df8bbe0004770909f05f21c7c76e45df8002427c17c80011dde188c30e862900ce396c7578edd1c7a3b4476c85df10051f6e77487311cf51ee622384288f2f15542a6959e8dcf072c05446019ce20e041c3861d0c423b146ac8e38871b01cca93422780c6089a000c0011d5e3bac76886e700023abc7758ed107da1d042af838d0aaa15341028601259a32fc75946e79dba197e38f95b91dc1134e3a0838b07021a9c0848627053512e60918db080030004749408f8d8609ca000c4b90bee134c2f38001008a05046a98067040a197cad784b71bd6297465f8817104239d49628797011e355c026845526f2423c6f687db1dc1023e032808e8cbf05043a0873f0a9a1cf42ad84ed1dba1ee42618e31183224fc33085d90c6e305a25cc4d3000205046a980670a9a1cf42ad84b90c0213b4768860b1dba130c60c8c030cc2226a25cced10c16134c00080670e7e1cf472d86bb0971134e0008d5300ce1d0439f873d1daa17f434386b31be23b4430584b9913612dc26186fd1db90afe3848c0a800337449ee855b0a9a134c27284b700ae354c03382051dba17ac0008ed10bee4ebc3f789371daa12e423b8d7f1cb60afc6ab806500764fcc4108797011a043408b8e471b5112e63a0873f0e7a2fd449c852d0bb23b9431b8774800337449ee855b0a9a134c2728d531cb612dc70f8ed50c164f7476e85eb00ae019c35d863510ea21cc43b924d258a1fb49f98e2714ba355c6bf8001038e0afc44884b905ee043409194391b52093c5149459057214b407a8b1889a737449ee8d53082e019c39e8edd09a6197c6bf8bc908b61b9a5e4d3dd1dba1cf449b8e411da924de2fb87410e7a37c4343465fa7ba3b742f58d5300ce1d041c5873f07021cf410294bb1daa396c32f85f7275e1ee449b89510bb2188430d8e3d053a3b6413f8bc8926f1d0439f8ee52b4a18dc2ec86e9127d1ee639e86e797f21ba4600465f882e0f9439e8ed108b6182c35d8bf9126e30045fa86350dce197c3dc44d39ba2134c72d4e4188ee38c660486e91805134e26982f7038a058a269cd5327ba3b7473a82bf0e5e3b3215fce1f27ba015c03381c7057e3b4422a8a28857f39d476a837907021cf430584d30d7621dc3f684b9021a0f5c1e78bf317ce199c15f44b9814601c40398da9097237b2713c0412b51387e9ee8edd0e821cf42fe868718de39d46f8872d1da137c63638ee49b5f12ac2a294469b3b390c4a641ab89321f62047c1ab011d1fae39f862b0fd5356619b92c098df015c9d5442384fe2ef2033c42d00ce108c1148daf1aae10cc749442398de019c753842d1aa63bbc9e186210c36353c26e8d571ba238f476c8e5b006e069409084229aa7157c2a6848f297612326a7ceaf1aae10dc7664c6f9da23a9c033822497b73a3c6a984311a9d27862d795491ff22782112cd5708723aba033c067213e01343f78ea702ff568c76840679d4e3abc6378bdb012a043475382252b4601cc03a8071004a1d0439f82051da2508c2fb824f0bb2019c35995a302fd2f6e75382252b46570c1c08c6f00e201d4039842d0e7e0de439e8387015635640e581c70bee)))) (q (q (ReplayFast.packedGroup 6 0x7b4210817283db2014299852d0772232a0b9c5cb0b860fb41f5863b10aa28a20b2d04f1cc24efc017920a80570ea440281050b42168c3b887730ba2170c82780db0d0e00bc718837f00560f5a017c38b1de500ae08283d30ee61dc42e885c3100a168c2d0904f01b61a1c01f83ed07d600ac4b59237265638c46a885b304661c3a015c805020a009401585a1021604ac0e583d30ee61dc42e885c30b46413c06d86870752172c017801d0baa1c4c0c388f302ca25fc1a98351043e523419f41658b9617543898025005600fc08585d10b861a1c8d589a712ca05940b986991e0a482a0b2c9b307de2442082c805005e0094015810502ca0ea466883dd021602b41e2812b0396061447b416583da15f42e1803f0af6174434786cb12c504160f6857b00560074070857d0af2170c2ea86fd007e151c2e881050d1e059436588ec820b172c01285d500560ea466883dd020a0f1498f8715119a1c2c8dc4165807e17442e1868f0d96255c0b291d083db22fc4bf802f03da00940c785cb0baa1c4ca4f88d4917f20140f680670756172c012801d19a60f141ed835327fa14b4514937301523b1a3ddc3c5194110860e580a487df201491289ad03c614bc47341ed83da172c2ea83ef0e260fc44bf91b887e30d5c43243ef83da201445f803f03da201428685d10b96170c0178025003a0fbc2ea83eb0056042c66894690d9602b43478391074e19641a0848f02be0fc437f871301822344210857103ba1eec45688d912f240f246ccf0f134523461d388050a1a2344210c9bd136e1084a8c48cb919623a245fc8bf007e009400e812b0d9a230622a80a8917f0ee446c81e5117d0ee60f181f1118105ce01f83ed1b4e05cc76b41ed91be0ee42e885c3005e009400e802b030e07b434388f701ca255c7d081db207123de2e585d50e260ea466883dd078a23da0f6c8f3007e20142e885c307de0fac730848f0d12036c6fd81ed2365237e40285cb0b8614cc31d88de91fb036c24748ed8b96175438985d10b861a24730895723564f3c4bf43b9900a17442e585c3005e00742ea88ed0d120ee4297871314860f1449143b98ba2170c476868911fa172c017801d0baa057c389821d07720d4c491c97f235639844ab48ed900a00bc012801d0056334447680ad021607240b0852d015204aa476c80511da072405648ed900a172c2e1802f004a00740b0852d047218ec47648fd900a170c2ea8e9a91ef25fc46ac0250b96499c015810b007e0fb48ea918f210a3fb47d690d68d83488ca7f403f9eaa25244028dcb007e398436186c111aa14cc46fce991451235646f88d51b9600fc7aa89491cc21b0c05686c1100a14cc0e588ed9d8e28a246acf55129200fc6e589351cc21b0c2e585d10d6251a41d3802f003a057c1f88943127e254491288fc87e3170c2ea86ff07e123460a488cb91da23dc91288d8807f26246e58f551292248c3b988050a1a17442e585c3003a00ac358946919a202b41d380e50d1e0d0436788cb007e04b2465c0250056040c98f88d111aa546c46549899b963d544a489230ee617442e583ab1391248e4918f55129220142e583ed0baa0fac46f852f0a662654389898b13121c2477791569247237c7aa8949100a14cc51485cb0b860fb41f586411d8e08cc0e58ff902fe38c248ac39703ce2454a428922a09f0094005920b06f20e2c000826c9ff344ec1e7910882fb0ea40be498b931626227dbce9b06013e768989123086244a27bdd0ff21d210c487943d9874e0f624e4d4690d6126ae2f080472485247e9d491ea91e7247c0f188f29337266c0f3891e92f310844bc49638ba2170c344857b235a255e4ab89c912c619944d54f5583d223f27a7d42f0e2d351e2568d469bfb0ad435f4dfb917e23042e5802f004a175438988d1030e1c240b78dfb210a37f4718877492ff1c2c4bf4ef3800209ba74cc3ed07d645948be8431234905f6753817d0eb1351e74c8d4697b70d9444e485597b621524b5c00107160de4137496592ca19844b54ef1858a39f273cc9951cf22622763c3ed07d63b1ca5584311d9310e47a54ec787da0fac8a88dbb22e53aae20c849e9d5302840954e8b8b3e525443143f187d60fc4720c57f09d938b62b88e1f8dda4822326c3b10cfa193249ac583126937763b7867d194d096e11e82a904b5376e3ba83dc9acb1dbc41443d986a60f624dcc3a71371358e1d7830493831c244b8d2210f2521de05081d488431ba44b8416582ca108443b49b9858a0d4c18244218af2108243bc16510ee00bc00e8161205d21de43b8149084215f437488f690ef23a40f1891482cb059490589b910ee16ac21049b987d63aa41f8880509ca3bc425d891503d226e243bc3eb02ca482c75483ed1d8e0ddc1bf89c11aca071c0e48d6307b610cc43b8533145135961f58ea906ee0e141f883051bb613b41ac84c31322079c48a49c182ca482c1bb865b07d63aa41f889c11bb613b426189bd12e31bac4b849c187d63aa41f68ec7005e00740e381671ac614c44bac433145105961c383790002387c0b289c512ea000471683eb1d560fc46ee84ed138125d60008e2d03923a2c16e8974938b0c240e4830293471c244e2416582ca12dc017801d07d63aac26181611bb905960008379070e00bc00e89a302ca25c40b0830893470fac75580011c5a) (q (ReplayFast.packedGroup 6 0x3b94008838106f20f5c7a0873f070e50646d58d970a6f0e2c1c086c5053a1b1c000837904de242446f8e5a891b1cfc39e82d321120b7c02583fd038e4f8405782de87fb0e041bc83d70f2d0b7e00083fd1c12389416f8dc087fb4b6c16e82e11b910ae62f882b8812700040498e051aea096473142b98d8e1a22052cb630cc62d9201ec565152100be03a838b07023672015cd5708823b32008ce5b00563b943a0873f0aaa0e042a6873d0ab600f401780a5009e00442fd848929aa1a2435986c3057201d46a980a90396169c27486ff24324cca15ccd7f00023b640028ed111b238f2008ca29007a0294008807700ea38f41c5838100e20a6c0178025174623a413e8da4802300ac01e80a50572013c2af854d070e156c9ba80110152029c09f81cb07fa124c4668123123623e21fec54d0ab622c215cc02f07160e0476893931c7a0ae414d82bb0d9212340128ed92b7e36a215cc38b07024fec364829d07fa0ae4246c6bb1da90ff609193348573024c614827f1db1029601e802f0056029415c8ed1044a2eaa15cc001004a122400282531afd0296772802b007a029415c8025804a3b5215cc41700023b440028d5700720ae4415409380020ff40498e1c87fb09541298d8685731f2435682b91c7a081c7b285ff0fd50ae603195b2814b00bc00087410e7e1cf42fd84890d121a3c35986c321663b440028d571afe3b6471e811d04fe104a017c00107160de41368489005d00f60158ed1091a3b9400087410e7a001474980470bde00f476c86070d72029415c8537135621d4238924d24fa1a3c2ef82110bf212dc68b8edc85730004002803d1db2029474995a3293210fc6ab807703960ae49ec86128573000400285ef008e1d0439f873d0f9e49fc32f8edd0bf21bf434784b707f9029635c8001000a3a4c023838b06f2093c136882b0f9a49f43f688750a6e568ca4c843f1aae012403b81cb0b76029471e810d04fe0ae201ece93000200143a0873d0d861dfc6ab843f007a093c34693c51d2a11c413c8edd10a6205c35686170bcd00f621f86c30002001402387410e7a00f441584710f9221cc34386ad04f217e430b87eb9dba179e38f85e68eff1fac3a083810e7a04243bf85c52a5648f434393fb049e11c4ad1803c8fd700041c5855f06f2153439e848f1ac11dfe3bf84d3003a01241c3855b024602d494f80a48eff01c426945bb803a01241c3855b040e354c03a8e1526ea04fca71448d9d263b542dd848d0c1218342f3cee10fd638f22ddc02b1da112362a6855f091a00041c5837904de16ecad19499087e355c03b81cb0bce11dc309cd7f009202a22f3c025175916ee000800508471aec2f3804704aa4db2015c01d1dca1d0439f802b040e18842ec86431c464dcc2fa86c51cb63a4c00e873f0e82081c2ec85db0fd63b5476e8ee10da63b64000800504020f8c324860f0efe1f24775409384ae35ba015cee50e820e2c1c088e70056187c9fd86c5256900ae30f85bb1c464dcc72d940301260e2c1c0829d00020de41378e931db200ac766843d1aad00ae5d5802b04aa108c722402b8ab6153427280011c0200ac13f8c708b7756e41c38381067a0cfc30f800107160de4a018e2326e61904501826f0bb6396c46f8e211c0238747148de11c1a389413f86130c9201ac1f185ba91bf0e1c1c0833f1c7a23b446f83191dc1237e6fb88df1be523b65dc8ba704fe23b2484c0010009239e77288f311cd23de47b869f0d2a323247bcc7f0d2e34ba479c00107160de41c086430d8a1b1c14e826f1cb638f447488ed04fe2ef45df8419178523b60008e2104aa3bf2474cbaf175610645d848e79c720004708838b06f20e043218e570d8a1b1c14e8ebf04de3aec46fc27f04aa2e8a46cc27f023e104a46ac0010e7e0de439e83870be63edc84448d1803a0f2412082c5057a35b40ec957b1e0600c4a4d92c2919f0e0c1ba830080b7016c3d2937f2621104e1298412919b0074069953e91973fbc79281931e5d231e45f8a73069629ba45fc34d069e2f2a40ac1471ab1201652881e714e5175600e85fd118d020e00e80830015172e00c93668643075419081ce8b87464c7c8847722b1004e92f8013170115960f481f514a50fb61aa938287d710648bd403f8e12328a00ece2b100a205429788bf0b9617542e1863b0aca0074514899b282e1a5477c88b31146245439e8805007e0fb41f591b3046638c22eac5650baa079c48c45d59eaa25242e585d50e2615941db8709296222cc4518805102a14bc2b291b90eda245245fc565119607ec4a44565902a233445f8961003a20544668995131e232c4a4850d0a6215944c848cb91962052466c01d0b960fb42ea89950e261c2473c917a9067211441948cb8a6620122b2c7090357164425585650b3e21848f088490ec606ac28048bf803a233c0f2890890af1ba42b794ea90ab259c42b470f874a07721a8c3c506a117462c588568b673ef485b911c88430f1c91b43ef92ce53ba1dcc695104d0d461a993a283db1c248e241738dd6492a0b2c3c525f64ac200ec01d1c55041612c8253220100ae0008e171c1a12ec71240258002001412a8e5a803b17442e18805020a1dcc3b885a30b4200743448e6112ae3b4c76a920a803b00ac1d48805020a16842d187710ee6059432c8003241656944028025003a) (ReplayFast.packedGroup 6 0xb9447c85991252236c385816d209209f413f951285cb23e446d870b02da414a105c5d700360f142e68715005200941b8820b040a0c0c18088e10b9a1714103870b21ca0c541a4905311b606f494e80ad0c7a1dbc17288f891c3081400d8371004a082c1808303078e23e449489250552252ca8482e58b8a175c37e815b1be900a600d83c51261009600d83c5126200a400d83c7125223e4492892d0b320e8c0124029805223e2171c34303421fcc171402980360f1c014892885c7051c171402985ca006c1e383c5076a23842eb85cd0e2a174c01180290d62042c472897b12fa1a7c07a87091fcd239616193cb12b20c3c4ad48e192da25bc4b9830f8d3e03d462b42e58b32006c1e283b511660b944b6870b0ed61a7c4b742e580360f141da830f05ca23940f188e091cb1fec45985990e161dac18e869f11c90b9600d83c511d222cc2cc801b076a0b92474c5c50bae261403387712a421c0a187c59903d2257c18789808e9b1a4c2d9828104fe3eca306c39b11750de62678482861f0e6c012c23d1175006e3a6801b0b8a175c39e86ff124a0de41ee80250eea1acc187873d11d10c3e008842d0e7a174c10382051c4a392c733825304aa363477f953d057211c42458ef71d4618344d540258e9a0de41ee89250b8a1d3439e85d30ee61a24012401b8e9a0de41eb801b0b9a171431e874d06a6248a00dc74d003647741bc873d0b9a175c10582050e2a24c438589231df60c0c180830f09be356a491c9310bae173438a870b06b2236c788877303ea251200dc74d06f2082c102892306060c241ac874d0e7a0de42aa801b005a0f743ba80110e020582491c74d06f20f7400885550e7a17142eb86fd0e021dd23a6c74d0412082c1d5838f000619643cf88e6922b07e49f2474d8e9a245449183a711d217142eb82050dfe24948908255215d248e1ee89158e9a23e44a7892503d2198c4a287731295239e4a281e911f11d360019217074e1d341ea89148e9b0e9c1c88d5f125a239c0568357129e24c42bb874d11424784a30893a9233424486f82531f11245648a80ad0ba6171410382090bae24b44a786ff0dd642e487191490d121b0c14e914b04fe24a248ac5cd040e175c105892d068a24c43898336922324440d481b103663c92488c9111e8e069c7944911835e06948054909921224440cd81a51fe524464848f2903263cca484c1a90362067c79148f38af652da476cf27203610cc80945a58afa169433d94de91d324b4473c6eb129d237e1b88334823b187c38e41139c6a044c78f811d1ed923665208a151432198450d48d58006196493548b19cf63d22439c01f002a0382429c177068a1c341dd91f890570b141aa8304894b163c20c84a49027028409647ed8a460fd42b684cc8fd70e4c40947e98dda53aa3edc5f324a51756120925d053648542ea826c84cf0ebc32d426384c6099c1c74315862a0c4485a47cf813e02640174797816a014400e477f8f4a54ec24840938c46493c32780928def01f493a46a38c9e1894018468f8af616aa33bc18103062332339c0550cae105432fc5ff0a55185e3288613817211ba00ec01d23cd181e00e89d28c030074aa345e7803a35ea2efc01d17ed176600e8a3c8b7700743394565803a53da2afc01d0d45156e00e92608a6f0074a884387803a19da1c0c01d0ded089600e94e282ff007498a4169803a4c12049c01d02d100c600e85d8805f0074018402b8b8e11ba008c011012600ac0178a2902fe50c40bf8381070e0cd47018eb283fb5354249840e82ff0e1c112863102fe4e1c1c087a7066a1c5c743402f945200bc0088093005607f4318939302fe013c03a8381070e02a403a81c103dd07f60499393044900be0499393005e0894017939301260044000873d18023b9401595a50d660de41c083d726662f9429b8a75069e38247388d4b03fa232229bc3b70a5e2fe45fd92070cd100be77280110056024c5148631272605fc02780752b4a0de41c083d7266600bc14c86c929aa14bc054402fa72618c40bf8381070e00bc3d395bb06710b7e2b794fa8463013c20741efa5520ce411840b19c8e2282015c02b0126004439f87e91ab500ae04981ef0056024c008800103de1cf4772837907020e1c6ad8e8305be02c4a86448d884a108e911879285bf2294180934681631acc05887311d9902c66ad80011cee38247298d4b1c6639b42f182270c1a018c006842304f239fc05887da83df004404981ef252a0e041bc83d70a6e0b7c73a83cf0e62397216fc001070e0de418083810a9a1cf42ad8bd717960cdc24682de8a6f0de4000838700220c041c083d70abe14dc5e5455f868e39d20f7c38106f20f5c1c3833503de39d471e83111bd907be2aa854d17ae2c2c0f785a717bd14de16f873f0a9a1cf42ad86ff0d2217fc273448d8d224d1c27343fd8a5e28ba049ced100223b94000873f0e7a024c1fe90892b4a1b1c24680051cea0b7476e448d80020e2c1bc826f004a2e921fec01d00021d0439f8379070e0c0caa988d507fa4bfc2ec86211a9e23cc30043fd8b9a1902049ced100223b94000837907020e1c1eb8093060623543cb40939dca0044768848d07020de41eb8001071614dc1fe81c11e821b1c13793790092024c61581f3150d14de772838100220de41eb8f410abe187431085368abf))) (q (ReplayFast.packedGroup 6 0x20cc4c4883b135e128424f80e90d261a7c4b483c723e251a23ffc54507c6140c3b887ff07c615c441e47ff8ffe268241ec51309991ffe4cc89c28a8b23ec48388fb132616441f483e50a06261c28d854487c723ec41e83e31392241c1f288fb0a06261c28d898487c720f41f183e510a6146c26687ff130a24323ffc503107a21443ff88ea90a7140c41e885107c6267c3ff89a490a316441f483e70aee242a3ffc83d0e12164428183e907ca1dc4033958512ba1b8c4718cd31452146c280885110921ffc44a88f1137624744c1882910a625da478c6330e65238e478851b0a3e238a478c7090b220fa41f28501249222d4478921d130a243a478c91d03c623c2475c83d0a060f944d289210a362614266483d936a245c47d899311d626bc41e89b7137d0f8e2ba89c907c6254c4ae857507d20f941f389170b321e6c4d7883b0942127c07480f50d264cac4b4495d8a0626f2485c4cd0f36146c45990871215254e281895d138e254a4e4c8fb0a06261c4c989c78a3613321f1c0cd0aea140c1f189bd899a11ee28d8a2887c715d41f183e907ce245c2cc847a91d714bc0f188ea899b0fa41f283e70b221332243c771090d20f62cc83e507ce20f24dbc7730b59266629189988b5315f43b885a891f726dc1db88fb03ce245a265c6ed099526de2818a2893671be404549b180aa47ca4d3d36124ea16f400a841091f7146c4d348338b2a26ba323c40d2a1617fc323447988f220cc26245038a0623ea4d3c3e907ca269a4d6c7091c5e52c24d3c7092962164471748d38f36234a4d1c3c11bcd2676371874b0cb22b624cdc841098926662bb83e307d2520c37492d6931b1dcc99345038a060f941f3859913461dc43b681e7133226344c9869523d222d445b92490f12266c0ef84a693370fa41f287090a1523d634a8de6907b47a434a883c88f74ecc23d450383c6140a469c8b32961140e4cd85030b320fa41f385770fb21e6c45088b3084a1c843c9450391ea26c44e18503210e22dc3c489a711a602844ce89ab81d204aa4cec5ad210e22dc3c4859707ca0f9c2538695138e1dcc4ce49a78b2e0f941f380ed094126760f3899c9337266c4e1899b03ce140c2cc83e907ce264c4d785770fa622e42d691e90ee626fa4d1c5030b5926164c08984899b1e6c26645038a1a14cc28188eb1337164c1f483e50a8b1c2429ec9810a01140e296853d1086151428685930a06260692488b5210d15164da8571130114f6296850d1096151429e85030ae226d22a2c52d0a8a165c2c989ae8a8b212c28683e907ce140c4da8545130314341f183e90292131a281c3e907ca05bc28144cd90962602265c4cb0a7e13324cac99501de03ac5c64995990603b459f499184c20eea4c7c24106e60b2c137921500a600ba4c5c2c51ac526261f383e90f35261629f853d13031c242804347868e0d241a28aaa92ff15f42954105aaae04122dcc06f085e4f249de85b892fb01449bd81608ad315a4a4b94ee8fcf08f415387e692f74da49ba494f848e02fa3b0c0db1af11a8635087610a92156424993d68bab17e432880308037006c2ea4949803625224a2c01b12891e5e00d87968f9f006c3e74677803619da351c01b0d45024e00d809291a3006c46848cd8036233200ec01b0039180600d86008803006c20046db80361b6a2b2c01b0ac9157e00d855e9283006c6ea455b8036156a29bc01b0a6d0e1e00d83868703006c1c0422580360892018c01b006100be00d802e84c7098c10e46e580d61b9249ed2f30cb523e651981e713dd239e2c1931a91b715a429385891d1523161e091ee85cb0adc29c42058cce46aa0c2c52f1135006e17288f900360794462401b91f2239c00d8185129e0ea41028aad0ee6236c2d6852f127a48944a0428b81ea08f414546698cd225e645091e129e525cea3b908692df160c295496d8d9a193c3674215842a179a4b2c08124ad1b6617686d88b631d3c2d8496385f60d7a4b0c60318dd257e0e5909492b717cc2f8864692b30d5c38b495785f24e2a4a8c4dd0cad252e0269094863f0cac18f813e92930344112855b24a925160eb82252af5250e84f849089b3071c26c8712927f05040ee493b900a078c5fe8b0c8bab0f24120829b045a1cf41d885d5044a075c95b45d587621cf41e482412af64a3c2ea4105820a3dfa49ac59127fd098e00082628b4b1db42d24933829a38b2498c0451be124b621b8e7a86630dec198492986864d0a492c0012631248e03181b491ab030446a438d80960e3247fc3a924c51a062c18680842717bc10948e98be64d22472c5992afd174e1be85d28c2f121430b48e18bee4902141c28705051fa61e48afa8e9b1644a36422184424b2a38ac3852a851aa61d290008bb300046db45d78782386a1ddc00111fd0c761dd831c8ba70e2c2ec45cd878a1aaa258c4b109cd081e1d88685294d061610383b10309171606d8d88816302c490643158e9a3fa413e90d484131cf49db42058ba61714104820504da00ccaae4207840e0b9649981e711f1082e29985ac840f081c3b888e6840f0eac1ee894b293e174c2e686a9078a175c49489310d2e1c54a3e41858cfa5572016c571029a1fa2014c89b0af25172012c287050242c2011c58b0ed1006e2eb801b078a173438a8029004a0f1c1da8207004600b41058359030a) (q (ReplayFast.packedGroup 6 0x380ea8586e10d9d234e25588d29bdf37bca5848bb873a22ea700c51325f137ee16283089bef1dc4a4f4df5876214ac76d8f7c84eb4f5c13a4df387621a0c2f9852a9be3456c8c8843d1eb10c2e939830b2921378637b8de0933b09041e4899c91633d3474788b09bdb2b3c0a68aaa9bc318949c9829e9bb7118430f84589bab032406689ce977b1a5c5de4dcb94b205348ee8a56934711944d1417d82fa4caa690cd211605309e2c086f9184d372638487629b3b1e040b88d9c9b8331846c18cea9b77091c0174db780a243426d5c17102de27aa624cc491a6d36a62e38a029af7091c6bd4da787060dd41824da58e322c1a6cec71129e12236332888c9b2f1e0438c8b32942b162450a4d8d87e61162498c2251261032e0658a60911b162c2b386952a2a20bc40391e110c6223490e859f0e4a1af26c4c6bb2355361e2fd85ff2b1935fe5968667174131c634a8c709af70f249854d75845e0d7a4f4c0cd13d135be1f78b649ac703f407f802e9ac30fd4a674c37800230da638c0e918e12906094812b009203924c2c2411b6a55ec520800113092b7e06684650dd648e20fac1f503d2295234cc2a9047a0efc232869915bd19f65788af3074a4fba326c76f0756193433e82731ef209ba6afca6b14ae2b6c53147638b16259c3b1496d92da1b3a6aec3c125f92f6e1be86aa92db12544b6402597b600947da827f1f5d356e3308665152935663308665165d355e53d814d14dd354e1e08a549a9f1a5459c4bdba206432413e8fd4914b01644524753802a1d4a201c3c1080525ee0df897a85170aa414542638bfa098a4efc04513bd267e2f1821092630ec44cf43e5888e0f9225cc071097117ae2f589308a1f1d6412083c72af60ea45ed41ab8a1e06aa493c96b124d20560c8881491a30eb44684d4b81ae04b268bc8a32979335e7ec90cf04fa4422661caa7297a2a9265ac1491935328e1128128993f0f0434f89670ed1291e5238697143d11b634b8cfc849711b41254c93a2ee467c218915e831b0e740c64c37848230da642c3bb1d692ff60018bfd2af5315e62b86b0910f18fc8df4195809e1052030c061032a221a3cac2290f2a09ba641d021203e1cb480344098afe102427345b39ec641cc0ca902e862b0c542d94c718b1252fa62cc17f04d9315e1228c5898ab0f1447542dd85ba565a61bc22d0ba2020c1c74c018e4e1cb48da49c3971e15a45ad47538032270a338c7530ce251225fec659277d1746166822f0ba12fde3768b9697cb03bc5894bdb877609b25dec695153d2ee62f891da9763151c9d84baf870604fc0bf4bab88be11642fa92c8974f0d7c1eb406b9f7e436408b8f44801b01ac00648a590f622942954afb809e012c2734a7381d629ca55ed29904e5286e50d9110955b013cab74aa984820ea48eb9244952316f494b4a75a65e29d48ce86b9234d29d635b86bb233d29ce0768c848fa3075c3e84a43a88a09c24b6c6cd12da1ac24a9c0eb01de29820b4c3c707524cac7538953246648c472c816892a70f1c1208e43265600844a94a4184e617f41364869888210ec7a5478d8f1a21a251ec457009e117a461c549118526d637d89b48943162423284a0945b1a7c59a4a1b9ffe130c8754a19809e21ea4e9c7232371227e0278059039d035644f80d5005d05d60ba89dd028e28b24e4c45f08b217d420a405784e609c402b817e8cab195405e846e868f274c1a389c893a70d1c4e94a158b1a2dea4e9c34f06962aa24e4cabd069a324a4e3d351193e1ba464d434986922f5a4e1c2d10b92501244fc89f005d11763f7909f08b9132637484c8937f52ac6dd8ec922a126f61db83c118a926ee84f938b09c9043e7b18fd9021e3e6a4dac4092b29227e0bf889e935f4e4c9fd9236934b53bc66149a18d061c0a4cfc67d24292676165820893334eb487049938d5619f43b7864d06fa09bc05682f91ef9263e2b2896a931353bc385834528e9261e1d592b0930b05e4475855f0539260e57e869515d925de1ff852d08b125a629186ed0e7525763858cc492a748cc168490b8e16338a480c9011216282a4a3c70b17b90fbe2c583ee9243282c48ec1e5162d1eb62e087ac922f01cc0c7491390e64c5a487c53329cd243691191e8921707945b64907874a15dc3308d5d1139241637586e91969240e1d6882a920307dc50543e387c6506a47dd223294923c63858c3691d71cfc947487f9df22e22400c13f005d0f8e43f83e310011e0e1f1878291c71c2c66b48d791ae282c0f28a6486470c8c0c347e38c661ce235fc3c707520904a06875886cf1a5c33082af23ca1afc1b383650fc5235e0f88a0a90a719842b9869d88fa20bc40491e111522f6c91744c587e6131230ac69d0ec6185424f48519146345241ec99d0e9120ee1e38dda90671c2c5af47ff8a4a1ba4a2894828ba315944c744038d3e52721f4d485244653ba1f3c4030ea10f8e1f181f503f607a42b583e907ce241c46b858b2a521f4c45988ab29de24142e88921074a4834212948512061b8c48983a7297117461f181e903ea235c0fd890707d20f9ca9488b329de24141ab83c507560f6c987876f1202174448e43e387c6251a2a2c3531d69140e05a81cf1afa012401744cd847a23121f2c07727024b3a1f1c50314520f941f185710a2213321f2c7ff0a8a0f8c1f283e70ae2) (ReplayFast.packedGroup 6 0x6843f988d718290c760f38b50805b0edc01642e3807a17341418eb72b0a0eac3b7831d0b02196c3718a4b01960e6c16183bd28d2297c11e82e2863b56141d5876f14960ef4065839b06860b0ca34870b14be08f40d0831d0fe6235c5c945cd85063adcac280cb153a0a0c2e6885a854b0a945e24493978a03d4606436f919a124a141c283183d0c76161836f06390a0e8e3828307564c3c1a08a8b25622b745ef899916324bd460d428397662f148e38a8b0c1a0d649ea83ab07ae0ed41548697047a2f7c58c870b10d60e842cc82828c1b2a2c8e383ab25622ecc5e2823d16322f445ef85990c1926665e882c317bd2316050853103a90a264ec8bc5180a268c6064283918a22dc3f28289050626648724a9d83c62d82545c9e314fd292e5258ab694bf078c59e4a4b83c62d424f1c1e31631276634b8c8093ab0f3444849d18a620ffc3a848479266211c46b47e38a361f8a249c4910926102c235802e930b164c2cb8d2c89c3138419f475f9bfe1d7c9d349838e1251d438c474d8d3e1d324b6c55b039d254e07493e691af0e7498347b5873a4fb437687b490a34fb4a6289328fcf53b494947bb812a00ba39cc15102ae00ba065ca7f1276015c065469990a222ca1cfc345073d032e3dd869911ae1dcc4b680cb131a33441e2810712a5032e4b686990e72235c3b987e728d20e9c71583c30196294a4b6c69911ae1dcc4e589db12da263466883c513a20c3c4ea496d93960f0c39c88d70d82273a39cc6990ee61ce42bc881b1e020eaca56810701c637543f38a0b13b650944e887090d3e3dc40498f6e92a7230438b87091fd923064a98a9f01da295239cc7bb0d32230446b886506821ce428987390e1252ca483c3c31aa5230634c881b1e0252b42a287390fce230450547e783ca295453087e714a523064e589db13a20f0c27dc4650d3e13ea34cc7bb07021a6440d89211182241c53c48c18e1252f445089a913b522ee2c88709179a53f23eec58f0fb9206e4f281e514d51a6634c87bb93b2079452f473994c607944ee469987021dc434c8cd102121eec40d4381a65a278a067c9cd03ca294202bc93b00ae29fc3b980ad068216b42868381019e2b9452f8ae90e12125684388b3116a228c3c387390c62345436740cf94fe24ec02b8773019e263466883b5078a1c5c45d849514c922ee38b849515422bb4232869f1175125638491b8819f29fc49d805707021dcc2d684950a5a28a40678a6114ca106438491b90f8a45f2067ca7f00ae24ec3b98381092a16b429683c3019e51a41d388c1151e2bfc5768adf156923067158a82892b1dcc2d68539092a0e9ca34896d08aa2304335ce2f0259125657a8abb15fe2a544068af887033c0465083c507022b9424a8a5e870332841e283b50f3e19ac0338773015a16b41c08d6506bd0fae38483ea87031514056853906be0e0431b86cd0d2629e42328a7d14f613ee2b6870928e1129e27d84a6901b24cca62945a8cfb15f43b885aa80af24ec53f8057101915162c8859515d912565718a9d061e2b0202bc983092a2b9c57e8a6916062bc42c883c30ae611941d29225296225cc57b88b30dc61bac2bc87b311461e6c55c8f0f0952196402b8a4a892b260c1d4867d078e1d64120849515ca297c5718ae90d2a0e942bb891f12e61964375924504de2abc4c8854503121c5c7868ac0892b12545358a6114ca52f438489a91141125624a898515fd125624a8985874a19842b9889d123e228434a91e11c5912561e185991a4212545798d5f23d652742328575116622dc074879b0f124cac4c2849f10ce2b84278852d233119f633e8ae514be2b8c54e8ae9061e0e942bb8ac112e647743758aae8cfb19f45358a6114aa0e942ca93ee8cfb2ef42cc83c323d622cc4518cc31c2219f24c1cdf70ee2328408483c510362bf45348af1154a0c3c564481b8e2e2ef48ea87091c41203649d8a7f101a2b9c5458a5f15c647a445988b711461f941458a9d1bee4804574480d8d32203457e8a691a2e2c0a406cd5b1036294c5358a61019a203240dcd5b10362a3c57f8983074638c62b9891e9037356c8438d1711662bcc54a880708fb15d423e46999bee1e7c03387711b6217e434585cf0e26042434c8afd14d2206c5788aa50e121a7c07a8fa31fce38beab98e09816a042a34ccbbd23aa1c247068e0914ca1a645764e2d94c2421c5764d5f95e62bfc5358af908ca16541e18e1a9a2f0f0c84386c11166345c5494af59abe0f0c57a8e2ba40e38aa57aca8f15ea2b6c55a480da9fe15cc40644c989561322360c6c12961292e716852d09d1015e1d6814102aa0774060812d1496015a716c4ed0452523a715c57329fe48fc5434e29844a4d640964e2583ce2992710c70b1589379e2cc8de69c0336cca7f4d5f9abe294a667c58f199d22bea5888af1c0111f6066847c9c3b1a5c48f4ad595aa29a270dc56d11a5385e34b8e1188ca22ea6f3c69f01ea231256ac1e715a90c5e18b88e4931f0504a4549858b1e119475548bb81ea379a13dc70b068a22ec161827a8d33165c34c491397fa09041e383a9130a31544898edf0fd21a944c748c1825229040959573002e2302706c709151d38263848aa0892b1c2457f40cf92da033c365861b26a61902067c495019d38162bc84e88de3089413845378de214da6f0cde126c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131e0f495310b06131c0d58649112e2b6c58a4897972e20345ce4583aa620eac95881ab117607a458a86ed112e160a45dc1e91611131ea9881ab098e192445d81e9162922ee0f4858b162e24cc42188632a0d19262b583a1117619240f48b4c917707a45a7464983d216745aa8dd5114e22ac422878b0992076c1f48b4306ae14d40b588ba898f54c40d583ab098e561478092b10c9207a45bf8b8716f9192664a8b491952192465544c783d237d4a9883ab0ad64ac42634b87926621048f08da4898f131c5ca8b9116ba1c343b18b86898f131ca984897908e2c2a263c6ed098e160e4c48b5e898f1bb41d58847095624cc5ac88430b061c2426388970e6e33346cb4df5835607a42b58b53169e1c243b18b4a90d321a43644de7a10e34326f1c531039d3756a428b549b930dc49864dbda87a0cfa6ddd19d22b611dc7c948f5878623d22e6c1810b99327e2018d5a96eb149c64f4a1596ea28545c281738a4e05ca446c0cd111936060fd81e9168935ee0b381d71e7535960f48b4a998741c48cc84f522f5316e899825521b10b5e11e82d693a302844e84a478ad61622511ca470d3e1a5451149679b7a22823b1c6950ec5131e0a688b30f66210ca9493ed098e118c06094da8937317c62d849a908f0b0c1a28846835715ac0d548af828222ba2c3c58712ce330a6adc1fb16d1330e0fd95748b330fbc5ab41ab835654c228bc1fb16e1055e0fd8b72813f055c04f81d483eb02fc66141aba8b206ac1ac83a703d24864958837b1ab60e9458583e9162906ae1ac83a703d22ba40fa859924324ac4384837b1ab62e5c0d58b8e83eb07a41ac92e315d207d428685170a4247d40508a2883eb4f540f481f507de2d8a0facadd03ea357e57486971b91357605f8ae701fe2334a7a802e9ab7056c6a9c2e30ff639f2324c1770c91332e6868177199535365b2878117393486a418b6a819303240638b249a2f133c2404d15a7125014310845e8f530b146f187a90e71277e89484ff22711ea60ec8d7a8e3b1c7422d45eb8bd61ea44ef483dab0a20f256ccddb08c218f42f985f115b102fe12380fd08d6034c05f4cc38c46329e095812d01fe2332640cde5015131ee6cc812a925b47643534217a5c23a7a0aec15d042e532a458cf4d11623a3c4968e6497b749c438e43878c5e0e1a5e6c6bb17692cc66dd8e428d6b419c27f9170814701d405145d3a13a174c14f46258d6a189435b86b9237518968e186bb2379174e14d9233246218942e9479d84820eb43ce4af582ee552a52dca5b14c619a45354351a11a4c4c1a848c191825092574c1e9162d2b9e0958129012a23323ddc09b0f752b963cb81d28b13162464f4ae38d3e1a5c5c6428d9b0622cc45b88b90fca1f0c1464ae181ea03ac5244adf81b6204c4d14ac1825a2ae6094807101511ac6358861b0d9d090e1218aaf825252bc09643a38cc60e8c70e4a9d83f607a45b64a5f82823a72525c1f503d22cc20fac1f514be07a45258a9d27aa2cca54ec56b07dd297e0f481fb1669292e28c8b3a93c70ebc1f0449b87de126c3b146df8b924292168c6df05a111b634f846c92bb1c244ae498f919a04b2425d535109513b62bf892f07fe35342ac898f09d927662c4859e9347036c33f955b0b89264e384890a928701249a5483d875e1be478388288d37228c41e46498e221e04a29869a87c719241f148df81b619fc4a185c484bf077416d825e85af15dc1cd80cd11be53fc45088ab03421e2c16b48498dd61cdc44a88971092228c7524949877e51aa498c6770b9a233246fc667019a39bca7f48018136071440046ef847a379a151d4a50dde053415148d383024cc2435c7df1ead21a622d956324c9216e1b990a08ff7006400a818e8fbf21a46f8477d80f24a2414b47539eb254bc21a8f508e9b005c9424623813a025c017433583de0cd213ac6230061015e4f180568447542c13a40578446015c1d88993238d14d60ee814103a2073405085348c9b074c17d81ce8513006c07f8931128a2672141c94929e909960c181810449015e8e3805704461a1406d827101164c241ef812c80af088c8e3805719a20a2202bd1c700ae099456e828884cb088c1d891c700ae4ac414180d704ca0a2412083c704de087c262c5bd2462280a249c3c31c2d099611180d107624ac439e865904ca000c14483c7041205a407f8225027a166c33843438b0237d2141c2230762471c02b92b12af60a0c144cc1f1632124c14443178ede02b45ed864c850709041e38aa9041200643a982d124661082111c223075e0d0c1418e0f0dc619ec76d95850e9a2dbc68183c30ae21314684428d878608f434f80f50efa0c5c146474d85060d0c11183af1c1e1b8c33d8edb076e079c5c98b990ae213162c88513095652c446988b308c6210c26295448b331dbca8243438506471c111876f2a0a278c06542e39d9e073212ec39b047a1d32111cbb317a20d0c2c082e305061acc8e383cd0ede0eac05695850d5651a465392b106820ed45ef8659021a2f1438582c3073608f46ae81a111661fec58c8c050fbe0c6c2cc80cd04ba088caa8876a8fe755cc072855b1b011ed607e95248c1b0dcc46f45cd8596054ca64434385c60a0c8e3876f075602b4ac286ab28d24ac41a083b517a20d0c63d8c5d190e033416187b4868708f41cd8bdf0586) (ReplayFast.packedGroup 6 0x2f523c6c8fb0f251d8e0098bee8e3b23bc01847198c662fc2360c6c121ba1cbc88546c18e5a1cac86d46a58dfe19e47be4681963e1b045a4466b996632bc5448cb88baf4d8c07c459f8a26545a2cec7090786545a2ccc51325aa13222c5cdb30e910a161a282848b13004c5ef4587802633822b5c4ab0a260b7a11ec23d0bad157ea03956a8a4f33ec009c01325c511b623685268a6b09041e488eb0abe09041e488eb246e08bc61b856504dd149e635869518c5146645c94b081df27dc0778b40899729cc26540ef81de03ac5c7451786be02b2265cae114490ad67eb8fa909fe3f32157c2af056a2e8a250cfd71fa2126e2798fcc880701cc0c343efa9da4dca1f4c147029a29ea190c3732aed0a267c781db203909ee6f68147196907ee2a1849e83d31194667882f1ac106ae342937c8027004ca2c416980e604aa073c8a30f660e9478781dd0cb20304984402395c62b6c59f401383d206ac009802303f62b74352875906820ea4a3495870b3a1dd40b48b090b162c2c16180e7162907ee0fd8b0c841309041e4801b041203f407f855b0641055e06d881281cf541c3c688d6804707a40ab80e714960f042c5856b15c6008c45c88230b3e14645744157851206ac0ab958701ce2f0c1e081090b161c5c47b8023116a1ff44a38bdd04f6446a144c1e90a3206ac0ab958701ce15ac14483c1077a126a144c1ab073a004c050856b296222cc3d98843126604ac09680c101a20a240ee431782d6166a144c141052e073c2988b1482af07a454e80e70ad614640fd8b710e121d8c6ad40e783d206ac0ab80e72b0e004c050812b01d204b406880db01820a242b5859d052e1c741d2831707d248641ac8ae9076a37bc29a43e996860fa45a64317814204ac09685310cd60d645844157873a06ac00980a1025603a409680d101b60304144856b052e1c74085920d004222ac3c593ed03ba2c540a085310a05039e144856b01ce292c57485190e3222cc4518157061a161a073c1ab0026028409680db01ce04aa144c013035602842ce8317025620f407482891496327c92f42898356004c050812d0b3a20f4095831701cf03a40d580d1018207ec00980a107de0a5c14487b10f6e1ecc8f0881d1012218c6e080e713490fbe06081fb014206ac13282890f621edc3d991e1103a20244318dc110d2039e49e84a101ce143420b8d8c85130e742b593ed03ba100c0a08de28027004c5144207a36205ce3848946802706ac14481730b3a004c1d4883b035609041038add2b0e162c2b5859d0a4e07a41f7859f16b22d0c4318843099605a45ae40138b160a240b9856b0a4e145c1f7859f10c6228c0098157835607ec0f4815716ae483469084251b02056c3718902802715ac2c5859f10c220741f781730e8606ac0fd81e900262d5c00d8c7116d1145e0f485168acf160427488a509c90a2614481730a4e162c0d595870ad6159c2c48855181d159e29383ef09350a260b985270ad607ec0f48b711abe2cd20b9ca29035600442b581fb03d222340b983430512561c56e8b430ace2d22144cd810a4e1ea42cc417383560a240f4856b0d0207a40fd8b730b1605ca446c1ab11a20d0c0f48527149606ac4469587148e2dec2b38b5a91a30a240f481ab0ad62234340d5870d010a260d581e903f615ac4688f010512149c2cc483d95be20f446f48d183560c5c446c58b03d207ec2b58b6916ea2cd2265c14d099521a6631871919f1100e6328cf7080633b2265c3f509951c765a08b8508062e3a352cea9014204b406b824101b60ea4ac3946910d21a9436286c304de427c38e4869878e09042108a03271218dc434459b8a6225b22b3c5670b351ea61aa88d08b37149c1f743438cfe2b7c06d8343251a04a4096846b29850d0e33f85c5111a036c9bf41698482081c1e38cd115ba561c1a18659000608240b482d101fa166c338403f8a2600fa2bfc3550f510dbe2bf836e85470e741514223a7b6088a4ced459151513262b784c8930b16446ce45d1845a174249ec56713b1236e2b88dde917716445ff47df8a1a1f7a446c8df27ed057637d815c8f3b035c3ce458d8b1a26123bdc1d713391dbe5258c5285a304f416846718e7a19c230ac5950c29160e39f893c8027167400981e903f62dcc3bd81ab835607a45824569814214c41ff852188b2047423044c7814214c41ff8ad883f3041400241ab83d206ac0fc89e6835754c426381ab0a42160c05085311d5204b433583570ad22c222c1ca290a4e06ac29085830ede162c2938a15254e2c723b7c58b16aa4a9c5a44583898e15ac0d58583098e14842b586810b9a3574589852711b616245a046819386149c46d8d6e8b073594293858914960fbc6ae85cd16851486a988681098e06ac1d5876f2b0a160478092b10cb61b8c2c185270a4228a22c1c58311751a0697186810b3a1dd4a9893cf16fa15a658e856916151a0658d856b098e54c41d592b1170e14342938a2901421a04588888d16251a0634083ff1bb618f42304b8787de2c2a5bec1ab1611131e0f484c695cb0dd4a3344c7898e2c1256dcae31a9d131e0fc81e9098e279a527d5850ede361c206498993123e0412b8a4e931342a4757910c90ef2b940ea466b81422b9443b4521814219ac75444c783d21484263489782561e5c096464980f634522c1c9891615)) (q (ReplayFast.packedGroup 6 0x2e3468f8d111a5e336c2b683f50956212c6ff4999a8f226640f18b8c933315c40a481e317362e0c2c784651b5d004e0098998854b004c15240578026015a065c0130195200e0098802958f004c5634b2b802632da533c01314cd2ca60098b3c9547004c5514b2780263242526c01314992c8e0098d3c9643004c6934a3f802628fa58cc01318b92c060098c9695df004c6634ae980263392571c01317252b860098cdc95b7004c6814ad98026321a55bc0131a692a760098c4a9517004c6964a8980262e6253fc0131a4529ce0098d089497004c69c41ff802607fa523c0131701285e0098b60942b004c5a849f580262dba4ecc01313e9270e0098d0e9357004c67849a5802630ca4bcc013195925b60098ab692d3004c65d494980262c0249fc013142d24f60098c38926b004c627493380262caa48cc013187d240e0098c4691fb004c53f48fb8026306a477c013178923ae0098bb291cf004c61048d780263052468c013180922960098c1e9137004c694488d80263362443c013181921fe0098c8a90d7004c6344869802634ca431c01315dd213e0098b8a907b004c658482f80262e7a411c5790a5e156c2eb448d8e5a1c9c24647fd82b61be427441fb8d2a106428d81fa8fdb404c812843120351dae05a812326991da600981f301951d860f983168a332dcc18b81e514750c5e18b8d0c894f005c00a879d02150c5e5b9831719d2566c28c850d094e492445a8de68b3f0f0c34a870903f7163c3b588b5116e49243c481fb0a011466686831719d233fc20c851b0e1245c43e29198862f0c5c5b944a780261c242c98d0f126a14040b784ab15ae14bc68343179a1a0f0c28c884f062e341c2538ad702de22ea253c013062e341c687884f014214cc45d8d07078616440b58ccb03a60d541a089c70e12167a18bc0131a1e1f0c1e185910a5a1c042d6855319fe1d84050934f0e120c5c63684a719ea24bc1ff86c71bb61c6a3b0c1e315ad0c5e0508ea901d203fc07e831703c1129e1e184650b221a7c3b588b3116e22e43c487c3094e15d43cd4681a2b24f6c7c845d18e7e1d04018452186e24c0227ec01327a1095e48c825504ae3dda0f4c57508ca07a427e852083d331cc0f48c888a432de40f48b94872715cc2c9831d88ca360c45988b711721e6c3c487c3094d08262bb80cd29fe199c23288a9115620243c5847f2902077201fc521007e004c02b85d100260c7201fc209007e0acc3f58868807f08241c9868110c2079c2c8803f163a52d42978b148d0308241c9866b92f248321cac07d24210e4e1c983b70e121644a5888b5249219ac0f38b530eda52d41058b4b0a1a14bc5a3946516990e4e1ca824f0aee1d0c1db94b111661ecc45184251e1e079c37187df0cb21a04297857911e6030449f85d68697028432142838af623f2104c20905061d841a5839303ce2e721c9c34b241a22840f391e110fd0d2e009834b07261acc1db87090fd652c445988b511461e1c3b481e7173e53e441147698dd61d1c35d87348ec3004c18e8209050621ac35987770cd60edca5888b3114652f478781e70cb22d2458f87498ec21a3a141c20905060e6400985d103ce2e622e8c013076e487c0f38b9e8733004c5e8428384120a0c431839910d5129e2c889490d3e03d42534399905e0e5c1db94b11166228c3d988df0ba214bc2bc81850aa219ac2bb874907321b8c32c84e9005205040ee80c123d919ae0f38b548ba3174433481e7169917461db85910cd50a0e104828310aa0edc90f81e7165d0a0e3fe883d0fda14bc44d8585076e079c5ce8b89241a22848f094610ed2360c5af86931676173412083c924ba0a743da80ff1ac6174414147ed91be079c3ef8b7f173a2e44906814d114e22ac422878b0fda4fb451480c1102520f61db921f1077079c58e48238b2200fc1db921f03ce2e5a3fec83d0b2200fca7c883a8413208c3fe820910d121ae0f38b4e90d3079c584486383ce2d4a3f1c50d13050826104852183ce2c5a104c0130696015c290852f11020edc38485910fd652c445a88b70f0e1e2443082ad0fc628a405087010b5a04ac09685510aae03a406b820903ce218a104c01300ae14bc2be8d630412054c38b84e90dc61d3c6c4873490c7008c59c94bf166d21860f38b1a8a43004c02b8521107a21844318533014222040f383b717122dfc4d593e690c31484430486383ce2dda430c83d03ce18cc1a58b9110fe51cc4b4483d83ce2e6a290c01306960edc1d880570afa1c242c894b1007e22d43c3883b0fc628a429980a1110204ac09686730a4120ee0f38b948ffb20bc411883b0ffa004c02b857d0a5e226c2d685510aa6210c41e885583ce2ca2421c3ff125e1d3c272483d876e52c445a87870e120d2c0f38a290fc62cb241dc823076e1ff40f38b29165a1c24a58834b116a1e1c41d87e3164520ee00980570a5e15f42d38551014204ac09680b50fe51ff60f38b290b221ff2411c01300ae52b49aa94b50b0a14bc41148318cf6239c5d889b11af1208e411882f83ce2c7a411c1e70ffb2ca401f8b268fbf1f7c5a686e916a91f7e3758bf6814b0294590463f8fbe221c31f91450e5247323efc6e3106218fc8e0872f228d1ede43587df22ce37c23d8c0131631003686591af234241bc8b0800d22091ea63d48c190dd62f3a3d4c6e90dda) (q (ReplayFast.packedGroup 6 0x2b48ee83370ee62f4c23e8b5505ce32ca23ed1dd1612477405683370ee62f4c004930f06ea519c07483c906e60ce40b5875908fa30bc173c2e723d111f68ee80ad066e1dcc5e98009261e0dd4a3380e907920dcc90088a10f7a4784746433780124c3c1ba946701d20f241b9833902d6477450a88e50f8622e4843896880130024056425784ae3a12004c00905220f248ee930f06e60eac19b8339045e0a6423e80bf0d3a267433b88d30f76049234ec7730af604ac09480490cee02a49199231250e08cc37f84510c7d11f698783a907560e443498bfd0ee611f4333c6670d3a563c604469d8cc619845d64667980e2ed43338c2288fb11f46038c231c622c6a23ec47d176e2d44582447d88fa2c74588869d162511f68f588b3100e228c7878c0908fa30425fed30f07560ea45ff8bfd23561c2447d42918792531a004c29100112ffe361868c97fb239c475866711a113861e484e097ef051c5e94bf597ea404480f843b20392fd65fa9031085e405a5fac43517e9197e206950b0cbd2fbe5f781a70352449489e843122552fbe5f7901d20622fd6218901497df06cc803843520192f7e8bd91a30862458a4d0ca2f207d10ce891912908663d122c1c65b249e160c4d04bd1a24644bc21d91308d3b15dc066869c97032e041b04bc58c7a376c32141a3a0aa3d140d1912e97672ecc60746978d2a1a5c5df4bb3a8662c6a3a9c7532a5e110421b917296a72d4c5f34b5996b2301a5cfc1e303e62d9a5cccb93172f008c0f5846c97272e4c0d9819d20ed2e4e89f819f20ad2e2e2f28135214e55325c3c4e924ca25fa2a4c54926c52e0ea6a88f286930d3c1a44b81875a37ea5bfc309058a0d825bed38701152dee27984f520f92de60f981e316e12dde1708bd286030d841804b7595f602a234fd40301021d4234ec6610d390efe5b88cfd077e165c07a81e10d3e36525b7c8af1a612d862ff897e96b31a5c34a8c7696af31ac67e8b711a160c3c664431d96e233f42cb8c0718d633f45b88d0b0aea0c725a9c1e71621124e2498be696a315dc48f449397d22fc4586849317752d26a6a840f23e625ba2a5c54b21312d1e01f89c6964715ec3478d790aa6535a45ec54b11792b8e5b38c6119de33ac1878cc0935b2f24a808bf52279266e667899a9177078c06545018a022e6a457c1e70a01200e40194b090d3144c25589ac8a0321a45408b950956144c2b883b70b221c24a5888b5249222ec280816b082e22bc5bc8419171922be29980a108b2073c1f988ae950307cc540486980ae21a43348b22957f147ca8c4a4d874a15dc375858a84cf15f41334a3f821246ca4f0cecf03a92766a588cf8930b16b49a285a692cf259c900493f8c662fea471c70911c5145e7138516926b0154096492d8e1222eca29921c91af12ac4c248d5926a015c49f48498b221c2428f8848908f048c43b4803a8a622ea332d19510ce46620fdc70903f5176e37586e9186115760f28ae28a9f079450a44b983ca24ca256c92f0aa61c0222ec5bd1c99065e8349131032e409215fc1c5284108ce937892c844f356459286631709061e6bf8b8282f723643cf8a3f127e1994526415f82de05c45b140dd82f6075c06e8d6301fe02440058051119a032c0c38d4281bb0ddc1e383d7000619640bd838906ee08cc5fe957b04de12e47bc808300f201ec03e80dd05ee350c06740ddaaf60374001865907120ddc13781d70aba09e4952909f043e057c72085db044e20546ab42278006370c6e28dd31a821aec256822684670764081817b000619641bb956913c21e7c3e08d3f0006196455f88d882f711741ab817b07120f1c119829d140601ec9c485dd0c42002c02a8847145108ce1bb80030cb208cc22e835902f60e249fd8a29057e190c40188471cbe427c1378e1904aa23aa15fc45d04660f1c1ab83590d56236a119c17b07120f1c5148233057e4fec14e42bf82f628a422e83770f82190c1ab83590aae153c42388d501fe169c00a83770a5e4f0443694d512fe27ec3d489211e123b0420c82be91ab11740bd83770f82190c514884703ae076401780550015211e72781cb1a8d08ce22e817b06ee1f04321835703ae076403d9389005e002c02a82328f831dcca3445b78016020c1c483770006196413785b688bb0f1c1bb83d682f70ddc1e383d703ae0d641ab817b1ac603fc005805503ae07643e787fb0ea2166c29988d70732162442388fa82f7000c32c81d703b20e241bb80e902f600bc03e845d04de4d2c69f89f91b0a23546b9445d86ae0d641a081d703b21f3c10c845d17fa14cc4ec87c112412d060ef9050967b51443a24b3782363e5259acf5d033641b20f6c51f03d9276612083a913b2015ca54935c93b324544ec4aa38e122482533caa301ea299a597c5f50bf61b3a4ccd08d26e51f061cc87c10b11236e3d888e70732212e851858890830dcc6d64801837e200227dd555294111e604a823487b7114c027886c83d314341d7865b0dc6493c32c81e919fa34146798d0b0ada119425583db19ce14cc0658ccf1082236a1edc4650ada0fd423c41e98a1a0ebc4cc80cb06b2334c2998f4f07b61d6c1da83c703d22e546958d3119be0c3c64441e990962cbc27d81e917052cbe0848d251216346447b83f522dd13ee2cb8b2f19aa13ec62f4b2f8ebe03d40f48c7c9097) (ReplayFast.packedGroup 6 0xf1c6f2804b0ab612b40544159824a04b43128159025614b400880ff119a0f1c3e883d509ba2f6c43883b88e97078c1a6c70910650b2e1a682ca8d531c245628a65156a428c57f44e3a35646c435b910682b3049409580ff025a233409b8155078e15e4312877319420024a7385550fa20f540ac933d1a8a13920acc717176212b427186430c7d04961e386a902b203fc6f2812482b31aa41e38ca10c4a1dcc2bc800902b204a40968bdb0e2e012c6b180a902aa04dc296835f0e96138c3cc863e8e9713948f184568ddb1c24478415982a605646b18e428d530f1c00480512ae6039407e8e428c4b02b428d8625039216b2312c0ad078e0f741b9851b0c4a16b4299852f039604b49ed812b01d232840048de1078e389c34886a911da1bb43a5814d17a91d2e96c91b68ddb2c546098bcf13823062354cbf9161e2f643af8bfa8c4b1a3c6ae85ad0aa2070c0e4813e8bb7013c640451b878e002428b43eb8e2e28a45ef81e30e162d0a1dcc9bf14510da68d581e3044d0b2e38b836905962d6c1f58b5e85970b0c49482ca86d30da453542cb9fc62e72160cff503363caa148c5c1257d00261e382c100122194165829119420e6a1d5c6df26250e6e58d8c1d1382308a196cb1b182e1e3461142998dd61bb469b4009858200241e3832d053226341dc429986ae0d0416082cb05220024383839b05321bac44c850d0b5a1dcca2a8a9287370b041a0829100121c1c1cd82990dd6176c1ab834105960a448ee8577075629a428d8afc8757078c1d545db8ee616b4286889885330d5c16083c719420a621dcc867246d0b2e35982c1078e328400483b9065a219c21082cb0c3a117453a42cb8d660b2a1dcc3c705820f5c1ba87590d6632840048867053a08bc165c7130b821eb431e8a7485234774584829106ae47740f18a6e85230b041e38ca100121c1c8ee875907ae21941c8837517a60a4416583b90c4a30d43c988b3114622742128c2d0dc6176c05f88228c4b2f4c383879310be2f521f4c53310260284423812a85974774160886517a60f1c3ac8ca100121c1c16583b996aa2c7c90088a123c248745a542cba3ba0b044328bd30eb20f1c65080090e0e078c55d82cb150d0b0616091dd07310b9e4d294ff12f10b0616080090e0e25c43d842cb88464802160c05711cd002600483e88547078c41741698e1232f2004c169078e3284004835705332a0c0f18b1c82d300241ab91dd05461aa40f191dd00120d5c15186a906820a641608169025204ac1d580490ee602a429685ac85830a641518579078e328400483570d6605a4094812b009202a4380852d05ce15442aa85571ba254b40be868885334774004835705461aa41e38ca1068203fc165829907721acc91992310dfe2c240a386eb1fc60b0419f934120550ee6165829923ba00241ab82a30d520d041d587c110b605ac58b884916110b2e8ee800906ae0a8c35483410fd20b2c1d5cbd317361bac55f42cb854615e48ee800906ae1aa407f87e907561ffc2d385550b5a0f5407e80dd0aee0e941e38ca10c4a12b4173812d248a188c11382cb0e960e3c450828f23c20cfc1dc8133028e2c4c34a90368c4b190c51485290c491ffe29686430e7729d458d43ab874a47742bb86590e9622848f083ab07722f4a1d5c3a50aee19643a588ab0f16229c3c391dd00120d5c15186a90682051c37581dd01820eac3ff8a290a1a2f2439d43b9969e0ee45a547e9878e1fa23ffc57900120d5c0b4854916ea04b21d5c52d0b5a1dcc38085530aa215e41e38ca1025a4aac57d8aa90d190b9e29685ad07aa1c042ab85550aa212b42bc91dd05ce1d44095909f00aa02d444580e485cf2bec091817d075603920b4c0ff02d20b9a3f4c7c10ee61b2c1ba85ad0d9a17c414e852d1aea1902354ca6f0aee0e941a086eb06d2146c57683c3241a22848f0922f23d62bf434987730d961b342d686590c62143459e451b8dd625ca1b4c6eb019615dc5329519243e143428d83690a9228a452f8d1c8d3b15f402b43e980120d5c4ce42a387d20a8c8ee874300121a441ab81630d521a740a3903e8d3b1d0c348903f02921a72354c3e923ba1d0c2b5c1e30fbd0fa68ee800906ae29bc1f48a7b0ad629f2151c00906ae0a8c47e82a309c3078c3d8441383b2037452043ab848e1fa2151c0090ee60f548ee87430d220d5c0b1857706820f2413c810d07562f4c375923f114e22ac3fa878b28f60a8c354814d27da0b048018dd91bae0e3c209825304821ffc54943aba3ba1d0c348835702c615dc1d584e10f7b078c58a469d83c62d32270ca63156648fc4868aea8757520c45091e1075629448f48a7887571ba40a4902a843308649ab804d02590cde36f937285cf00241ab91dd153603fc270400980124c3c1ba946701d20f241b9833902d60eac05682e7066e1a7441788e50f8622e48438a4a8d3b05ac3b98ba111ca1f0c45c90871a750cde173833700124c3c1ba946701d20f241b9833902d602b434e8773241a22843de88e516351a76004930f06ea0f241b9833928ce03a419b816b241a22843de88e50f6111f690f8a8885cf0cdc004930f06ea519c07483c906e60ce40b583ab0eb20b9c23e914311c911f65898b050d2a480445091e1104e2c5a173cc1105ce2c7219bc009261e0dd4a3380e907920dcc19c816b0756)))) (q (q (ReplayFast.packedGroup 6 0x45e48b08431234113160fb895c891f2824508866914010d261a48a7087c30ebc1f0445f9f963f342188fd287c31db41f0412588be0492240cb2f10d911a649b8a0d08b7116c1dc44138e86055a203c3f514510fae28485410a0d0e7e2c9859c873714a4514438b89561f721b4c4cf11850d16374858a86371c2448040c9819227a44f743199212032a177c16f02da2f72117c22f252205e2168c1e316d90b2e83490590862416a15bc2b71e163b12161d09d05860a54165845f14510b2e19581bf03110b0e14a832b085a25ec3a942b7882e3b14217843521d90a7625588a1114e53746674299922247d406542939652270443f415d87524a9494085f102b902c60588256851f3d840909106850b06849164257922a359a11dc84f1b062ca2058c05701621dd411d921906fa0ea4a54815715ba23bc44387b111a20e4c47d423bab0e015c46d40b1922a359c1d4942f00ae51a4056835901621dbc5948b1921462c9a058c0ad06b2015c1d4942f047602c4574423b815a0d6402b88e70aee0e7c1cc40b1960202c444641a18e160ef41a282c323c21fe414281a10eca0c6c594823b28bd09263848a0a848f1dcc105417d85322f4a0abc91502ad05661b882a082af239c09cc0571acd04161e6803e81f304140528539014a03e40b180cb020a18943b9812d001237845148139020a04b407c80a900120f1c6f28375174d04e6027864306be2fba082c0a5078e328431280f900661dcc00488130432032c1af8189020a0e6c5e941058e2e1a4434683690dda095c3d48667033a41fa07cc12d006602943128773078e32840048add01f2032c08285390a1a1a3422a8a7503c62e545cd88d716c50416918941d019604140f18b0481f32b7406583a71d6a00cc1e38ca10c4a1dcc346812d014a002409484130a9203f407f80f90c46027416381570aaa04e20abc2c70a92032c34685a70a9a04e62ef829302ae062409f82f702b204e44c48bb482b31c5c27186ed1312067c0f18227106613cc8304157888e109c065868d14ea301c2e1813983c62e5428a8b9a81f3190ca2b80a9009e1c5c6f083ea80671d6412086250ee60f1c6508009098a04e41af80f90a1e1d04019896a827304e41e38009048218943b984c50752029456e8533102602840ab80d7025637346b1821f0c9211649c6826f0d460a7209cc24100120f1c00880f915ba04e41238d988273189400880f915ba0f1c00482410ee613143ac83a9014a04ac06e80ff071e0b440ac817d039e04e40c7417d8fa231bc9f1826c82b303f412085a10b4604b42b180db0caa36a423740f9878e002412086250ee613143ac80a519420d7c6b6879d0a1e05846b180db0b76366472480cb07ee350c49340a580120f1c05282410eb20564216801101f214bc1af8d6d0f3a358c63d40f98c4a02941208773078e03e40be862502b210b400880a50eb209041d4877300120f1c1af86431ada143c11280db1bca1e54458417d8c4a1dcc0ac842d014a190c56e8011030a1d4c2ab817d048f026c0918aa882b3029412086250ee60f1c00481590a5e131407c8a290142558c5d5815d9aa210820acc0a50eb209041d483c71942002451485790a5a1c042a485550aae0e3c0ac84e705de00a20acc405080e20d436c84e881f32f6c2e940a5814a14b451480a50a5a0adc21486250ee60f1c07c837507ae029429682b70c86168400482cb048e0e2c1c48ca102b204a4520804912be0a7c918815d0e2e05cc5ef415da5ee120a0acc52d0c860a4c147871704920e0c31781591ac60d7c379815d006105660c48717214e532426e815917bd0ade052852d00120b2c0c480f907061894095812d1bc20adc4df84dd00aa53246b142b78ee6190a052c0f9048e18943b980a5025604b407f82b70ea2101c1ff80e4814b15242bc8009059618941e380f906ea0f5c12382490ee6328457d818906be429c6b1802f0c4629042e980750c8626d43448a290e2e246c5e48469090243048c4918520be0c64052448196f62c5a234c71722fe41d48e08fdb253610644a342cb878e03e41ba83d7048e0e0c2bc86250ee614bc2a482cb012a2002165c247025604b407f87f313a20ade6f0821b8c8604963a98a2881f304942bc86250ee60f1c650800901f22b74297854909d2139c36f85ff0dfe48cc50140f9824a0f1c004818901f2429c15b40f981f2104c312877300120f1c26282cb190a086a165c00901f20f1c65086250ee61c5c165812d025203f45ed8d630c46013c32183eb94522f7c3768105800a1a3408242cb8012062407c80cb078e18943b981252ae6390c5ed81231ac6242402a852d03eb190c1dc40f98012189438b81250ee60f1c65080f915ba1bcc0c490a703ea03644668d631bca04aa0fac1f50af204b46f285db06de123c54c845d0ba903e616581250af218943b983c7194214bc6ae84c70a9213a40eb801101f2102437f88f3271a48cc1ea884705410b2e09286250ee60f1c65082cb03ea329c6f285db119a0dbc6a28a98859700240c48125078e0adea648373174d05663a586a881f3351407c8e410b421202092c5790c4a1dcc1e38ca10012050409280bf02b2012c6f2802f0ab6075c0aa81370f1a11746a2879309ca1684296801124e60adc23482b90e2e28a45ef86a903c60b2c1f5479388ba4cdc501478d817e) (q (ReplayFast.packedGroup 6 0x15dc0f18a17142a48fc0d088a0892737ac27a84f320a511b65bd907509fe470222fd18d2302419427b89208867032c29786e087eb412c6f584f721f50efe12083a9078e0e3a076d05f22fe13dc8c440eb81d62f9458340eb81d603b45df436590ae1324374856f06ca211468d4227894a28a20c3c227030d0ec6114875b1b16135437d841115f647d21a4c6c914ea283a18ec45b27f61b3218cd32103e60b2e0f189ec857b1c5c31f421f97d605345e541fb83ce34020d5cd63053d05460ea8911019504fe0e78318803b00740d8819f1e69007683b819b1ecd006e02b801d027e006c3b88673039616b200dc151003a04fc02b94ad0142190c34e8429043e0ec40d5865f1452006c7bd82bd055a0edc5e181fb177d0af6084846d1925054600e813f00ae52b405086430d3a10a410f83b10356197c5148095013600cc15b80270ef61c5c5ef895d007e05442f382bd0396070418294a105960c741a485510e9e16aa1a4d37f0ed6077c22f431daa023e7215ec0a10c8628a404a85491002079c4d6413f9276015c09f87710ce6328441482bc827f007402b83b112761dc4033867d0ce632842d683df0aa20dec1be83c50a7209b40c48097044a258c09f43018032008405442b7844a358c09441e98c6628a200dc1ab0036032c15b834900ae52b434e8b79079a1dc43398ca103d20af61e2835e80370adc00e81ab0692006c5568057295a301c05081cb1452190c33982bd1a0a1c641fa915a857b079c28042b7803a06ac1a4801b155a015ca56869d07621cf42d385ad0aae1dc43a782bd16f2032c05081c5145210a432193dd17a20adc13783cf04820c7215ecb790196028451484290c860adc3f684df057a2f4c01f8492857b0af41aa831d079e2f4200dc3490356015c00e94ad0d3a0ec4033852b0d060654180801b077e2de406543bf814228a4214864317ea131c26f882b09cd006e02b869d06020d2400e81ab076214ac341819500ce52b40258b79019602840e28a290852190c5e882b709be0f3c18e801b0ef6358a180c69d076214ac32c80030cb60d240d5801d00ae1684180804b038e0584ab285e48603015c1d8869d069206ac29586590006019ca56873d077e14cc06586a3069e10cc8048361057a0c02219c0cb069e1a8c25343bf8866015c1d8869d069200740d5852b0d06065403394ad14520efc0e58429098e1fb426f898b09cf2f4c975854089bf1c5c2ed8bde877f032c26f83bf15720134a658d9e89bf0d3c5fb84a786c64022219c057003a52b42dd435d844a31621a4c1ab043e0d2402b94ad06ba14b4321435d8356087c02b80cb295a0d742d6421f8356007434e805707620614050852f013602542a885ad0a52159c3fe84e70dea1d3c10f81530de106ae00e805711022df40d543bf84d22e0418343b9817a04a21a4c057295a032c1a4835d8ee22de21a4c057003a52b434e83b10cb616b4414938709be14b4514842917ee1fb21a3c4530c850c0602b94ad03e60efa0d1cbc508c1007600e869d034611846f98057295a0c0430f863c8603068c00e8057295a1164354401d803a04aa015c62d0c42116a00ec1a300ae52b46a58775003a1d0407f80fd00ae00cc0d181ab005e1dec015835d03120d1a14cc433145100ae3a080ff01fa00bc3bd801d00ae0ec401981a30356179c0c4836106020c1406582f9069100761dc87530e8203fc4a280fd0482068c0d580570d3a0ec439e802b02c6129c2f3802f003a55942b1846f0ca225fc14c826e80570ee43a9874101fe03f40d181ab00ae52b434e873d0a661ce409686f701ae116c6bd8df3005618ea1dcc7530e8203fc4a28057076203f40198241034652b434e85510b42493c32d812d0d0608943bd85830f1a04fc49d85330f261bdc1dc47938a661ce4a76863a8f1b06243bac5330dee07d22c1c3b106f60b1c2c147538e82015c0d194ad0a5a37840fa4751804605bc47b47418e8203440964741834606ac02b94ad052e042c03e845b0e82032c0848b350e87078c01146a382921a8a3a0c5330c851be601380210215124e0a68d04868f0734065834711950d261a488ca85331564237813f05fe4f320d1c1a30df2136c14c41a3892619cc0d1812a8ce7015c3b880ac8347068c14cc12d0d3a0ec406d86728347068c25381a300ae124c3a089b3295a0ec409680cb05321e5c5c58d6302122e620d1c4930e8204b406d80cb1222231cabc81a28ce3035c338474190ee04b2249c493025919c66da874c877f31ac32483be8bcb009c33844938d3a179404583b10ce6035c37c805700ce04ac2a48b870926358c3bd815302aa0d72249c5e507621be404580d70d3a015c2a48b870ce6019ca56893b02b600fc24946f98d3a0ec429586590006196c04580570b4204b40688673099e19c22f2c69d0762179426d94d10ce604b22f2c69d076204b406d86730bca1be43768741039e09941ad474186c61bb602b86d98ee216b2230c7b708c228a234bc69717651aa651486430f6d1a8e0f98d048c932dc40b78d0a8bb72574457890a8bab2dbc68245bb88aa190a1a7c34f17e116767ae81a5205115f679f854d834a3ff22a0c2e1000914a643d8b610821146e2be841288331064514429385262c9a272c4e524e914563b9851a8a131a4440a87a9201d141e38b91b889cb48446f49256898f) (ReplayFast.packedGroup 6 0x364a17acd670aa2109490686e3144e056c70242758daa09d20dfc7df03ca28ba006c1bf01da0284209800d06ae072c17a8b0b077a1b6458e921f12410bd60df8413001a03b4050835703961b6417a81e514210bd685181e513fd06fe00680ed01420d6458481e513f903b617a800d037e0d5c0e58959076e03b21e5c93f183903b600681cb12b210a417a8643037e0d5c076894723450ede0f48c1d08f60ca40f48af517c10e1e0f48a0e85eb003420981cb136d02660f28098801b0034088408b8116139c4f9408b83ca022a15bc8f903ee1322088c1110132279a0e2c04f0556103a04cc1f71619023e0f281e729c900360068413037e072c0e280a10136023c08280990a9210a41558b4704621a44158d17922c210bc8cb42ab8af2265a102c43122c10266316864303562fc45868be917ce02641e1895283570bd40f3832881332c345f6847b2895023e05081cb037e104c04c8355012a026c00681c5068216b42a494a10f76076404782ab09de190c363862d056206ac15b81e70e2e257418b820515c50ade0f38317187a30945f4839315c50aae1c382ab044a2ebc15b83ad0d9209b41e585d885570e1c31682aa870f079c38b895d23460bd60f48bf0811f023c155862d075e04249188d63043a2cc41bd830903ce1b8c5f6847b073d023e2a485ad003608945d783ad011e4d3a158c225175e47ea155c1e7062e2fb45f38ba91c022f5a04cc3550e2e02840e5842901322da45b6870908f610b204cc413039615241aa8095013602840068413037e072c0e294a10f7616b415880bf08521c5c04c8643065203b441991c081330ac405f823108521c5c45e809909de21bc36382ab0b862c42155c22502460a7c7d894e91bd62cea04cc0bf23220264060917108621a0204cc2ab01310ac62bc9540813302fc04c42ab9ac6253a04cc2310c5a1c5c588894d0132310c2e186c30c5e1594a748deb1436304a05fc47b0a3a2e4204ccb1104620edc1a086e307be0bd41ae939b072e53a42e183d1285a203c40891e111461fc46a6400d882606fc0e581c50af60034050809b012a539c2a885ad085212fc04c810506aa528415887170f76233405f823708be253436186c70de60e1a04cd4e70aa22da45b684190556233404c44bf8826072ca7385570aaa154404a809b014215ec0df81c5097e18b41a182ab0f76233405f823708be0f0c32c84e902521b8c05d850306aa00fc0c683170e8e141645091e113b2421c6c18c668a070d6c1e582ed05ea0e3a25fc4130396025404d80a1037e0714158445f97062372158d4e70aa24d3c14488cd05575284569835a851316b4a7385510af62374479874f09d25352006c00d02230794773400d801a072c20981c50222243c2d684cb0aa623cc48087f70bf6114c38482890eda19fc158932924a6441a144c8f3269e1a143a782b1265104460e5920f13ce102400689010852106423d80d59f1e04447e7409988f60a22006c00d13ce24040e58413001a137c02481bf038a0264214847b083203540ef905c8133137c2cb809909964c5c27384ab0a261c2484388b5249214140ef8fd0801b079400640d59aee10a423d84191f9d00360e5800d06aa0354155440983ee2da2194c1e916350aae48087172b05035620981c5120211ec28984cb011707dc5b5400d8396104c006857b068216b42d3876d0b0a240438480d50556022c37195170e6e0edc44a8b6913521352155c2b121f903562098901038a0354265847a81ab072c0e28413001a16b43b688bd01aa1d3ca7693cd2a8a509c353873a81ab022c9fb82b1000a44147fe82e1097e2d32006c35b0092072c20981bf038a1beca7385510aaa155c56989010a060aac04c84cb0f9e03543ef8691016e0ecc1948179232e102422f842707ca4844006440989ea13cc84142aba9ce24042ab85510092029c9cb8e150852007c33f8bb10bae0aac3ef869107b6117c0768435232d0aae1ad885b081214d41558b090fd62c322ebc57b05220eac2eb886c8df7072c9a784128deb43b487b842f22151bc6875843521cd1b6e50e8a1f14425224512441388260d5c51c841306ae0d540828762885b10648c144138db61d8c21680a1012a104c3bc858711f61c5c44392750832463a36dc35907321aa60ab8589149a23ea216c3cd14710236216808c8c6b10b431a46a3885a2972338c42d258d107e216841e8a4710b48a7441b885a106a21ec43d145110fe21f8a28887710ec514451d8a4628a2288c51d145111b62888a28887310e45144437886e28a221ac435145110c62188a28885f10bc5144441888228a2076c46d01d90d9628983648adf19c49f843458ade0d120bdc65902f51a761db88688867113c2194683876e200a2c0c5810ff9197e0c883188ca3048c4a1463b8c424fe2319d35500ad180628d86008c5b52d402b4607862e28ea1f0c3e108250f6e2fa83da84cf099c20945e59bee015a2edc51b2acd16be00489128b07164470d43e7802a0f9a26cc1c109b1159e2e886068a83174436d452b8326069c82a45298852560423044cb8a5a152474e42b386024502077c4cb01dd0a9615288ea82c31d3437c8160855b0acc1568ba28a033f4c08a8f5889cf079c51b44df83ce28d226ac1e516e113260f28b66898f48641d3815b06b20dec4f044a79ace48642d744a5874a))) (q (ReplayFast.packedGroup 6 0x118c4974217939e079452940d5874a0d146e583e0814723f418780cb014603544908033042d03564908189078a00246508a8f15fe2a842bb83a314c9028e05180d5021f276c0f28a6081ab028c0c483c500124774650890715e6487c55840a3861e032c051810901aa043c10bc0db0efa04a2087c6950efa085a06ac0a301960c3c06a88fd021e1dc43be81090572154c2d0822d025604a414391f708a629d2143c45d09160a1a15cc0d511fa043c3b8870109cd08b634a821791823f52051c22d021e23f406a816b0312172c0048217064600240658771061e028c24883ff263e0e02051c3c70ba600243d68dd108ba0ae4937840101460a7a116c8fd0066062410b833126563a9c269822d0b6e0efa087c189021e24546b380090efa299c7ec410f8312043c00480ad0efa0424195831514d9043e06a830f02d6085c3338323019616b42a5852d0fee11440878381925a277206ac47b083250c40c480d500120c3c0848bbd22ed03562e59431061e085c06a92bd08323f347a881150701035610b818900221064a18830f1d623f3c46086bf064603541c0c3b713950c3e1c088a515aa2bc457e8a6907861ad4564830f154a02942f28af70d022c0a35ac8a5078a47746508bd3243e2c0a340d22514d10eee1e3824107524cac76f80dd27e2485413683bb2075199e3338cd12571199e084810711820e045de8fe88bb31bd43788431087643d22aec3712869153e2b2871c822f3d8408b91068a13058c28444f799861ad427b84f320b5126e16d902a88432cbc4aa438d97d61ba45f9432d8d0245ea15ac32d17a508867e88fd3086a3f32090c221023e04647b681210232088478f822102320264086800d00923f441c6871712424b9424d8fd68443088404c8d7d021a4b8498b92bb001a063c0e84221821a0ad411093170842344c95d4421821a245415a8221262e047c95d800d0096041c970927708423ad49558166884300340568771048e4c5c08387590d1a199c7ca42218232048478f822102320264006838d9f7e3f443988fd28443245415a8421048e046404c810d0db20034025838d09de4b947df8fd11f5e3f347d4831309ea0882210c119024204346898f1e856b108408c8121056a01dc78f42b5813204640908717123a0ad40398f531e3a13cc7904421823e048448a8099021a01c403c807d03a610842ec8f131e2a13d44ac89471e35108603e807b00e200549a583a9020e10843e092312592049227ec4fd0e521c847e344fd9fd61cbc7e444b983ca008a253d08d0c7d0a9e918886c81330264299810d1472026429980b1094e12e415384fc894f02642998531021a0f1c25386fb023e1574428854e8df7026429988fa8133245408f811901321bec0e588650c8604340e580ad12421dc40e0852f0e321cdc7e984291f9a0ad4218829125a23f2a39bc0491aed1c6698f8f871f263dd403887191f1a10c427f8f8b1f320a449684719a4e642343968f968df7046409080990df61dcc08692bb1e3e4abc05a8cd12a651c4699383a906fa2af237dc1210c863d64379c1e5065113560fb84d48db304640908f1e8d4f458c8bd89751ec114de29b82668d0b1eac22d440983ca1022340c681086a10bc8b54681a38210c48b445d98242047c78c42af855e2f1c1538bb485270a4c3b745d797e21a545f445a58e222bba2cfc3cf12b9166679f843721e5165e43e841e89bf137c4f84583883220f229ec01510d90ec61f483b089f7072c0e084fa8a6b10a437b812a8a07079c5924287a4f61c6a140c14907c109f61438503050209f482345039f4a09fc7d54287a08641441438fa689cf29ec53e8a51244a2a0a191c5cb2ad20c8a25fc7a523ee52ec3fb442d8d66190c20c81e922e5104e8ba842f22b90f862cc948487a352c45394143a33643f48c886bb2326050c8cc871f09a2465a1dec87d0a450ede23d84be85eb0ef46b389ed141628d438483d105ea28dc1db8513244a0f8430342f59ace27b450584130c0e421c45988a303c6275c29782f48827359c5058553077a0f44955847b0e1228d416589d70a5e0f862d28a0f0d2a19921e8c9ed082603041f08a371ace282c4f6852f085a03041f08a371ace14bca5a83d0899310648b843e187a20ef450589ed244a214430383e1144d0f465058709146a283c34a83d1146e0edc289866487a3283c6b38a0b146a27b41e8850d0a5a12fe20c859e87a328d4507869514161c243328d6713da0f0c50594b11166228c1de85530a8e154423d851f13ae0bd430388430b590ef66b389ed0786282c51a8585146611941e883bd141e1a5438494b10b0651fc45c8a37083214b433284f10aea1f4a1e8cd67146a28cc23289ed0786282c2c287090aea0f4450786952962160c45988b7146e1e6c3c4849f09e21064296866487a328cc5058a3508ca27b41e183d10b0628da1e8cd67141627b416589d70a5e0f44216c607210e488c17a43d19ace0b2c4eb852f14161c2451a94ad0eda284c066820b08f610647c787c51f3d0ef66b389ed07a228dc1de852f0827078c4eb43d1946a28cc23289ed0786160c50543bd818228cc6b38a0b13da15440718575295a181c84383a5116625cc3d986e303ba050470243b7946e359c2868a0b095627b451a85850e120edc4eb8533083214f21dbca0b0e1227b42c2816f1302) (q (ReplayFast.packedGroup 6 0x1ee1cc89150272015c6b3800900f620bc11d920c80f70e6448a813900ae359c0048293078a0b7c07f88b906ae1f0c1eb807b025204ac573867704ae234a03dc373122a359c07486f911ca05ac306833900f618ac23c898e81ff245409c82171b0622cc0f188a3241a252202bceb70546275448c828700ae24544fa83c31ace03fc095405793ea0f0c48a8d67012a015a07fc0ff00af015c91183d0850f275443582a3123227d429382870ddd0a8e15185a5197d0a8e2d289151ace198c46f800905461c745238a1504764f1a38ec9151ace237c45d42a3922a359c46f80cb02720a8a331ceb70b4b2754ac387628477488c11d45318d9e1b34095812d072a198c09286570a621222283c7b103ce29cc2d2891502721de428346bda8023aa212ec58911de221c1cc88fb04ba23aa330d54f0c2b013c49a4595a0761fbc367441d82e205bc5b2836516b90d26995841d1d4d044e08983488a074454888873121c5135626a8a0e89f326242e18502863b03549d0831c84af003412b809500124aa4a1543fd8b2a03dc5078d6710ca0d641a0824709f21dcc6b38a0b04921c5c23d91c907fa22622cac4f901ee283c06581e3019627ac50587170492359c3b981710312421227cc0f7141e359c4f383f1117503de50280c5074a227445091e113e2421c50540c5874a2274454888f1012228440e91e10cc215d423291e90d2a1654429921d0c2a360ca5f94cf0fb21af424f80c5086213e403480f726d6107a38cca33080e28da2d7c5af11fd03d651880f5143912ae255846d133519ee49980cd148d19ae12089af05350ef603783bc85bf0f049b28d830ece1c24545402d8a6614b4051802d04f629ec52d81e7244a2b5a13dc0a304f500b629980a3005a09ee7128ad0805b14cc065876d13c614cc065852d0a1a00b43b6867b0a9647dc22786ce805b028c0168acf15f219ac559402d814612ac0168aab15ae09ec16f402d8cd200b455d46fb8256195c33146f58dd22c52378c1e7162905ee0bd868d2355124e37489f687eb124c1fa46d99192451232ac45b12a2049211bc57b046d124609184910ca9104e209919285670bdc159406380c64fd449146bf8072023235ad15d233a10c48ba469b9fc21c8c7ef469983ca061a2c9c5931eb919fe33f90e881ab03548b24681a1f243bc217910e811300e40448938887b10f48ac8f4b086e454221ec681087a25d48b846819ea210bc7ab46678cce45722c9c59322bd19fe79f897521e516762ce86b70af9199e8ba89751eb5140e2818c3a8c0f0434303810515fd198e366839508b517a6299811d08b1174e1ba83711b320a8440c88d285a307cc16845b796fe0d8a2c9c97522ed15161ff852d11b9139e831907709e64202269cbeb17da21445e544cd83ce3c3c18b44ada862073a24accc519f22db461e828d18cd121e5f68bcb13822c32200cbe717d208245d443e1a2f23d7c4ba9160877f10fc7ad43a38e1252c4a39873287031d3ca21436b9d420c1c8468640838b08c42ad81c4866b2fb45f38beb175220345e543318bd217bc8ae4315800a50dc0238f4a861f04cc20142b99ad61c3a152c61f06150a2e9ed823102590a1e152876280af015c4e18f0f290653fc32c8adb135617341b7425f8e72097c0c086770f7604b212fc355058a0b8c1b88334845b44c4113d123086244a210bc1e310c503567b1897522f9031e20c91728147031c05188fd14fa032cac28a830e121dcc2d6850d10ca0d0424a40c794f2032c051958511fa1dcc5328a6b0e12031c4e585150b5a03544838b15243e14b452b84190a6a0f6438b918e818f032c051958511fa29ac53287090ee6031c52b83d90a0d031e2bb83a50e12032c375921f241a0dac45088a7115222ac8f087870fc21e2c41386930d961b34ace86590c62294c39a80c704bd046633f87730e91028e47e80cb0af60c3c08c8a6101462a342438af3074a15dc0f289db0066036c5de8aaf045a247a051c0a302322bb410b8a61061e089c5799201114247843c081e5158600244ed422781460464576821714c217940f289da842f29842c9830f153e0aa45de81091682133208cc30f0232085c1138663074a1a549138b511395089e18788fd0232085c4908695104e22dc447881b0f3e19646fe89cc842f046447e830f0d2a085c8f588b3116a22dc45192490fca0a2c1138287001202949008aff159637fc57c4287a4022a9a113c8fd00ce1dc42f286730dc616b455083410a1a0e7a10bc8fd02320c3c532821714d6019c3b885e50ce61b8c2d6822714a9085e4b3920114b2228400491e11b06295208cc8fd061e032c2bd8119042e294c243803301b629ac4838aaf245e1a6411b4217861e23f406581190d2a15ec8f588b31146085c54784870066036c57f8aaf1e1e08b632c8236842f23f40658119042e019c3b884870bca19cc37185ad150a089e1a087e2842f139c47e80cb02320c3c34a91eb1166228c0528109042e2a547878659095a0eda10bc0db02522abc09680bd05064aac3dc841922ed046647e830f01961a5410b8487124204644e589e523d648941db8577074a22cc4ee852d0d35046647e80cb090e248418786950a8a07945358709104e22cc45b88a30f124834a418f0f14ae2c5432c822701d2230499583c71d6a09044338927023239a2113c4a3044e) (ReplayFast.packedGroup 6 0xf0419683eb078618b40f38505099906661e08129038a03f419683eb033228b45b441998142003416c83c1065a0fac1448129038a03f40748551013600fc0ad82ab0686503c86c8f830e4e0664583823d16090cb609481c501fa0254050927502120d2c15882bd91ee11ec8c881e929250ac68cf9195086a45da144c129038a03f414481090142026c22f828b004e025493a800d0c860b9c05f867305620af434692f1283a29d48ee89fb13260cb215ec00d0142026c22f864307824c24ac385b105790ac615883a906b90ac6173868d14ea104c0fc8c4908da3132144c0a10136117c14583c1012a49d41f582ad0c5a0f041f580a10136117c1458129038a02ec04a92750d8e26641588b4723f64dbc05f84f8838b04a41e0809501420b6493a8551001a026c085828907d618b435886c71af207141d7899905622d1c39c937f06d63a84a0e46b185120f041f582d9012a1eec05092750aa2003404d84a708be18a62e6851d8e2e4a2a253c1c5075e0ab617380bf817e11ec28e81fa85130254094810b0142026c156845f014a0a22156c2d90aa2028404d8095055a0ebe2ad82aa855b025405082d90aa20714094810b001a026c1568eb50bce1ce4299830b80360ebc73e42ad820a0ab4299801b06690ab604a80a124ea003433986910f520ac2144c55b051214ca154c2ad17520aa45dd42d981420b6435883990a360614006830b0c52129a358c42705b11aa616a830a85b30b642c6800d014206141cc828b0a360b9c897852f051643f417383cf05bd0b9e8ac91710862464216fc999071a0ac216cc58d001a028416c82e7086a10bc0c2828b22b643a429783cf05bd0fc698780091c7e157216fc2df0832147468040c598fe323c0628c7880270fc40094237846e004a347d251002519f693480128a8b151400941c5838a004a2f4c5e9002500b60168012897f12fc0094247848e004a155c2ab002519ee8ff80128233046400943b18762004a265c4cb002510ce21980128a2b145400942898512004a331d1f70025117e22f8012806700cc00940f981f2004a052c0a500250fa61f480128c4b189400945ad9646004a2a5c54b002515262a480128b5722f400945a9930a004a0c2c1850025082e10580128b4f208c00942838506004a2d2c67d0025168e4c680128b4316a4009458da9ce004a2c4c8f3002500a601480128b0f1a3c009406780ce004a2c1cca1002515ee97480128af31e7c009453ba95a004a299d34f002514be43880128a5b21940094527a64a004a283c701002513b63fb801289c3168400944c78a5e004a252c52d002511f62bc8012887f14cc00944258eda004a1f5c77300250f463b88012878316b4009439d8b56004a1ccc5a700250dce2d1801286db15ec00942e780260b64a73800d014206141b6843b21e645cc1e7887105ce101c23d8d0086db0a2c8a842e78a3a33b216fc51d19ed0b6600691290026539c050842f0026003405081850516448a16bc1d1001a073a16acdb100362a42151cecb25ce1afa149c0a312750a3668b94d4850f10645664285878e519c14f837512be0f5a12ec43122ed0966096812b024a118403e848b242229d212bc0a3159905160a2829e84a3004c096845508a6237211dc0130af226ea10cd1631ec210fc8d1421788723d820eec61508b506861a9817481ef283c07b8a1082f709240bd4177a0b2416c218906882af011c99c4139a48e1a8a058c0470bde1a8a02bc97700271ec40f188fd0026245409c88912b120e644488057122a359c00486a880af224402b80b104b9015e448835700ad03fe1d38308819b0f148ef92b080af004c48a81392a3d00f6548927a8027015c01e83c303c6141c0098157074a24546b385870b1a23f40588add019a36fc450948312062b64570828d1135033690c837b06b20e9c0ad84c7060a0b8c371816b0382109409588a101d2536201ec0570a0e004c1d380cd02ae15dc1d28a17148e1c2c01e84251e1e1b8c37a865903ba22cc3d984ed0e2e2a2423d823b158e062429d9078807b015c50b82171141004e02b8157074a141c0098a17050a2852009c05702ae141c2528013007a02c449e90a3134900f648a8d670196237c01e401380ae055c00981411096015c0ab8507094a033448a813912f225b4580870b29a622cc45a88a3249210943718b2b125603fc4b481770b060faa07fc47b12d1004e12783c302ae15dc48a8d6700262c04a6988b30f66228c3878f0f04b2086400240138aee0e94375920d114e22ac45687f50f161c3c07f8013101503fe1b68250819b11c402b850701fe22848f080cd0162032c0f181dd142d033607f88ab0f1622848f0805702ae15dc1d28507019a1c3c0a08257050e285c0d08a14850f015c07f88a123c2534c2c440cd88e219ec06694d31279095e02b847102ae141c12b80cb007a078c50b8e011511095e1d3835924320dec6a940ff88e2015c2838157241a1094a4194ff0dc603fc01e82e712060e9c11dc3592981085e8f081dda8c2213a07fc0570a0e02c427080ca80f71ac4365405780ae477448a813900ae359c004829307820a8c1cc807b01fe20bc46a8b21019a15d445d8915027220bc1ce83c11ace0d5c525908710a222cc55b87b3279607740a082d905aa231423d898281ff11f407f82d7138229fa07fc9c11539))))) (q (q (q (ReplayFast.packedGroup 6 0xdec10a87b527d50b3e04a8d91059e1eec6518105017a1c54a9c42e5898e1964001842509c20dcc2fc86fd06ba1b5a038c2e50472005c36380710a6a116a038c2e50a6a045c270801706e60fac363842504720b941a1807102ee064c057c34b204901c603880ae8687196400180110252030430b8563095206445cf82d10ec22b342b984650b1e4ed2172c01707d6197a12ec1a503263cda11cc017040b0fac08b950b0686131c16f41ff832e0e0435c825c833343fc8ad800508b604340948fd3033201240ef895f226202140ce83cf0f9a1f1c0ff4197a1e610c4874411fa34208148bc4017875e045c27083730022047c321801708b6032c263950a823f0b943b58a19075e065c321811700e208e4ab08387086243cc08f8f8c870f3e2c874811f823e0e1a1a4d17b234610c48b142e5822e065c1d782e50196131c490950b06920e4622d85f1246a1c243534349832e24841d78643018e0f443468117075e065c17280cb1242190c06383d127762a44a1d871303960d24ac98289067641a48b990c51fa63eb48cf40c7855a07a406342e58c86064408b84e1032e0ebc1b980110156005a0ccd15b22e643fc86286af1fa5005e22d93b92a1621ec6a184cf002e066202fc02500bd065e08b835d066e0ebc1a1845b0cb2000c2708011032e071c172435d8c2e0ee4a374197866e0ebc08b834308b6065c34683d10e9e0d740658acd16f210b4168435d898e026c0e5951d060e0cd60828334832f006c1d88337075e045c1a1845b09c20dcc00883c3019614e40cb83b728ae04a442080e929920d741c883d50ec22b345bc8b9f05a22274232858f083249b21aec56f06b90f0e00d943b066e0b5408b84c7039616c41e183a92b0e486c389837b1ad205cc3d491b48787006c0d580fd23410ede32c80030c2e504411243b1866e0ebc1a1845b05aa01c403a809502520ec4ab943b383c6008c19491cb230e13fc83d43b192760d249378025177e2c1c5e183b7178d0ebe35487c51242269c214958107471c2410c4381a2be1ae4874415182fa2fdc81541178702190c0a881168703054436381178a52045a18cc535022d054611485fb091228640a8831907020f441ea8a430d190e0650c83192a1611f4299854907010c66363831882a350fc50c815083d307a426a438d834e408a18cc3190249065e0cb852b0697406c21890128687185443d43378d8e190a196c6e1081a08c420785bd07f60492173c5110991045e08b82e68633269c29442df86324ae216ec4c504910b668fa908c857b0ab434a84d4855b102426f42ab8d322362150c995141d0a26088852d0de60e1a11ec2dd0935029e0278077088e029a08bc117047a456a12fc017003e029a11ec42f22e5045e17384350876454207ac4fd0d363f02035c0f5022e01ac3948c7483730db40ec9212833351bc2b14159811e124c04540fd871a20ec37486f0817f0f040508199017e05640dc80fd057a0fac316823b890e0c5a07ec1590142003407e8847012a49d405f81990d2608f42eb86c9091208ec173423d95ca4c3a0dcc0a1012a0b6493a80bf0aa2151c07e81990d2605640dc82e7001a211c110823b0a5a2b7434b41b9801a211c050809b012a12241d889370d9229d406d80d3119a179c39c94a11d9e233c33b8371074e0a845ab4159817e0664349800d01fa211c04a80a105b249d42a385510136041411e893703720ec406d80d3119a179c39c94a11d9e233c33b81592a1d08f617385d9079e08f20dcc1990d26003407e8847053e0b6408283cd017e025405092750a8e154404d81b9094e0ec406881c50bb106e60cc8693001a03f4423829f020a0f3405f809501b6034c12f8717038a4a7205fc1990d26003407e88470142026c04a86310a5e02fc3cc954f0bea036c06988cd1262169c27786e3053e190c320862d0dbe557c1c881b90556071414490da855726f41d18494837306e411d828983ce54020dcc23b038a436205fc0a1001a14bc0cc80fd108e025493a80bf047606e211ed123085e44a211dc47b17d906e629791711fa212745f440bf801a02fc11e90fc817f041405086430142003429783c105b2154404d86c7017e2ec414441998782025405082d924ea1544006809b033214bc437834b0d8e06e401f823b17621a0411e80bf0513056c155423d879e44ba11dc1b9078203f40cc80a1001a14bc1a5886f108e1e64a148343053e440c0e2c1e729d106e60cc83c105b2154c07e80a1001a14bc1a586c70c5a21bc423809524ea154404d831703720d0c33183a52a9e50a47098931053e257424a847b238906e6006909b047614bc16f4199812a028493a82b1001a03f442383c1012a028493a809b0332109433981092462219c28e83c911a62b9c20882ad03563b8c8d181050e122fb20ccc00d01fa211c1e08095033204241f88776833302840cc809b012a49d41e083eb055a21b4148800d23e618fa0ccc3c107d603f416c85470aa2028404d819901a60344155815b020a063420083168333003431487ba81fb0f0404a80a105b249d404d8129038a02ec07e8289065a18b40dc823d03320ac211ec3c10aa21b1c6bc909b04770aac014815b066d06e61f585570aaa154400693a50dba1b0c40c8d79055606e40ad833b0476157c13883b283330cb434986c90cb2066409481c501fa) (q (ReplayFast.packedGroup 6 0x131c21f861529aa47cc9e181c707ca0c1c08281b717a633f42ea8d0b029a106464143af8256116c29893fb002e1b221a6c3eb0901085e1f5831c839305cc10c4061887e072c09680d9098e21b44d8954f0392070c1aa89fb065a01844ae81e706990186086821720fa40d48e68f6900c242aa1a5c5d51992342c3af8b708577109c15d86cc854f1ea41f041b782a206dc1d78a7502564fec22d8151075e29d43598615054d06de1a581b702a20ebc35a83f914e90ebe35981510c8506de0db834b87b629d40a8804f10da1acc91841b782a206dc348834b075e1aec3d491a0875f29d41fc819686971acc321421f8d66190c1d741b78af21acc0a88539038e190c08281ab043e40920a8c43f094a0d2c1c8845502a206dc2bc83af86c6231c86c86bb226106de34887a923421aec882415187221154252843f06d20544367842507d61a441b188c7226e07cc4e34151894a143421f8391010e0da40db85790d22058c0a841b7918e17542b88bd30baa052c5408d0b0c9206dc3d78e1e873700e40024391887e12940b1812d01820e6c252839117a6305c4288c1c87230e4421f839b05260d2c2ce9287075e1aec2be43af834a40921c8c43f052612941c888151e4d085610a8f448737129421f810d0d660e6c1d78443089e1b3c21283eb076100e601c89390f961afa1d8c691213e0d8c46387a9225a1b6484943af86d20e6c252843f025604b41d7857907d61a44367854b0e22198c3d488150cba40aa1d7c363118e0e8cabc819b20a90e8e0d281af20110e6e252839b0af21a443d48f5e87370e6c21f88c71e890e6e21f8362872310fc252816286d310fc149434b887e0d2c2bc8363118e44ca1a5c4a50d221ea48d441eb82e646aa02cc43f039d003e1c8834b0cce003caa7805500b23e540ed9026801f3d6c1c8834b0cce3b4c1cd84371daa464c00791ad09c20da459b400f873607ac7ad84372326248420c834b0cce0e440079027098e06944ed439b869645d20f5c39103d60d2c3338ed31daa0e6c0ee436980aa426caa7836909050e6e2708661025a1854267848321350e461a58f5b233a10e48ba438787fa27da1a5d58106960efc8ce434b869656048ce434b9eb645742209193065a136c8d487c52b690cb693a832d26c10d0e263857b24ea0cb62de853c846311441184319a346085e10b917a85cf13840ee42b1a34611047b04197832e43fa13dc643043508868c682172399086e8be8f6308724692102c27b0442086c05f80cb08520ac4102917085630c64110832d0782086c0278411017e032c21481eb07d60294918874305610886110827b843602fc1cd83428443086c2149171069607ac10d827b0246036c18c8489078202fc10283cd07d646440f5821b0852088405f810d21fa464c35d935b2186252c0028255188a0b9c626434b843602fc149427b84360c6402780bf157107ae0f5834b245107ae10d80bf03d609ec23d81eb043602fc18c804f212a1e643218387053e109c7d884c9153d07ae10d80bf0632013c84a87990c860e1c14f8381084e0e4428882e71f622ce40f58c628723190c1c082d0870f048c1e086c70b110e061f583c086971b141e0433d8eee3b6c1b1421b878204b429a812504361acc362833d1eae0c642fa8489021a43f48c991952732430c9768255126e001219ec3c104360fac09683190c2a14d4092909b01b612242cc834b000a0e0421b833d1eb50e068ba833d84aa0cf21a5c319126e04b21a1c47b04f50cf623d88551879086e29a821a86330c6432183190b560f0436386630696032c19e8342869702fc1a1c2a508790cf61e083eb084e064456682e705a108e60e08238866f1d8437487bc86674e4c33542e59a1621445e9428786ee0e24744826f2ae507761e084c703ba028c14382cf83c62c5a143c28716260f0426381dd03c6028a164c2d1052507760ee83c1098e0a4a0eec2d103ba0a1e1e084a5083214d48be425f83c62e22102c28705a107760c88acc822f006471440178022196408b837309c2005c05581dd10f6081416a8337000603ec22d835d0382158c11cc13b0805081600b943103ba005c08b92bd015621ec0fa41dd8156005c08b8205098e0704a8581dd12420e44263950b03820cf419983a283bb02ac00b82d5066e03ec0ee4215834e3c9a102c5cb002d02ae11c82150cb2000c3638017022e13841b98011040a116c055840302760d742b140ab8d8e08e4102845b042a02aa11cd431002d08563638017022e131c0e0950b00e3116c19982190dee04ac5514017822e13841b9801707d61b1c212823900e2032c263821512420b24167825e82b3131c15b808b02b2101c04c90e884bf071c0e584c704be4d34172939301e24e3c19d8307091e05cc3d48099223d0b9608f82e529c20c1c3d442e5a63e0562167c659000617e437e86d704be51ba164c017022e01c40658215124208e421286c707d6116c263848f257621cc93a42158a6a045c03880cb098e005c11c86c3084a1b1c1f5845b0396071c04d82e5023e0b3c4e383070c2220ac182871705920852167c095038e072c32c8003084a13841b982cf0e2e0a441a1871309b2173c6c887bb194602f42a043438c5618344158104859f071c0e584c70d86109436384e106e60b3c082821581360254183953b0c2215946b4882b0c5e) (ReplayFast.packedGroup 6 0x1e8c1ac83a907ba0f140c48015019625f42d9400180060ea4019812b0252012406d80d1003a00042fb94bb24f2098402e83c108aa16ec32085c700f501768ee83eb250e190c31e80a108aa025c2ee80cb0bbe06241e9874317250076001812b0252036c3cc80d1009200cc00d83a90206007400680cb017a0fac321805d0b76025c311826f18820e0c06e8141061e03148f1802902c503160958427021a477485383130e8603fc0b0827d018a32320b0c19f232903fe20e84e681bb16ec2a487990cf6037476180fe81bb16ec3cc85490cf600340658341084e478c002856b01ba23dc011851f073d03767f2918b22da434c8e78ee9223102f600683c103ba0f7422a86e713323bb41e2950306bd01762f883eb023100761d4852d07ae1d542f88118800702f405a80dd020e048c14b801d000617c493d864107020fac123802d002a05842d94003803a037408380bd0e9a02d414b92050246042c02e807d0006036c37c896b03060e0429683eb002a0d640b085b30195060e321863d03d617042df85f508de085422c401d81ba041c05e874d016a0a5c90281230216017403e800301b61be42e485bd0b8e186c237818312d6070c32181eb042a04fc0d1841502b60a4c3a1801c842b0054270837306d210fc7768d431b4507ae1e081dd04160da477685b283870fac365418381b6006c1d4826905aa0e0429683eb07ba18dc00a835906f6266477680fe8007036c00d83a90fde000c2e48183157a0b541c083eb0d4a18dc00a8421054d060e001861d0752040c086838306fa4a4419f85a30c8607ac0b984e3292642b488d80391ed5000e06d800306fa4a442d186430c7a0544a0940038306006c1d48abd0cb217c4001868700620e042968c5506be10fc32041838752091455e866f24f5040e30d8c5681bb02f41d48033078e03741208edf02064a04952410384820f1c75a9281124d02f61d480bd006609049f8826d0a1e1fba05ec3a9020e1d345578bb9025a007c05e80bb04e6040c08c83810a5a1154373411985aa18f2081c119068e0a0a07dc191031236ac1248a23210101c67a29129087244c202ac055040201c43d3816b002a50c40cc81c303060854490821b130e109407d810327e2103a07dc0fb141e10b452286831469086e10080550332060c0e1801500e21e9c10d8103124203eca314103a7e24c5c08194d5046d086e1008921002a01c4a1887a70433103414887090631085603894310f4e086a0fec3a3042903ee144850080ab015410080710f4e00541f9821903fa118c07d92bb0dc624845038a090ae212aa07dc01501f614e210cc071002a0db43fd840e83fb01540388015043203ec9b481fc84331fec8f940fb840203ec033811081f7070c00a8071278606f418387a7043216f44fd80fb043d08663fd886c80ab080403887a7002a4f0c02a848927b626c443685c10b7a1d7407d80110432120c27089fb031219f40e181bd060e087e3d481730441086600a93c3070a0ddc0c48b49138a070c3d482891de9080603887a7002a04b40dcc05510da17043ae93db037204ac00880791d12120c2708055090209ea0dcc0fb0b7a0ee2038c0710382066600a8538809b56146ee80e2802b0054263804d044d05deac087c5043105be82086a6802b005426389cd002a02460f189e6809b07c4051404b83c60e1a00ac01505ce131c252847d002207740268091025604a418080db080605bc02584850ac612bc49d80a307a202941f593c508ba190c38983b3059d012e2528091098e24ec094812b00920c0420180a900ea077405180a507d604243218a7502ee012c3a8919e82ef09f40f18b3e82df0244094812b0092131c2528301080602a403a801501b607741c2837f06ee0e242b08003053612fc32c80051c1655c426d81b9061216dc05183eb0c8604249598a7500962f4c7f882e11bf102460268015098e12940b7837703ae158400180910cb204b4705957106de036c23484db037201e42db8d43014505be00a84a5002201340ee84c7044e02941f5864302de1d34560416f85ce048c1bc845a822f003c22d80050cfe0c542c982010662095430783e328361b44369888307c21e142f993910dfd01362528534802b129429a84a50452190c26380cb043e116c0ee8017032e1ad400a937702ee06740259131032640945608123015255cc12782b30331012e1e5816f0651005600a81170092012c02681f9179a5582114c1dd07d6089e263893a843f12940ee8017098e18545608229002211f417384cf082216fc14386130ac501de03b82ba83730b9c0dc821f0816137426784db098e12940088ac1126e120c06d83070006231c6e38e511d02381c11382e104aa30aa0dcc2e7099e12946a480a50022120c0dc8aae843f087c2528011098e102c26784831581087e263829309ba136c252838506ee000cab6909f117e087c7038dc716ee3a02113c005079a131c1b18e7303ba138425280110b8a0eb48988535044e185426d84dd051a566462d8ba4875b1b1c8208c5b227207cc7064305860a0c1c1d6942281e714b4359810d0762181430d861d22de455c85e806f21e209fc07943b18c824dcc2fb83b11d420eda0e4c7170391002e094800b09221b742b1920306750ee630a886c876f271c80c9097224e0b6e16d8bca8763146c212895a829b))) (q (ReplayFast.packedGroup 6 0x5ac0a7895705da224c8fe8659076a07843df88a3099900fe003843f00ee0fa401f808f06aa1c5c0498b150a26560a049c007048e10fc31683e9007e023c1aa8ea901d2024c45c87c30e2e152440980bf0d7a4e9c472816b00b2528402887391ac601f41fa89c915be07145eb4093a10e2c546a686692ae9023e003824710260304047408b887e02fc35e874d02161be40b38d7c807f001c21f83c10b56152440980bf0d7a18b4754824708fa15a43f9808b0c7218dc362854f012600fc11d409388fa056ca9b408b88fa001c21f80bf0d7a3aa42b488130a921fcc2838585018203a431684612ac60fcc20b909d00fa0e542cd855b021613940b584e9246e196437183b50e1252c445988b51172201c45192490f86142c47285430a7e1d1423f8b8480ef01dc0f389e680ef001c1238a00800f001c1028381022101d610281d5009e35c2030c3eb0d9900760f382b9062d004e07180510d7a0392005c211250618d2003c00b000e00740818012803b002c003843f098e0074030890100ea086422d4075920201c6384816080c30074005843f07d6018434286cc803b002c003843f098e0644219958100e20fac296835907de019c00e80e3257628bc1f04071800e240421f9581032210cc26382ad056e022c20c840722a101860058007087e131c52780131c05002e00581cb0a5a071c003843f098e0184078829125a2494c820807080c301840058007039614b448084c70e1244e403a938707b601da03ac43f039614b44808709098e135c0e09071038e40b4098913908e206448b183490bd626648da4061800e072c296806100e901de60091a280eb131c11881cb120210fc26387092272458c8838099079e1c62030c4c70462002c00381cb0a5a240421f80f10522494c030841902b245e2038c0af045a047c045872d0986456a030c1cb0a5a0ab2005c007039614b4480843f098e146c212839d1062002c13386e3056e0ab404584650ada101c255400b884a146c21f84c7073a20c432384d7039614b40e080070016018482086cf0d9a02ac3ab809280c3109428d833b064201d4927865b0cea53b438182cd06720f2411a400b9ff21c5c48082f50e1202648834007887e131c03081cb038e026c29680710016001c29d833500ee0a2c18580ff058a1c5c06c852d00ee0a2c3108b5302e63fe4079840717d5001e21f8061001601dc26380710516072c2968095000e02ac820913b13a646da055c22d1ee6047a04ac00b087e131c038828b00c2072c296809b038e165404a8005208246e434880ab2275002e21f84c700e20a2c03081cb0a5a071c0e0842500161a4404a82a511c241040698005018a05a4055913720aa277c48240ab8e464414055902a812b14b429a809481a7238482080052272441c81680ab879e0b6a04ac691032e08b408f83cf138d002e030800b00e210fc21284c70516072c2968095038e001c055853501fa047a055c307060a508c1638224800f07040e5843f098e42344cc80072626065c1168349079e25741f684790675002e038843f015613841b98425098e0a2c03081cb0a5a026c04a81c70382004406980d5211a26640039313032e08b43648349079e002c4ae40d5860e369c8fd821d26de0a4429a822d06921c8c08f40d3898e1a445a3902b03b63e5a038c061039614b404d8095038e070421f84c70a1a0db44d18071084a034c3bf800501aa1a4401f818d168e031418b8c9b193a32642b8829d2909035604d81c70382072c21f84c7060e47cc276855908d652843dd40d3838e10fc29a809b012a07040e584c70246034c46680d50bce528427d855909660dc425f85d303de36e4183836b0e2e26c406cc1730691035606084c7011f00fc2694071887e131c2c385ad0aa220c44668ad329421c5c348803f168e25748da4061887e131c0388061084a20c43194061887e14d4096807101b210fc263808f0cc221b414880610631023e21f807108b601840b74071887e131c14583af054a023c03883e0811f023c21f84c705160ebc15280d5084a0fac5a3408f887e131c14583af087e0a9482086a70e460a641aa817280e310fc263828b075e14d4038842501a901c621f84c71331018621f8535098e055403083e122f23d7c330843923410186263843f0a6a04ac09680d9011e268c2388723168e045c9e1866100c201c208bc6b308b60c7443786c708d2045a047c34d042d004e490870902aa248421f84c702c2057c147871700260ab4045859108321a748bc808f0dd22dca0b0c43f068605da0afc921098e518a0aac43f098e040c348908d26c24c4c0aa835906aa266418c845b136204b416e4155898e040c8469313087e4d8434884710d6614b40aa89a3025a26c433f845b0532035435385f310de1b1c9b8811705fa0bfc17186770b3d055621f81030a5a131c846931326c2240438489990631040e21f84c706da1094418839c81ff14dc34740fb87a20f0206ec15f19c605b45cd40c5847a566205ec47d02aa12c203dd1e325260d6416c405d9e2e012e5118a2f23a500761d480ad07ba0df41e2801d06be2af40c8800d0be20f0421f84330892035200ec3c1015a0ea41ee83c50002000c3d1801d250e0c4c1d483dd078a02b41ac80cb19a224849ce80fa803b14ec056800106b2032c001801d263e012a00ec0ad0002) (q (ReplayFast.packedGroup 6 0x4248e2914d020e3f9c06a80ef243a1cbca434029800602fc00f800d1d6a02b449083d1017e00864f38a11138227f200fc01f06da0e64001800d017e001c010810900520ea49588121013e0382014c003001a02b401080e707a200a41d580bf020e015c30e80eb1f85015e001800d015a00a401080e707a20eac003871300960abc36085028053000c00680ad017e0084083931f0092037c01380e707a200a448b80cd2b26188402b40298006003405680bf0042041c98f804901be009cab480e712420f440e884f702ce1ee492b86df005100861e3801f000600341eb87591d6a02b41b680bf07a2001c02e86511b9215744338627246248cc11986ff004101761e3801f000600341eb83750eb23ad4056855307a2001c27685890bf648f46a287ad08ba48ec3898021a85218fa00fc003017e003405683d1000e007c98f81070eb2079434680c9030e3e5200fc003017e0034490938501c60ea495887170242245c1fa84272539000e010858d00ba00840358003030a081435e881302561854045803301c9000e001807301b21c5c01085a1000e03dc090817303ca007c85a9005222e3d0c8898b1b16222c7424b811506cd01ce001909d024901761ac80f28043000c09280d901ea01ac1ac909f0e2e000c00383c101f60f5403d81cf113e0174010807d0256059c0398de10f56027c040407387fe101403988731485020638b919502e60ac202ec06b00f6227c0e780f507820f541e980fb01b24e241ac85570aaa000c003925724ea48442e485bd0dbe501c1c7805d005e05fc35e80bb016e1174089405d81f601ac07a835901b21c5c001800702a6017203dc0fb01b203d49c4806b06b21c5c2a385510006001c0dd87fb010250c4abe818f24ae16f436f84e900bb105402e881304b2122c03d405d8e2e4b8414f817300b903d606c800303aa074c099818f0102049206cc00306ae074c09292a3213a033203dc99301e901ae001846080af1b7c31f404b8b823ae2001c00701b203f400183c506ae261c46980d303aa4ac48ee80cd075218ec321804b01c61a3495d81f913f1012e02b83e702cd007e7a1811b022a3e147dd80512639000e06c80fd07820f44003864301fe4b240359219003e015c0d180031026122c0254003a432001c31e92c907820f4403d800308ba012e0b980f48007001c0ae80030096027c09080eb1f71007e06c80fd0782001c32180ff0346007c080881300021854072410187a2001c039800302e63c5c07b401f803e009c35e818f09ee2482035c3c707a601ac0e940ff800e0364a0a40fd8c3a001c148863c81b3187c06c896503a50366078869f01e2111400380fb00f600a42d583c10c3e388c331835901b2502492b40f589c60ad2039c07301c64aea079ceb501cf0d640698007013e4774003810901ce048488140e786b2034c551800706b2034c5079219076a0dec08380ad07a2477408483a700ea03cc322940b0606050410680e71f8a3f943978fdc81cf02b41e880ef0eca22cc36d857704b6039c4fc40f3a4320dec1ac80ad07a2001c08483a700ea47148a687310e5e472c8e995531d79038638b910f21c21ca488d409f8972288a03ac075098e03841ac809f23ea0e9c0ad84cb01b203cc778955f122d03ce03a80e106b2131c0ad83c1099603643ac95870e2e01aa070c4c7000e0f04079877681b304fc00681d080eb03640ad84c701ea0384006807481eb131c079c5490b0103860ad84c703aa0d6407080070eed038607884c7040a056c003892101e60d6400684ad01c103ce2638205124203c400391f5085202b407040f1800e190a070c20503d20ab420c847b22fd0366263815b0a9219ea06ac3d114920e942bb80d514560d641d391dd243228c41bd83450b16329452240d5938227c2069c3e90409019e0038067021e019c0f893d280cf03c407087bd01c2052403380d306ca097a069c0e103c62e3a033c51b01aa0e742c280d90a1a034c29686ab00ce0d041da83c50dc6238ca8b40f181aa0772070c00704ad036606a83c081af05241b240d587d6034e0038acc80ff14940f18b9080d70fa4175806a80e70f441f5817a80d7034c1f48921087e01cc0ea8133031e020403f83eb087e042422c85f503aa0fa41e8807b0c7a03541ff8a910942009403540d5828203d4077870906ca3c5c50440d387d210fc1f5810901a6092451191b081a7048494e407383120fa421f85ab00e6245c01381010b6a4fac09d87fb07a20fac229933f0cf6034c276866301be09aca5d927b1b1e423402581210f524412025c2490095034e0708025263e1b6a035c1090542138c385806b1665031629c8204815f15e42dd80bf2526176c1b140ab8d8a4a1a04dc19b03263cb204acf39034a3fda047c08f087e131c0dc40938cae1294244408f8312477449d407787d61b3c37d812c80b312747df403fa83e058a00ec5ef0272084a003c007048e0164586801d03ca00fa02cc01d03ee00fa00ec007048e240440980c107d210fc2a4862d017e1af4754819100ee0d5404781050c0e11f42b487f316da32742bb82650dd601640a0801c80ef001c1238901087e18b458b807703f624040f3831712ba108ca414077800e091c480843f0c5a152405f8ea9162e0fa41ad881301d21af423e85070ad21fcc0ad85550aae161406b82d709d2) (ReplayFast.packedGroup 6 0x15c299946700c20e840f18059162a2e6c1408ba080c331446148c4d188a0e4c596405988fa0e840f18b8d04122e8202bc6ed16f1012600680290d1a0b54376871b24ae17ec34585cf0e2613dc164402d825204ac014804108aa138402480d1005a0fac2d2868d00ad00b601484a502560124013812901a202e40ec804109c20dcc22a802d0ac612d42e085c90b9e016434581510c021dda02cc6c90c663642016c0290256010439e802d0eed0126014812b008213841b9844b094a115409480490c4603940eb80670d92018433c94bb06ba09ac02c80710ac5016600d800d027a12cc09b86fd273e16dc02c4071805204ac22a80670d9204a402480e50cf2018400d84a50e7e1bf401484a5001a032c19b8edc80cf04a4095804901ca006c00680cb00e22a4403380738066564c019805e80e304ac0148455001a032c53a8b7900af00a40a8800d00ad019e00d812b0eee010202cc8c700ce44a402c913480af015c8ee87168017178c0054069803a0b4c1b140558faa2094115841f218613cc86640418782003402080551fb2048cabc807080ab0104006830f00aa11448b2902f008a11548d285e1221201040398097001a0da411c8403034e44ec03487c9102e20e435191b702960f7c4cf800480d301a430586ad258a221429190cf093a0c7c71f91b2808301cc02a845108aa41cc03b80e902460da40369109234a45947cd807b0bc2064c020902f011219c4410878527b2001417b808102a102262f0860b08ea11cc23b91ad0102001412993d902ae1f2493e92c510ea148c20f86350d720e2a040c5fd18dd01de8398077001a3f6466b81df160e189449d407780aa1154039907306d201ec04b842b00ed01ee0ce913a80ef41cc03b84ff237101de03b82d10c4a1d4451f4077801a1b3442e8515059101ce02a844b22f901c681781db1f35015600680548007000c05140118c9e0042035c369005d01560ee80c480a33d847ab84f31ea100b6028801500aa00b202ed06703261d4481940578526054453a91dd132603740c49070809f18dc31c804e80ab07cc18b87bd05020b42028c3a5072e0c5a027c36d00624764336863c80970c9c0c4402f801e0662014c00d03320812010c0a7088e013c00680a8803f15ac12e82c08033026c04a401788b210f2009c1dd00ed00462fc8274801b003c00180070a66003c1028813001a29dc05f812b024a1184008865700fa034c35e8007003603941ca925904b2004c1aa8861002d004e00780bf040a204c0068a770022001c00186bd0036039412c85d5018204141724011801e0814409800d14ee02fc35e812b024a01f401780d3000601d42e6835a801b003c05f82050d7a152409588130006001c006847d0ad214cc00d87f2801b003c05f82050d7a04ac06988130006001c00682d700a20044326873905e601f422c89c90cae25bc2994011801e081440980bf02560064007800d05ae02fc102881300a2059c09a940901a6000c09586bd0b5600440098663021617d41ad8007079235446de4011801e02fc102800d05ae204c028812b01b604744e4400d801e0f040698007002200343a79441289a1f9c1aa801703ce2c6c0b984e2802f003c05f812b01d2000c003834b12ba138a008c00f017e04ac10288130022005c2ed80198cae17a200bc00f0006001c2994011801e02fc095807901a6081435e800306b6060401786150bd1003e00f843f0006001c0d5843f001e1f148d1853500060c6a007c00f087e005a007d173087e131c0c8810d21fe00447ac845b025a01949e18093000a022400740178006240400380c709ae000c48082ad000e1354038842c8023005c0018007087e240421486430021005e0038003017e072c0508643029a14d40cb822d079e2fb400386430a6a065c11683cf002e000c2168be8802f000c0038bf08023000c00380c68007000c21f80070c8600840148019002e00440038109013e467c39391348043008400c80170022000c21f84c7000e2164321829124a6027c8cf91350e5a46ba014c0170022001c084809f236100861e880ad003325641ab8173000610fc003864301da058418c4017800610fc003801706ae03b4321895902e607241a18318802f005c3398003087e001c3218201003250ac38b81730c8644e483890cd23460c44194848d17c500660e6801127d6366c0b240178022000c21f84c7000e071c0de812d025602d43219205285605cc0e48717065a0c62008c3c70b0600640108003087e131c02a801106a21a42008c01906ae000c21f8011002e00842638029074e15fc4dc4029851206fc8d040218006007e21f80f08033000c263801915ba1a4200cc717002e248456e80190e1246d200cc003087e001c3218003098e005c51780990e2e4b4a00bc017000610fc26380070012189456e8d5d0066004427081d70032378400f81b7051a1174321926f08b60a140ff81c70246558200fc6910e2e008200bc003087e131c003801f0012189456e80170d221c5c0db8021932605f48da401f878e000c21f84c7000e007c1d487590482088c19980ed03e9007e0038003087e131c34682ab001e135c11886430d690036003804b23c617cc03a86fc8007000c05f800d015a0f44490801f005247740104029800602fc00f800d015a092438b8029000e283c49083d11446)))) (q (q (ReplayFast.packedGroup 6 0xee005801d00de00a430c841f105a1304018803b036a0c34943820680a3002c03780290c32012c20f882d0982114c01280510a4a16e4372905880a3012c00580250a4a01bc0148619083e2094926845300a202c48b1405180de00a4189830d0075012e28f8024803b011401b8025002e430c028804b003a0012025d3af009501460cf9044803b005c8618031004a002c014845321760274006801d0c363a5cabc804b83523fea00ec047216200a4006929324f6432c86384bb04aa007416982e10e0a3fea022c031005200dc020809709de1884620927b0012010e0578776806f009400b80111eae00dc0cf8f30807718642cb4037801a06240058011002e0b0c79e806f0c3200a4186832f00a2165a01acf5703663d12018c057002f01ac0088031006a3cc401b8029094a00340c98f27002e058a01bc71702e63d8201ac031008200d401b84e100d600a4252800d0e2e05cc89c907106c2064c17785a50073107458b403780d61c5c0b9819d20e100d6014804109c200c401a8341009216948ee83c507d60024a15921b02a21174ac94035809200a4252800d23ba058c014804123ba13842d2806b094a003401b8508806300340188039106e01ac0c48029094a012433991dd006900e6035889703f900c6008800b00620034014804b08aa00ac01c812d00e649e201cc00d0052012c22a82951e7a01bc2278f4b1e7e001418a812d06d204ac3cb8f2700721f5432581b5061a3d74055803a807317bc926927d01861a8a018c02906d2129400680310082100c27081330312012401bc5a506a600d640a87a90d2240aa018c45b00b204b2015c02903b2075c3118d54802f477402440118016021c02280250022005c096802b0062016422d4031810e04ac03c812d001a0a54018805326de49e4041899107a64e52018c087025a04ac3cb80710c32080c03c80c101d20194014800d021a50dc04680430f221e3c18686ad258a062c426841f0a4604bc2c7878308ce08fc059883f0946018c2a6402b8022005c01280450062002c03280870052043482681a51fe200d422793af000a50dc01c806920d600ac71140358062009400b81a51fe24134043812d008a002c0328029021a19541c8906b05ee0e6a00bc0250062005c0d89066802f01140438125002e002c0128035001a062201ac2c3010e0c34193832f00c250dc01a8037275e06b46e78073213d004600883c080c3043402190c30f42433201dc00d0a2e0d82008c02900c2113c01280450062002c032800d041e019c0088361061a01dc82c90450076010a03bc00d06c20c341b18029089e0c9c867807700870194014810d008501dea1b803b1d2201ce4c88a0c80e306947fd406980520434046879124fa413482c904500720a8c042806320d611c412793df20d90046043801102561894006877c802300a42278087021a413482c90450076018c04681a5166a1e447f8928124fa00441c8406780620114030829520e5018601480450062002c0328087001a043422d907303120164186832b1f36433c01a804280b300a42528657011e0e42022c00d052606bc0189055010e04ac09687970745010e9fa864a8063066c012c00d0525004601482d305f60bdc002899f042217bc2f691a1089e4582005c00b1ea20034095812d0526066c0d2905b0f2e406a005c025225200a4008804106d21384252800b20b6064c80d80490b4a010ca51917b22f200c40b940438052010400883690016416c0c9901b004a44a427084a50b4a528c38b9179006347743d4400b804a44a441b800b111245ea005c029002201041b4901b08a245440228025225211548b990f30c121c7c8bc83df000a051c00586b90d7645dc2689174804b00a40088369034e067480d883720b50046012917322e20044392917a802300948b9802908ae45c404b90f3006245e402c82d300c21f5c54b83df217e406c002804300161ae435d9177002245d2030c7312251016601891790daa00a401284570bfe010400686ff0e06300c3768425067a231c8944031804a45cc3959170804b00a42298031004a45c4014845322a2016480d84bd008a00c404e8097008243cc756800d188213bc31089250012388c002917504aa01a202cc029006245c404b805908563104277917b00120afc390917880b300c40148453004900c6894804100c25134018805922ed018689491710e5e45e2018c5f300520104a26845322e2019c030861d288223a436a86c7017a00c4125862280c301848b840678fb60186394917a80b30104879800d0dda10943a7829322ea1adc1a74025a2a245c4030901b004a12dc25d917929461bb415f402580b200140148457008245448798157049e094c12a8f8d22ea048c94085f10d8e04640a284850a92009472a836d10862f02030c059000a00a422b804122a245c48798141097a055c12982551f1a45d409192810be21b1c08c81450a92009492d8bc080b300a422b915122e2003447093af05f213ac735901a805b00a409581290c2a010404b9593129a114422989410b7a171c29383990aaa01241ea8353045e05e484f80b7049a5644013802d00af0e04024c00d1275009e016800d019604ac013801b00920b540398532809300340658a75289d009e0168549001a032c014812b0252025c5208027016e100c0248a75180e) (q (ReplayFast.packedGroup 5 0x115c005801b00da007401290fd232206740c9860b225e408c2918961103e001443c85e30c6a050c35c91948023005c00d816b001601b400e8025002200a40118f5708a606740c99159225e408c9d7802b09ee05c421590c30c320ef2015c005008e17bc014800d08362094926927d1d961a8c23884b702c60b4c109824f1b6e0c92011c01b033e009200dc01b0046009400b9067003a147c6054023803a005c00580290586008c8618619111246641de870d1815008e01281a90022008c095812d0f2e3c9a011c00d061e00a400e800b002e0b0c7fd806f0c32148c41684c11ffa00c41de884d036a0c3413c9029275a049c816401b802e0f040128011005a008c7a2912f0062006c99d4023802e0f04012801100463d5c018801b0719008e0d98024803b009400b801d004600ac016d0550366419a015c017004a007400582cf09ea06748974023802200740118031004a005c016801b00564cec897401b826600a404e800d1b421c1495691dd058a1ddc00d8c26805b004400e8025002e00d2015c1b30719008e0208f62803b00c401b8109002e008c01680250076007460e949303d900760148017003a049402083d30dda00c401b810908ae008c0168025002200ac0068a7508ba4cf42fd86890d1a174409486530a8a1df401f84f700fe017201dc10916f22e5c1549102806f008c0128017001a01240528009031205cc27b807f233100b601b800d007600b4019889306c500b600b801d024a00dc01d8271024600a422b8031004a0424016805e8077006c0148017003a049422b80310bf600ec09180db07ee009a01dc01d006e00c401d8241048500ee00b801b024a010413683d50eed00de0118029002e00740928041012e28f422b8031002200ac84f896107be180c3d282e90a4e006c01d80372606098a01dc0db0a9213a40ca4037a13e0ba43d2860305e2016c29086a104e604242b3817f0c5e1be40164023809200dc01880250016219c38b8009065e00ec24e8499004623d4a49403b833e41b201bc017003a049421587070062002c08690fd2322430c0378049079a199435c9550803b00c400b800b006e010401d803d003a50f430e85f1008500f60148453001a1bb49439195093a3f440918251007a03e42e18b58803b00a401b8453002e00ec8ac90fd001600740378619008a0104018800d06c60d84169830d0eee4a1c00d9195284609fc00280550bde011c977403b805200dc020809d006200ec00285f7043a006c00087768077007401b803100a200ec1978312807700c401b801d00a2012c0148453013a002c006803b21d2441c2dc84bd097612dc7fe82772209) (ReplayFast.packedGroup 4 0x3498f401180120fac00a83c0801b38ec95d400b8002003400483eb001600540038921000600441ec818920e6064c20e4011800200241f58003001602b400a800702c60d7c2b58691078a4c9c00883231c6e007a008c00107d602b40838007263e068481f400d8002002408380070a365614065804d263e0242005c3c107d60026003893a800b119424f4001801a0a4c0028029001a002400580490a2a0fac1c093a50082004c0118001089e013cab9400b801200ac0964009800a0034005812d008201241e8810924660294004922b031205cc83881930021002e02480050052003408492312466179405283c7001200cc91586fd0016025c0918d99283a38fc2ae930f06be532c0c4874b0282005a005c005246204242f28033247a0024919922b0e96002ca274005803a04ac09680b50032042c03e80048033012431283d1014a00240068293003a062438b874b0032050438b800d0312006c149401d805200742268004803b0104012800d1276003414980050052025c92b85c70b7a496422585ab004201041e8801d14ea198c6038027024603e46dd85c30e861df40cf8725210100ae0208025801a0fac49d402382563824096401d8d0e0a0c344401b82e6005e838801185de00e2005c12b09c60e54002c0250036067c01480170022))) (q (ReplayFast.packedGroup 3 0x1e00281f100050016000893b000e002c00789010b0a154c2a38551055a0af43848827116622dc45c88a30f120034332847b0a262c5403a8b45241a14640028b671086082a002c57508ca001427887d2801b000400581f713cd002e0f2800103ce0bd2004c009000e0fac006800b078e145a006c00907d60f6400680010022001c40a80ce801b000400483eb07b2004400695850d22001c0b181bf205500360008015001a00241f58011000e005c1ec816302ea004c34889a0802f002c00483eb078e001c28b40158002002c00483c707d6038c439824111fe16bc1dd8e3f262e0a6a009c00b1e020022006c001000e) (q (ReplayFast.packedGroup 2 0x2c2d280090002001c07b400b8002001c005800d0596032a006c009000a0032005c00b000a00241e6800d801e16a2005c769000f00142c68001001e001c1e682de800f0004003800b001e0b2c4eb400b800a1632003c0050b1a0014000802f0b4a12940018a0b1422035c5044005800e000400280910005) (ReplayFast.packedGroup 0 0x8003000a003c40240038002000a002c009000a16a2000c1f1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37657 : (runProg 6 (evenMask 217) (s37657,get4 s37657 0) p37657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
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
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,(R Z7232 u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4788 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,(R (R Z5380 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u113 Z2557 113),Z6352,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3816,Z7393,(R u65 Z129 65)⟩,⟨Z1158,(R (R Z4948 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1956,(R Z5561 u103 103),Z1956,Z1956⟩,⟨Z2777,Z6522,Z2777,Z2777⟩⟩,⟨⟨(R Z347 u79 79),(R Z4199 u79 79),(R (R (R Z7662 u40 40) u88 88) u104 104),(R Z347 u79 79)⟩,⟨Z1354,Z5049,Z1354,Z1354⟩,⟨Z2210,(R Z5732 u107 107),Z2210,Z2210⟩,⟨(R Z2995 u124 124),Z6690,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z541,Z4494,Z7779,Z541⟩,⟨(R u93 Z1492 93),(R Z5280 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),Z6074,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,(R Z6975 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,Z7262,(R u65 Z25 65)⟩,⟨Z936,Z4819,Z936,Z936⟩,⟨Z1791,(R (R Z5410 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2605 113),Z6388,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,Z3873,(R (R Z7542 u40 40) u104 104),Z185⟩,⟨(R Z1198 u88 88),(R Z4973 u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1999 u40 40),Z5608,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2810,Z6558,Z2810,Z2810⟩⟩,⟨⟨(R u16 Z370 16),(R Z4247 u79 79),(R (R Z7686 u64 64) u88 88),(R u16 Z370 16)⟩,⟨Z1389,(R Z5210 u79 79),Z1389,Z1389⟩,⟨(R u60 Z2254 60),Z5798,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3055 60),Z6746,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,(R Z4567 u107 107),(R (R Z7805 u40 40) u104 104),Z573⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5308 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2467,Z6130,Z2467,Z2467⟩,⟨Z3382,(R Z7030 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R (R Z7312 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4872,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R Z5473 u103 103),Z1838,Z1838⟩,⟨(R (R Z2678 u84 84) u124 124),Z6428,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z247,(R Z3984 u79 79),Z7599,Z247⟩,⟨Z1254,Z4993,Z1254,Z1254⟩,⟨Z2154,Z5654,Z2154,Z2154⟩,⟨Z2867,Z6590,Z2867,Z2867⟩⟩,⟨⟨Z459,(R (R (R Z4290 u20 20) u84 84) u107 107),Z7715,Z459⟩,⟨Z1413,(R Z5233 u79 79),Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z5962,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6822 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z600,(R Z4680 u107 107),Z7821,Z600⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5333 u20 20) u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),Z6180,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,Z7121,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,Z7365,(R u1 Z90 1)⟩,⟨Z1127,(R (R Z4929 u79 79) u103 103),Z1127,Z1127⟩,⟨(R Z1870 u104 104),Z5533,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2748,(R Z6472 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z295 u78 78),Z4074,(R Z7639 u88 88),(R Z295 u78 78)⟩,⟨Z1327,Z5019,Z1327,Z1327⟩,⟨Z2181,(R Z5693 u107 107),Z2181,Z2181⟩,⟨Z2942,(R (R Z6624 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),Z4356,(R (R Z7745 u40 40) u104 104),(R Z507 u78 78)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5253 u79 79),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6022,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,(R (R Z6861 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z750 u13 13),Z4746,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5359 u20 20) u84 84),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6240,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,Z7156,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R (R Z7240 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4792 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R (R Z5388 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u49 Z2577 49),Z6360,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3825,(R Z7501 u88 88),(R Z162 u20 20)⟩,⟨Z1170,Z4956,Z1170,Z1170⟩,⟨Z1968,Z5568,Z1968,Z1968⟩,⟨Z2782,(R Z6530 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4212 u79 79),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R (R Z351 u79 79) u103 103)⟩,⟨Z1358,(R (R (R Z5195 u20 20) u79 79) u84 84),Z1358,Z1358⟩,⟨Z2214,(R Z5738 u107 107),Z2214,Z2214⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6702,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4516,Z7785,(R (R Z561 u79 79) u107 107)⟩,⟨(R u93 Z1496 93),(R (R (R Z5286 u79 79) u103 103) u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),Z6086,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3335,Z6987,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R (R Z7268 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z960 u20 20),Z4828,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1815 u107 107),Z5427,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2615 113),Z6396,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3877,Z7547,(R Z191 u84 84)⟩,⟨Z1205,Z4979,Z1205,Z1205⟩,⟨Z2083,Z5618,Z2083,Z2083⟩,⟨(R Z2835 u127 127),(R Z6566 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4258 u20 20) u84 84),(R (R Z7697 u40 40) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1393,(R (R Z5216 u79 79) u107 107),Z1393,Z1393⟩,⟨(R u60 Z2262 60),(R Z5818 u103 103),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3062 60),Z6757,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4608,(R (R Z7809 u40 40) u104 104),(R u16 Z578 16)⟩,⟨(R u93 Z1528 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),(R (R Z6140 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3417,(R (R Z7060 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z7330,(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z4881 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5490,Z1852,Z1852⟩,⟨(R u49 Z2682 49),Z6438,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3991,(R (R Z7608 u40 40) u104 104),(R u14 Z262 14)⟩,⟨(R u93 Z1287 93),Z4998,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z5659,Z2159,Z2159⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6600 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4296 u20 20) u84 84),Z7724,(R u14 Z472 14)⟩,⟨(R u60 Z1423 60),(R Z5238 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),Z5986,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6839,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z607,Z4716,(R Z7832 u64 64),Z607⟩,⟨(R u93 Z1590 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6192,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z7126,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R (R Z7371 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z1140,(R Z4933 u79 79),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z5537,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R Z6486 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z300,Z4096,(R (R (R Z7644 u40 40) u88 88) u104 104),Z300⟩,⟨Z1335,Z5027,Z1335,Z1335⟩,⟨Z2185,Z5715,Z2185,Z2185⟩,⟨(R u60 Z2958 60),Z6636,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4399 u107 107),Z7752,(R Z511 u78 78)⟩,⟨(R u29 Z1473 29),(R (R Z5260 u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6034,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6872,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4769 u79 79),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6258,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,(R Z7169 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,Z7248,(R u1 Z15 1)⟩,⟨(R Z907 u20 20),(R (R Z4797 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1761,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6368,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3830,Z7517,(R Z166 u20 20)⟩,⟨Z1187,Z4961,Z1187,Z1187⟩,⟨(R Z1973 u104 104),Z5579,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2786,(R (R Z6538 u40 40) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4224 u79 79) u103 103),(R Z7670 u88 88),(R u16 Z355 16)⟩,⟨Z1368,(R (R (R Z5199 u20 20) u79 79) u84 84),Z1368,Z1368⟩,⟨Z2244,(R Z5764 u103 103),Z2244,Z2244⟩,⟨(R u63 Z3018 63),(R Z6712 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z565,Z4528,(R (R Z7797 u40 40) u104 104),Z565⟩,⟨Z1500,(R (R Z5292 u79 79) u107 107),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6098 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3352,(R (R Z7009 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7272,(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R Z4841 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,Z5436,Z1821,Z1821⟩,⟨Z2628,(R Z6404 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R (R (R Z7570 u40 40) u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1215,(R Z4983 u103 103),Z1215,Z1215⟩,⟨(R u109 Z2116 109),(R Z5627 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6574,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4266 u20 20) u84 84),(R (R Z7706 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1400,(R Z5222 u79 79),Z1400,Z1400⟩,⟨Z2283,(R Z5839 u107 107),Z2283,Z2283⟩,⟨(R u60 Z3072 60),(R (R Z6771 u40 40) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4643 u103 103),(R (R Z7813 u40 40) u104 104),(R u16 Z583 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5321 u20 20) u84 84) u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6150,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,Z7100,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7339 u88 88),(R u65 Z66 65)⟩,⟨Z1101,(R (R (R Z4921 u20 20) u79 79) u84 84),Z1101,Z1101⟩,⟨Z1859,Z5504,Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R Z6450 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,(R Z4028 u107 107),Z7614,Z276⟩,⟨Z1304,(R Z5006 u107 107),Z1304,Z1304⟩,⟨Z2165,Z5668,Z2165,Z2165⟩,⟨Z2893,(R (R Z6608 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z488,(R (R Z4308 u20 20) u84 84),(R (R Z7733 u40 40) u104 104),Z488⟩,⟨(R Z1434 u20 20),(R Z5242 u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2318 109),Z5994,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3196,(R (R Z6848 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z614 u80 80),Z4737,(R Z7847 u64 64),(R Z614 u80 80)⟩,⟨(R Z1628 u64 64),(R (R Z5347 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6204 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R (R Z7145 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R (R Z7375 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R Z4940 u20 20) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5544,Z1924,Z1924⟩,⟨Z2769,Z6500,Z2769,Z2769⟩⟩,⟨⟨Z314,Z4107,(R Z7650 u88 88),Z314⟩,⟨Z1344,(R Z5032 u103 103),Z1344,Z1344⟩,⟨Z2191,Z5720,Z2191,Z2191⟩,⟨Z2979,(R Z6650 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z522,Z4444,(R (R Z7769 u40 40) u104 104),Z522⟩,⟨(R u93 Z1484 93),(R Z5264 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6050,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3306,Z6899,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4776 u79 79) u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5369 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6272,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3551,(R (R Z7180 u40 40) u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7254,(R u65 Z21 65)⟩,⟨(R Z930 u84 84),Z4809,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1770,(R (R Z5401 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2591 49),Z6378,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z176,Z3860,(R (R Z7531 u40 40) u104 104),Z176⟩,⟨Z1193,Z4968,Z1193,Z1193⟩,⟨Z1989,(R Z5600 u103 103),Z1989,Z1989⟩,⟨Z2797,Z6546,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4232 u79 79) u107 107),(R Z7682 u88 88),(R u16 Z361 16)⟩,⟨Z1380,(R (R (R Z5203 u20 20) u79 79) u84 84),Z1380,Z1380⟩,⟨(R u60 Z2248 60),(R Z5775 u107 107),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3049 u107 107) u124 124),Z6724,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z569,Z4539,(R (R Z7801 u40 40) u104 104),Z569⟩,⟨(R u29 Z1504 29),(R (R Z5298 u79 79) u107 107),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6118,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3363,(R (R Z7014 u40 40) u104 104),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7286 u64 64),(R u1 Z38 1)⟩,⟨Z988,Z4854,Z988,Z988⟩,⟨Z1828,Z5449,Z1828,Z1828⟩,⟨Z2666,Z6416,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z227 65),Z3885,Z7585,(R u65 Z227 65)⟩,⟨(R Z1224 u20 20),Z4987,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2145,Z5636,Z2145,Z2145⟩,⟨Z2847,Z6582,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4280 u20 20) u84 84),(R (R Z7710 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5227 u79 79) u103 103),Z1409,Z1409⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z5855 u107 107),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6777,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z593,Z4656,(R (R (R Z7817 u40 40) u64 64) u104 104),Z593⟩,⟨(R u29 Z1564 29),(R (R Z5328 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),Z6162,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3456,(R Z7114 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R (R Z7354 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1114,(R Z4925 u79 79),Z1114,Z1114⟩,⟨(R Z1866 u104 104),(R Z5524 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z286,(R Z4056 u79 79),(R (R (R Z7635 u40 40) u88 88) u104 104),Z286⟩,⟨Z1317,(R Z5013 u103 103),Z1317,Z1317⟩,⟨Z2175,(R Z5682 u103 103),Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R Z6616 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z500,(R Z4338 u103 103),(R (R Z7741 u40 40) u104 104),Z500⟩,⟨Z1451,(R Z5249 u79 79),Z1451,Z1451⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R (R Z6857 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4742,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),(R (R Z5353 u20 20) u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2521 113),Z6224,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,(R (R (R Z7151 u40 40) u64 64) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,Z7381,(R u65 Z125 65)⟩,⟨Z1148,(R (R (R Z4944 u20 20) u84 84) u103 103),Z1148,Z1148⟩,⟨(R Z1945 u40 40),(R Z5553 u107 107),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2773,Z6512,Z2773,Z2773⟩⟩,⟨⟨Z323,(R (R (R Z4190 u20 20) u79 79) u84 84),(R Z7656 u88 88),Z323⟩,⟨Z1348,Z5040,Z1348,Z1348⟩,⟨Z2203,(R (R Z5726 u103 103) u107 107),Z2203,Z2203⟩,⟨Z2991,Z6666,Z2991,Z2991⟩⟩,⟨⟨Z533,Z4464,(R (R Z7773 u40 40) u104 104),Z533⟩,⟨(R u93 Z1488 93),(R Z5273 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6062,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6951 u40 40) u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R Z4784 u20 20) u84 84),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1735,(R (R Z5375 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6282,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3572,(R (R Z7207 u40 40) u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,(R Z7235 u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4789 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R (R Z5383 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z6354 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3817,Z7395,(R u65 Z130 65)⟩,⟨Z1160,(R (R Z4950 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1957,(R Z5562 u103 103),Z1957,Z1957⟩,⟨Z2778,Z6524,Z2778,Z2778⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4203 u79 79),(R (R (R Z7663 u40 40) u88 88) u104 104),(R (R Z348 u79 79) u103 103)⟩,⟨Z1355,Z5052,Z1355,Z1355⟩,⟨Z2211,Z5733,Z2211,Z2211⟩,⟨(R Z2996 u124 124),Z6694,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z546,Z4499,Z7780,Z546⟩,⟨(R u93 Z1493 93),(R Z5281 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6078,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,(R Z6976 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R (R Z7265 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z953,Z4822,Z953,Z953⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z5413 u20 20) u84 84),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2612 113),Z6390,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3874,(R (R Z7543 u40 40) u104 104),(R Z188 u84 84)⟩,⟨(R Z1199 u88 88),Z4974,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2001 u40 40),Z5610,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2817,Z6560,Z2817,Z2817⟩⟩,⟨⟨Z380,(R Z4248 u79 79),(R (R Z7689 u40 40) u104 104),Z380⟩,⟨Z1390,(R Z5212 u79 79),Z1390,Z1390⟩,⟨(R u60 Z2256 60),(R Z5802 u107 107),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3056 60),Z6748,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,(R Z4568 u107 107),(R (R Z7806 u40 40) u104 104),Z574⟩,⟨(R u29 Z1509 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,Z6134,Z2473,Z2473⟩,⟨Z3385,Z7032,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z7320 u88 88),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z4874,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z5479,Z1846,Z1846⟩,⟨(R (R Z2679 u84 84) u124 124),Z6430,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z3985 u20 20) u84 84),(R (R Z7605 u40 40) u104 104),(R u14 Z255 14)⟩,⟨(R u29 Z1255 29),(R Z4994 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z5655 u103 103),Z2156,Z2156⟩,⟨Z2868,Z6594,Z2868,Z2868⟩⟩,⟨⟨(R u14 Z460 14),(R (R (R Z4292 u20 20) u84 84) u107 107),Z7716,(R u14 Z460 14)⟩,⟨Z1416,(R Z5235 u79 79),Z1416,Z1416⟩,⟨(R u45 Z2306 45),Z5966,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R Z6827 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z601,(R Z4687 u107 107),Z7823,Z601⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5334 u20 20) u84 84) u107 107),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2509 113),Z6182,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7122,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7366,(R u1 Z91 1)⟩,⟨Z1128,(R Z4930 u79 79),Z1128,Z1128⟩,⟨Z1871,(R Z5534 u103 103),Z1871,Z1871⟩,⟨Z2749,(R Z6476 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z297 u78 78),Z4083,(R Z7640 u88 88),(R Z297 u78 78)⟩,⟨Z1330,(R Z5021 u103 103),Z1330,Z1330⟩,⟨Z2182,(R Z5694 u107 107),Z2182,Z2182⟩,⟨Z2946,(R (R (R Z6626 u40 40) u64 64) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),Z4364,(R (R Z7746 u40 40) u104 104),(R Z508 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5254 u79 79),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R Z6026 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z6862 u40 40) u64 64) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4747,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5361 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6242,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3536,Z7160,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z7241,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4793 u20 20) u84 84) u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R (R (R (R Z5391 u20 20) u84 84) u103 103) u107 107),Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z6362,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z163,Z3826,(R (R (R Z7504 u40 40) u88 88) u104 104),Z163⟩,⟨Z1172,Z4957,Z1172,Z1172⟩,⟨Z1969,(R Z5572 u107 107),Z1969,Z1969⟩,⟨Z2783,(R Z6532 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4215 u79 79),(R Z7667 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1359,(R (R (R Z5196 u20 20) u79 79) u84 84),Z1359,Z1359⟩,⟨Z2215,(R Z5739 u107 107),Z2215,Z2215⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6704,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z562 u107 107),Z4520,Z7791,(R Z562 u107 107)⟩,⟨(R u93 Z1497 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6090,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3337,(R (R Z6993 u40 40) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R Z7269 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z962,(R Z4830 u103 103),Z962,Z962⟩,⟨(R (R Z1817 u103 103) u107 107),Z5432,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2616 113),(R Z6398 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3878,Z7555,(R Z192 u84 84)⟩,⟨Z1209,Z4980,Z1209,Z1209⟩,⟨(R u45 Z2084 45),(R Z5619 u107 107),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),(R Z6568 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4260 u20 20) u84 84),Z7698,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1394,(R Z5217 u79 79),Z1394,Z1394⟩,⟨Z2264,(R Z5819 u103 103),Z2264,Z2264⟩,⟨(R u60 Z3066 60),Z6761,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z579,Z4616,(R (R Z7810 u40 40) u104 104),Z579⟩,⟨(R u93 Z1530 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6142,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3422,Z7064,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R Z7334 u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z4887,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,(R Z5494 u107 107),Z1853,Z1853⟩,⟨(R u49 Z2687 49),Z6440,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z263,Z4000,(R (R Z7609 u40 40) u104 104),Z263⟩,⟨(R u93 Z1292 93),Z5000,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2160,Z5661,Z2160,Z2160⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6602 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z475,(R (R Z4298 u20 20) u84 84),Z7727,Z475⟩,⟨(R u60 Z1426 60),(R (R Z5239 u79 79) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),Z5988,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6840 u40 40) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z611,(R Z4734 u79 79),Z7838,Z611⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5341 u20 20) u84 84),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2513 113),Z6194,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,(R (R Z7129 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R (R Z7372 u40 40) u104 104),(R u1 Z102 1)⟩,⟨Z1141,(R Z4935 u79 79),Z1141,Z1141⟩,⟨(R u109 Z1906 109),Z5538,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z6494,Z2762,Z2762⟩⟩,⟨⟨Z308,(R Z4099 u107 107),(R Z7645 u88 88),Z308⟩,⟨Z1336,(R Z5029 u103 103),Z1336,Z1336⟩,⟨Z2186,(R Z5717 u103 103),Z2186,Z2186⟩,⟨(R u60 Z2959 60),Z6644,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z512,Z4416,Z7757,Z512⟩,⟨(R u29 Z1474 29),(R Z5261 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6038,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6879,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4772 u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5366 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6262 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3546,Z7170,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7249 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z908,Z4802,Z908,Z908⟩,⟨Z1762,(R (R (R Z5397 u20 20) u84 84) u107 107),Z1762,Z1762⟩,⟨(R u49 Z2588 49),(R (R Z6370 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3854,Z7519,(R Z167 u20 20)⟩,⟨Z1190,Z4962,Z1190,Z1190⟩,⟨(R Z1974 u104 104),Z5587,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R (R Z6540 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z356,(R Z4227 u79 79),(R Z7671 u88 88),Z356⟩,⟨Z1369,(R (R (R (R Z5200 u20 20) u79 79) u84 84) u103 103),Z1369,Z1369⟩,⟨(R u60 Z2245 60),(R Z5766 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z6715,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4531 u107 107),(R (R Z7798 u40 40) u104 104),(R u16 Z566 16)⟩,⟨(R u29 Z1501 29),(R Z5293 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6102,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,(R (R Z7010 u40 40) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3674,Z7274,Z35⟩,⟨(R Z984 u84 84),Z4850,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R u60 Z2645 60),Z6408,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z218 u13 13),Z3882,(R Z7571 u88 88),(R Z218 u13 13)⟩,⟨Z1216,Z4984,Z1216,Z1216⟩,⟨(R u109 Z2128 109),(R Z5630 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z6576,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4270 u20 20) u84 84),(R (R Z7707 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1406,(R Z5223 u79 79),Z1406,Z1406⟩,⟨Z2286,Z5843,Z2286,Z2286⟩,⟨(R (R u60 Z3073 60) u64 64),Z6772,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4644 u103 103),(R (R (R Z7814 u40 40) u64 64) u104 104),(R u16 Z584 16)⟩,⟨(R Z1552 u78 78),(R (R Z5322 u20 20) u84 84),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2493 49),Z6154,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3452,(R Z7106 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R Z7341 u88 88),(R u65 Z67 65)⟩,⟨Z1107,(R Z4922 u79 79),Z1107,Z1107⟩,⟨Z1860,Z5516,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R Z6452 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z4043,Z7627,Z277⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨Z2166,Z5670,Z2166,Z2166⟩,⟨(R u49 Z2895 49),(R (R Z6610 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z489,Z4331,Z7734,Z489⟩,⟨Z1440,(R Z5243 u79 79),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z5996,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3198,Z6849,Z3198,Z3198⟩⟩,⟨⟨(R Z616 u80 80),Z4738,Z7849,(R Z616 u80 80)⟩,⟨Z1639,(R (R Z5348 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u113 Z2517 113),Z6210,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R (R Z7146 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R (R (R Z7376 u40 40) u64 64) u104 104),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R (R Z4941 u20 20) u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1931,Z5547,Z1931,Z1931⟩,⟨Z2770,(R (R Z6502 u40 40) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z315,Z4108,(R (R (R Z7652 u40 40) u88 88) u104 104),Z315⟩,⟨Z1345,(R Z5034 u103 103),Z1345,Z1345⟩,⟨Z2197,Z5721,Z2197,Z2197⟩,⟨Z2982,(R Z6652 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z524,(R Z4446 u107 107),(R (R Z7770 u40 40) u104 104),Z524⟩,⟨(R u93 Z1485 93),(R Z5266 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z6054 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3310,(R (R Z6909 u40 40) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4777 u79 79),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1712,(R (R Z5371 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6276,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3563,Z7181,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z7257 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),Z4811,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1787,(R (R (R Z5403 u20 20) u84 84) u107 107),Z1787,Z1787⟩,⟨(R u113 Z2602 113),Z6382,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,Z3861,(R (R Z7539 u40 40) u104 104),Z178⟩,⟨(R Z1195 u88 88),Z4969,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1994,Z5601,Z1994,Z1994⟩,⟨Z2803,Z6548,Z2803,Z2803⟩⟩,⟨⟨(R u16 Z364 16),(R Z4236 u79 79),(R Z7683 u88 88),(R u16 Z364 16)⟩,⟨Z1382,(R (R (R Z5204 u20 20) u79 79) u84 84),Z1382,Z1382⟩,⟨(R u60 Z2250 60),(R Z5777 u107 107),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z6729,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4540,(R (R (R Z7802 u40 40) u64 64) u104 104),(R u16 Z570 16)⟩,⟨(R u29 Z1505 29),(R (R Z5299 u79 79) u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),(R Z6122 u88 88),(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2433 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3370,(R (R (R Z7015 u40 40) u64 64) u104 104),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,Z7288,(R u1 Z39 1)⟩,⟨Z1042,Z4857,Z1042,Z1042⟩,⟨Z1832,Z5455,Z1832,Z1832⟩,⟨(R Z2675 u124 124),(R (R Z6418 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R (R Z7589 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1225,Z4989,Z1225,Z1225⟩,⟨Z2150,(R Z5638 u107 107),Z2150,Z2150⟩,⟨Z2853,Z6584,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4282 u20 20) u84 84) u103 103),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5229 u79 79) u107 107),Z1410,Z1410⟩,⟨(R (R Z2293 u107 107) u124 124),(R Z5858 u107 107),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6798 u40 40) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z594,Z4659,Z7818,Z594⟩,⟨(R u29 Z1565 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),(R Z6166 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,(R Z7116 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R (R Z7362 u40 40) u104 104),(R u65 Z71 65)⟩,⟨Z1117,(R Z4926 u79 79),Z1117,Z1117⟩,⟨(R Z1867 u104 104),(R Z5526 u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2737,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2737,Z2737⟩⟩,⟨⟨Z289,(R (R Z4058 u20 20) u84 84),(R Z7636 u88 88),Z289⟩,⟨Z1321,(R Z5015 u107 107),Z1321,Z1321⟩,⟨Z2176,(R Z5683 u103 103),Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R (R Z6618 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z501,(R Z4346 u107 107),(R (R Z7742 u40 40) u104 104),Z501⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5250 u79 79) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R (R Z6858 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4743 u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1655 u80 80),(R (R (R Z5355 u20 20) u84 84) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,(R Z6230 u64 64),Z2522,Z2522⟩,⟨Z3505,Z7152,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,Z7384,(R u65 Z126 65)⟩,⟨Z1149,(R (R Z4945 u20 20) u84 84),Z1149,Z1149⟩,⟨(R Z1946 u40 40),Z5554,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2774,Z6516,Z2774,Z2774⟩⟩,⟨⟨Z325,(R (R (R Z4191 u20 20) u79 79) u84 84),(R Z7658 u88 88),Z325⟩,⟨Z1349,(R Z5042 u107 107),Z1349,Z1349⟩,⟨Z2204,(R Z5727 u103 103),Z2204,Z2204⟩,⟨Z2992,Z6668,Z2992,Z2992⟩⟩,⟨⟨Z534,(R Z4482 u103 103),(R (R Z7774 u40 40) u104 104),Z534⟩,⟨(R u93 Z1489 93),(R (R Z5277 u79 79) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6066,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6952,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z4785 u20 20) u84 84),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1736,(R (R (R Z5376 u20 20) u84 84) u107 107),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6286,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3574,(R (R Z7219 u40 40) u104 104),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7236 u88 88),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4790 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,(R (R Z5385 u20 20) u84 84),Z1752,Z1752⟩,⟨Z2575,(R Z6356 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z139,Z3821,(R Z7397 u64 64),Z139⟩,⟨Z1161,Z4952,Z1161,Z1161⟩,⟨Z1960,(R Z5564 u103 103),Z1960,Z1960⟩,⟨Z2780,Z6526,Z2780,Z2780⟩⟩,⟨⟨(R Z349 u103 103),(R Z4207 u79 79),(R (R (R Z7664 u40 40) u88 88) u104 104),(R Z349 u103 103)⟩,⟨Z1356,(R (R (R Z5193 u20 20) u79 79) u84 84),Z1356,Z1356⟩,⟨Z2212,Z5734,Z2212,Z2212⟩,⟨(R Z2998 u124 124),Z6696,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4506,Z7782,(R Z559 u79 79)⟩,⟨(R u93 Z1494 93),(R Z5283 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6082,Z2382,Z2382⟩,⟨Z3328,(R Z6980 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R (R Z7266 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),Z4824,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5420,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z189,Z3875,(R (R Z7544 u40 40) u104 104),Z189⟩,⟨Z1203,Z4975,Z1203,Z1203⟩,⟨(R Z2002 u40 40),Z5613,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2820,Z6562,Z2820,Z2820⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4254 u20 20) u84 84),Z7690,(R (R Z400 u80 80) u88 88)⟩,⟨Z1391,(R Z5213 u79 79),Z1391,Z1391⟩,⟨(R u60 Z2258 60),(R Z5803 u107 107),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3060 60),Z6753,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4583,(R (R (R Z7807 u40 40) u64 64) u104 104),(R u16 Z576 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5314 u20 20) u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2482 u104 104),Z6136,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3390,Z7055,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R (R Z7324 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z4876 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5484 u103 103),Z1847,Z1847⟩,⟨(R (R Z2680 u84 84) u124 124),Z6432,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z3986 u20 20) u84 84),(R (R Z7606 u40 40) u104 104),(R u14 Z256 14)⟩,⟨(R u93 Z1281 93),(R Z4996 u107 107),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,(R Z5657 u107 107),Z2157,Z2157⟩,⟨Z2871,Z6596,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4294 u20 20) u84 84),Z7720,(R u14 Z466 14)⟩,⟨(R u60 Z1417 60),(R Z5236 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5974,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6831 u40 40) u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z605,(R Z4688 u107 107),Z7828,Z605⟩,⟨(R u93 Z1580 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R Z6186 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,Z7124,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z7367,(R u1 Z92 1)⟩,⟨Z1131,(R (R Z4931 u79 79) u107 107),Z1131,Z1131⟩,⟨(R u45 Z1873 45),Z5535,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,(R Z6480 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z298 u78 78),(R Z4090 u103 103),(R Z7641 u88 88),(R Z298 u78 78)⟩,⟨Z1332,(R Z5023 u107 107),Z1332,Z1332⟩,⟨Z2183,Z5700,Z2183,Z2183⟩,⟨(R u60 Z2950 60),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z509,Z4388,(R (R (R Z7747 u40 40) u64 64) u104 104),Z509⟩,⟨(R u29 Z1468 29),(R Z5256 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R Z6028 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6863,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4749,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5363 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6246 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,Z7167,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7242,(R u1 Z11 1)⟩,⟨Z883,(R (R Z4794 u20 20) u84 84),Z883,Z883⟩,⟨Z1759,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2579 49),Z6364,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3827,(R Z7505 u88 88),(R Z164 u20 20)⟩,⟨Z1174,(R Z4958 u103 103),Z1174,Z1174⟩,⟨(R Z1971 u104 104),(R Z5573 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,Z6534,Z2784,Z2784⟩⟩,⟨⟨Z353,(R Z4219 u79 79),(R Z7668 u88 88),Z353⟩,⟨Z1360,(R (R (R Z5197 u20 20) u79 79) u84 84),Z1360,Z1360⟩,⟨Z2242,(R Z5741 u107 107),Z2242,Z2242⟩,⟨(R u60 Z3009 60),(R Z6706 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z4523 u103 103),Z7794,(R (R Z563 u79 79) u107 107)⟩,⟨(R u93 Z1498 93),(R (R Z5288 u79 79) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6092,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,(R (R Z7001 u40 40) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R (R Z7270 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z979,Z4831,Z979,Z979⟩,⟨Z1818,Z5434,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R Z6400 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3879,Z7562,(R Z193 u84 84)⟩,⟨Z1210,Z4981,Z1210,Z1210⟩,⟨(R u45 Z2090 45),Z5620,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6570 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4262 u20 20) u84 84),Z7702,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1395,(R Z5218 u79 79),Z1395,Z1395⟩,⟨Z2279,(R (R Z5823 u103 103) u107 107),Z2279,Z2279⟩,⟨(R u60 Z3067 60),Z6762,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z580,(R Z4624 u103 103),(R (R (R Z7811 u40 40) u64 64) u104 104),Z580⟩,⟨(R u93 Z1531 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6146,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3427,(R (R Z7087 u40 40) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R (R (R Z7335 u40 40) u88 88) u104 104),(R u65 Z64 65)⟩,⟨Z1091,Z4894,Z1091,Z1091⟩,⟨Z1854,(R Z5495 u107 107),Z1854,Z1854⟩,⟨(R u49 Z2688 49),Z6442,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z267 14),Z4004,(R (R Z7610 u40 40) u104 104),(R u14 Z267 14)⟩,⟨(R u93 Z1293 93),(R Z5004 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,(R Z5664 u103 103),Z2162,Z2162⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6604 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4300 u20 20) u84 84),Z7728,(R u14 Z478 14)⟩,⟨(R u60 Z1429 60),(R Z5240 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2316 109),Z5990,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),Z6841,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4735 u20 20) u84 84),Z7840,(R Z612 u80 80)⟩,⟨Z1606,(R (R Z5342 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6198,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R (R Z7137 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R (R Z7373 u40 40) u104 104),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R (R Z4938 u20 20) u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),Z5540,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2763,Z6496,Z2763,Z2763⟩⟩,⟨⟨Z309,(R Z4100 u107 107),(R Z7646 u88 88),Z309⟩,⟨Z1337,(R (R Z5030 u103 103) u107 107),Z1337,Z1337⟩,⟨Z2187,Z5718,Z2187,Z2187⟩,⟨(R u60 Z2962 60),Z6646,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z518,Z4422,Z7763,Z518⟩,⟨(R u29 Z1477 29),(R (R Z5262 u79 79) u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6046,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3304,(R (R Z6893 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z785 16),(R Z4773 u79 79),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5367 u20 20) u84 84) u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6264 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3547,(R Z7172 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7250,(R u65 Z19 65)⟩,⟨Z926,Z4804,Z926,Z926⟩,⟨Z1763,(R (R Z5398 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u49 Z2589 49),(R (R Z6372 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z172,Z3858,(R (R Z7523 u40 40) u104 104),Z172⟩,⟨Z1191,Z4964,Z1191,Z1191⟩,⟨Z1975,Z5589,Z1975,Z1975⟩,⟨(R u63 Z2795 63),Z6542,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4228 u79 79),(R Z7675 u88 88),(R u16 Z358 16)⟩,⟨Z1370,(R (R (R Z5201 u20 20) u79 79) u84 84),Z1370,Z1370⟩,⟨Z2246,Z5770,Z2246,Z2246⟩,⟨(R (R Z3047 u124 124) u127 127),Z6722,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z567,(R Z4532 u107 107),(R (R Z7799 u40 40) u104 104),Z567⟩,⟨(R u29 Z1502 29),(R Z5294 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6106,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3357,(R (R Z7011 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7281,(R u1 Z36 1)⟩,⟨(R Z985 u84 84),(R Z4851 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1826,Z5441,Z1826,Z1826⟩,⟨(R Z2651 u20 20),Z6410,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R Z7576 u88 88),(R u65 Z221 65)⟩,⟨Z1217,(R Z4985 u107 107),Z1217,Z1217⟩,⟨(R Z2133 u107 107),(R Z5632 u107 107),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2841,Z6578,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4272 u20 20) u84 84),(R (R Z7708 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1407,(R Z5224 u79 79),Z1407,Z1407⟩,⟨(R (R Z2289 u107 107) u124 124),Z5845,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6775,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z585,(R Z4651 u107 107),(R (R Z7815 u40 40) u104 104),Z585⟩,⟨Z1553,(R (R Z5323 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6156,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3454,(R (R (R Z7110 u40 40) u88 88) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R (R Z7345 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1108,(R Z4923 u79 79),Z1108,Z1108⟩,⟨Z1864,Z5521,Z1864,Z1864⟩,⟨(R u113 Z2719 113),(R Z6458 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,Z4044,(R Z7629 u64 64),Z283⟩,⟨Z1310,Z5008,Z1310,Z1310⟩,⟨Z2170,Z5676,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R (R Z6612 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,Z4334,Z7735,Z495⟩,⟨Z1442,(R Z5245 u79 79),Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R (R Z5998 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3199,Z6850,Z3199,Z3199⟩⟩,⟨⟨(R Z617 u80 80),Z4739,(R Z7851 u64 64),(R Z617 u80 80)⟩,⟨Z1645,(R (R Z5350 u20 20) u84 84),Z1645,Z1645⟩,⟨(R u113 Z2518 113),Z6218,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,(R (R Z7148 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z7377,(R u65 Z117 65)⟩,⟨Z1146,(R (R Z4942 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1942,Z5549,Z1942,Z1942⟩,⟨Z2771,(R (R Z6504 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z320,Z4115,(R Z7653 u88 88),Z320⟩,⟨Z1346,(R Z5036 u107 107),Z1346,Z1346⟩,⟨Z2198,Z5723,Z2198,Z2198⟩,⟨Z2989,Z6662,Z2989,Z2989⟩⟩,⟨⟨Z525,(R Z4448 u107 107),(R (R Z7771 u40 40) u104 104),Z525⟩,⟨(R u93 Z1486 93),(R Z5268 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6056 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z6924 u40 40) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4779 u79 79),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1723,(R (R Z5373 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6278,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,Z7185,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7258,(R u65 Z23 65)⟩,⟨(R Z932 u84 84),Z4814,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1788,(R (R (R Z5404 u20 20) u84 84) u107 107),Z1788,Z1788⟩,⟨(R u113 Z2603 113),Z6384,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z180,Z3866,(R (R Z7540 u40 40) u104 104),Z180⟩,⟨(R Z1196 u88 88),Z4970,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,(R Z5602 u107 107),Z1996,Z1996⟩,⟨(R u63 Z2804 63),Z6550,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z365,(R Z4239 u79 79),(R (R Z7684 u64 64) u88 88),Z365⟩,⟨Z1383,(R (R (R Z5206 u20 20) u79 79) u84 84),Z1383,Z1383⟩,⟨Z2251,Z5784,Z2251,Z2251⟩,⟨(R (R Z3051 u107 107) u127 127),Z6739,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R u16 Z571 16),Z4547,(R (R Z7803 u40 40) u104 104),(R u16 Z571 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5301 u79 79) u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2435,(R Z6124 u88 88),Z2435,Z2435⟩,⟨Z3373,Z7017,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,Z7290,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z4859,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R Z5458 u107 107),Z1833,Z1833⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6420 u40 40) u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3946,Z7595,(R u65 Z233 65)⟩,⟨(R Z1226 u20 20),Z4991,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2151,(R Z5641 u107 107),Z2151,Z2151⟩,⟨(R (R Z2861 u40 40) u64 64),Z6586,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4286 u20 20) u84 84),Z7712,(R u65 Z452 65)⟩,⟨Z1411,(R Z5230 u79 79),Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z5864,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6810 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z595,Z4668,Z7819,Z595⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5330 u20 20) u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2506 113),Z6170,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,(R (R Z7117 u64 64) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7363,Z88⟩,⟨Z1119,(R Z4927 u79 79),Z1119,Z1119⟩,⟨Z1868,Z5527,Z1868,Z1868⟩,⟨Z2738,(R Z6468 u88 88),Z2738,Z2738⟩⟩,⟨⟨Z292,(R (R Z4059 u20 20) u84 84),(R Z7637 u88 88),Z292⟩,⟨Z1322,Z5016,Z1322,Z1322⟩,⟨Z2177,Z5688,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z6620 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,(R Z4347 u107 107),(R (R Z7743 u40 40) u104 104),Z505⟩,⟨(R Z1462 u124 124),(R Z5251 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),Z6014,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,(R (R Z6859 u40 40) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4744,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5357 u20 20) u84 84) u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R Z6232 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,Z7154,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,Z7386,(R u65 Z127 65)⟩,⟨Z1154,(R (R (R Z4946 u20 20) u84 84) u107 107),Z1154,Z1154⟩,⟨(R Z1948 u40 40),Z5555,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2775,Z6518,Z2775,Z2775⟩⟩,⟨⟨Z329,(R (R (R Z4192 u20 20) u79 79) u84 84),(R (R (R Z7660 u40 40) u88 88) u104 104),Z329⟩,⟨Z1351,(R Z5043 u107 107),Z1351,Z1351⟩,⟨Z2205,(R Z5728 u103 103),Z2205,Z2205⟩,⟨(R Z2993 u124 124),Z6676,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z536,(R Z4490 u107 107),(R (R (R Z7775 u40 40) u64 64) u104 104),Z536⟩,⟨(R u93 Z1490 93),(R Z5278 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R (R Z6070 u40 40) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,(R Z6971 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4786 u20 20) u84 84),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1737,(R (R Z5377 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6288,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,(R (R (R Z7230 u40 40) u88 88) u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7239,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4791 u20 20) u84 84) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,(R (R Z5386 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u49 Z2576 49),Z6358,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z141,Z3823,(R (R Z7493 u40 40) u104 104),Z141⟩,⟨Z1167,Z4953,Z1167,Z1167⟩,⟨Z1967,Z5567,Z1967,Z1967⟩,⟨Z2781,Z6528,Z2781,Z2781⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4211 u79 79),(R (R (R Z7665 u40 40) u88 88) u104 104),(R (R Z350 u79 79) u103 103)⟩,⟨Z1357,(R (R (R Z5194 u20 20) u79 79) u84 84),Z1357,Z1357⟩,⟨Z2213,Z5736,Z2213,Z2213⟩,⟨Z2999,(R Z6698 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4515,Z7783,(R (R Z560 u79 79) u107 107)⟩,⟨(R u93 Z1495 93),(R (R Z5285 u79 79) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6084,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R (R Z6984 u40 40) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R (R Z7267 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z959 u20 20),Z4827,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1814 u103 103),Z5422,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),Z6394,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3876,(R (R (R Z7545 u40 40) u64 64) u104 104),(R Z190 u84 84)⟩,⟨Z1204,Z4977,Z1204,Z1204⟩,⟨Z2003,Z5615,Z2003,Z2003⟩,⟨(R (R Z2834 u103 103) u127 127),Z6564,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4256 u20 20) u84 84),Z7694,(R (R Z402 u88 88) u104 104)⟩,⟨Z1392,(R Z5215 u79 79),Z1392,Z1392⟩,⟨(R u60 Z2259 60),Z5809,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3061 60),(R (R Z6756 u40 40) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4600 u107 107),(R (R Z7808 u40 40) u104 104),(R u16 Z577 16)⟩,⟨(R u93 Z1527 93),(R (R Z5315 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6138 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3413,(R Z7056 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z7328,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z4879 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5489,Z1848,Z1848⟩,⟨Z2681,Z6434,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z3988 u20 20) u84 84),(R (R Z7607 u40 40) u104 104),(R u14 Z261 14)⟩,⟨(R u93 Z1286 93),Z4997,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z5658,Z2158,Z2158⟩,⟨Z2877,(R Z6598 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4295 u20 20) u84 84),Z7721,(R u14 Z471 14)⟩,⟨(R u60 Z1420 60),(R Z5237 u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),(R Z5982 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6832,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z606,Z4715,Z7830,Z606⟩,⟨(R u93 Z1581 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6190,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3471,Z7125,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R (R Z7370 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z1139,(R Z4932 u79 79),Z1139,Z1139⟩,⟨(R u45 Z1886 45),(R Z5536 u107 107),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2754,(R Z6484 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z299 u78 78),(R Z4092 u103 103),(R Z7643 u88 88),(R Z299 u78 78)⟩,⟨Z1333,Z5025,Z1333,Z1333⟩,⟨Z2184,Z5713,Z2184,Z2184⟩,⟨Z2952,Z6630,Z2952,Z2952⟩⟩,⟨⟨(R Z510 u78 78),(R Z4392 u103 103),Z7748,(R Z510 u78 78)⟩,⟨(R u29 Z1470 29),(R Z5259 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6030,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6865,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R (R Z4768 u20 20) u79 79) u84 84),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5364 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6254,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3543,Z7168,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7245,(R u1 Z12 1)⟩,⟨(R Z906 u20 20),(R (R Z4795 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1760,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2586 49),Z6366,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3829,(R (R Z7514 u40 40) u104 104),(R Z165 u20 20)⟩,⟨Z1186,(R Z4960 u107 107),Z1186,Z1186⟩,⟨(R Z1972 u104 104),(R Z5575 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,Z6536,Z2785,Z2785⟩⟩,⟨⟨Z354,(R (R Z4223 u79 79) u103 103),(R Z7669 u88 88),Z354⟩,⟨Z1362,(R (R (R Z5198 u20 20) u79 79) u84 84),Z1362,Z1362⟩,⟨Z2243,Z5745,Z2243,Z2243⟩,⟨Z3015,(R Z6710 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4524 u103 103),(R Z7796 u64 64),(R (R Z564 u79 79) u107 107)⟩,⟨(R u93 Z1499 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),Z6094,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3351,Z7002,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R (R (R Z7271 u40 40) u64 64) u104 104),(R u65 Z32 65)⟩,⟨Z980,Z4836,Z980,Z980⟩,⟨Z1820,(R Z5435 u103 103),Z1820,Z1820⟩,⟨Z2626,(R Z6402 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z194,Z3880,(R Z7565 u64 64),Z194⟩,⟨Z1211,Z4982,Z1211,Z1211⟩,⟨(R u109 Z2115 109),Z5623,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6572 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z406,(R (R Z4265 u20 20) u84 84),(R (R Z7705 u40 40) u104 104),Z406⟩,⟨Z1396,(R Z5220 u79 79),Z1396,Z1396⟩,⟨Z2281,(R (R Z5824 u103 103) u107 107),Z2281,Z2281⟩,⟨(R u60 Z3068 60),Z6768,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4627 u103 103) u107 107),(R (R Z7812 u40 40) u104 104),(R u16 Z582 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6148,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3433,(R (R Z7099 u40 40) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z7336 u88 88),(R u65 Z65 65)⟩,⟨Z1095,Z4899,Z1095,Z1095⟩,⟨Z1858,Z5501,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R Z6446 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z4008,(R (R (R Z7611 u40 40) u64 64) u104 104),Z270⟩,⟨(R u93 Z1299 93),Z5005,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2164,(R Z5666 u107 107),Z2164,Z2164⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6606 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z483,(R (R Z4306 u20 20) u84 84),Z7730,Z483⟩,⟨(R u60 Z1432 60),(R (R Z5241 u79 79) u107 107),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),Z5992,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z6842,Z3195,Z3195⟩⟩,⟨⟨(R Z613 u80 80),Z4736,Z7843,(R Z613 u80 80)⟩,⟨(R u16 Z1623 16),(R (R Z5345 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2515 113),(R (R Z6202 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z7138,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R (R Z7374 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R (R Z4939 u20 20) u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5543 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z6498,Z2764,Z2764⟩⟩,⟨⟨Z310,Z4104,(R Z7648 u88 88),Z310⟩,⟨Z1343,(R Z5031 u103 103),Z1343,Z1343⟩,⟨Z2188,(R Z5719 u107 107),Z2188,Z2188⟩,⟨Z2965,Z6648,Z2965,Z2965⟩⟩,⟨⟨Z519,(R Z4438 u103 103),Z7764,Z519⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5263 u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2335 45),Z6048,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3305,Z6897,Z3305,Z3305⟩⟩,⟨⟨(R u16 Z787 16),(R Z4775 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5368 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6270,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3550,Z7177,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7251,(R u65 Z20 65)⟩,⟨Z929,Z4808,Z929,Z929⟩,⟨Z1765,(R (R Z5399 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6376,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z174,Z3859,Z7528,Z174⟩,⟨Z1192,Z4967,Z1192,Z1192⟩,⟨(R Z1976 u104 104),Z5593,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2796 63),Z6544,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z359,(R (R Z4231 u79 79) u107 107),(R Z7676 u88 88),Z359⟩,⟨Z1374,(R (R (R (R Z5202 u20 20) u79 79) u84 84) u107 107),Z1374,Z1374⟩,⟨Z2247,Z5772,Z2247,Z2247⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z6723 u40 40) u104 104),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4536,(R (R Z7800 u40 40) u104 104),Z568⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5296 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2397 45),Z6114,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3359,(R (R Z7013 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,Z7283,(R u1 Z37 1)⟩,⟨(R Z986 u84 84),Z4852,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,(R Z5448 u107 107),Z1827,Z1827⟩,⟨Z2660,Z6414,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R (R Z7577 u64 64) u88 88),(R u65 Z226 65)⟩,⟨(R Z1222 u20 20),Z4986,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨Z2844,Z6580,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4273 u20 20) u84 84),(R (R Z7709 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1408,(R Z5226 u79 79),Z1408,Z1408⟩,⟨(R (R Z2291 u107 107) u124 124),Z5848,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6776,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z589,(R Z4652 u107 107),(R (R (R Z7816 u40 40) u64 64) u104 104),Z589⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5325 u20 20) u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2497 49),Z6158,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3455,(R Z7111 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,Z7349,(R u65 Z69 65)⟩,⟨Z1111,(R Z4924 u79 79),Z1111,Z1111⟩,⟨(R Z1865 u104 104),Z5522,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,(R Z6460 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z285,(R Z4055 u79 79),(R Z7632 u64 64),Z285⟩,⟨Z1315,Z5010,Z1315,Z1315⟩,⟨Z2173,(R (R Z5681 u103 103) u107 107),Z2173,Z2173⟩,⟨(R u113 Z2927 113),(R (R Z6614 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z499,Z4336,Z7739,Z499⟩,⟨Z1445,(R Z5247 u79 79),Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R (R Z6000 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3202,(R (R Z6856 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4740,(R Z7852 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5352 u20 20) u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6222,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,(R (R Z7150 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,Z7379,(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),(R (R Z4943 u20 20) u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,(R Z5551 u103 103),Z1943,Z1943⟩,⟨Z2772,Z6508,Z2772,Z2772⟩⟩,⟨⟨Z321,Z4116,(R Z7654 u88 88),Z321⟩,⟨Z1347,Z5038,Z1347,Z1347⟩,⟨Z2199,(R Z5725 u103 103),Z2199,Z2199⟩,⟨Z2990,Z6664,Z2990,Z2990⟩⟩,⟨⟨Z531,Z4455,(R (R Z7772 u40 40) u104 104),Z531⟩,⟨(R u93 Z1487 93),(R (R Z5271 u79 79) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6058,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6948,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4782 u79 79),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1734,(R (R (R Z5374 u20 20) u84 84) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6280,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3570,Z7186,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7259,(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R Z4818 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,(R (R Z5408 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6386,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,Z3868,(R (R Z7541 u40 40) u104 104),Z182⟩,⟨(R Z1197 u88 88),(R Z4971 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1998 u40 40),Z5606,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2807 63),Z6554,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4240 u79 79),(R Z7685 u88 88),(R u16 Z367 16)⟩,⟨Z1388,(R Z5209 u79 79),Z1388,Z1388⟩,⟨(R u60 Z2252 60),(R Z5792 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3054 60),(R (R Z6740 u40 40) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4555,(R (R Z7804 u40 40) u104 104),(R u16 Z572 16)⟩,⟨(R u29 Z1507 29),(R Z5305 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6126,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3375,Z7020,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R Z7291 u64 64),(R u1 Z41 1)⟩,⟨(R u29 Z1056 29),Z4871,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨(R Z2677 u84 84),Z6426,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z244,Z3976,(R (R Z7597 u40 40) u104 104),Z244⟩,⟨(R Z1227 u20 20),Z4992,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2152,Z5645,Z2152,Z2152⟩,⟨(R (R Z2864 u40 40) u64 64),Z6588,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4288 u20 20) u84 84),Z7714,Z455⟩,⟨Z1412,(R Z5231 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z5954,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,(R Z4679 u107 107),Z7820,Z599⟩,⟨(R u29 Z1567 29),(R (R (R Z5332 u20 20) u84 84) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6178,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R (R Z7120 u40 40) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7364,(R u1 Z89 1)⟩,⟨Z1120,(R Z4928 u79 79),Z1120,Z1120⟩,⟨(R Z1869 u104 104),Z5528,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2742,(R Z6470 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4060 u20 20) u84 84),(R Z7638 u88 88),(R Z294 u78 78)⟩,⟨Z1323,Z5017,Z1323,Z1323⟩,⟨Z2178,Z5689,Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R (R Z6622 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4350,(R (R Z7744 u40 40) u104 104),(R Z506 u78 78)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5252 u79 79) u107 107),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z6018,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,(R (R Z6860 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z729 16),(R Z4745 u107 107),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5358 u20 20) u84 84),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6238,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,Z7155,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,Z7389,(R u65 Z128 65)⟩,⟨Z1155,(R (R Z4947 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1949,(R (R Z5560 u103 103) u107 107),Z1949,Z1949⟩,⟨Z2776,Z6520,Z2776,Z2776⟩⟩,⟨⟨Z332,(R Z4198 u79 79),(R (R (R Z7661 u40 40) u88 88) u104 104),Z332⟩,⟨Z1353,(R Z5045 u107 107),Z1353,Z1353⟩,⟨Z2209,(R Z5730 u103 103),Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z6680,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z538,(R Z4492 u107 107),Z7776,Z538⟩,⟨(R u93 Z1491 93),(R (R Z5279 u79 79) u107 107),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R (R Z6072 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,(R (R (R Z6974 u40 40) u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z802 16),(R (R Z4787 u20 20) u84 84),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1749,(R (R Z5378 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u113 Z2556 113),Z6350,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3579,(R Z7231 u88 88),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37657 ok37657)
