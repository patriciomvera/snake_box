import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23955 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212853313564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 105558753935384) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 900825484228100160) (lf 128106595147973) (lf 128106595147973)) (lf 16175194349)) (node (node (lf 110512261111943) (lf 1008905279020490804) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 7896071240443822080028) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881943) (lf 9002749775282748817420) (lf 122610110881943) (lf 122610110881943)) (lf 3195139)) (node (node (lf 1140973581) (lf 7084252365015470014480) (lf 1140973581) (lf 1140973581)) (node (lf 65424767508519) (lf 7084324435803647606824) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338079) (lf 118758396592166) (lf 6510338079) (lf 6510338079)) (lf 3342661)) (node (node (lf 10330573028832560988168) (lf 756690501989793816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 1080958476085723180) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 130854232637496) (lf 7986798631) (lf 7986798631)) (lf 3506559))) (node (node (node (lf 1089541) (lf 864777994370547742) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 6198817663272125448220) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925323) (lf 131948912214092) (lf 1925323) (lf 1925323)) (lf 7852433461)) (node (node (lf 13624270987) (lf 105564055699520) (lf 13624270987) (lf 13624270987)) (node (lf 4362461201) (lf 756691603917439006) (lf 4362461201) (lf 4362461201)) (node (lf 53332287348809) (lf 91269397528596) (lf 53332287348809) (lf 53332287348809)) (lf 3522833)) (node (node (lf 12013723795) (lf 6420223621556246741008) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 1008898681950617640) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101321433) (lf 1605700) (lf 15101321433) (lf 15101321433)) (lf 3473749)) (node (node (lf 1288081174635470862) (lf 86865042718744) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559225) (lf 900815588623450158) (lf 12953559225) (lf 12953559225)) (node (lf 7047028777) (lf 135253084520516) (lf 7047028777) (lf 7047028777)) (lf 1008895936393117712))) (node (node (node (lf 11074183301) (lf 864783498371137576) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 8855193845887406506012) (lf 3154485291) (lf 3154485291)) (node (lf 130855441318030) (lf 108860778528776) (lf 130855441318030) (lf 130855441318030)) (lf 135805928259798)) (node (node (lf 6346382602072256233604) (lf 10939433036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835160998084624) (lf 783713202218582046) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 15034163414) (lf 134150351650836) (lf 15034163414) (lf 15034163414)) (lf 3522847)) (node (node (lf 85771907383428) (lf 783705503623921680) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532881064) (lf 8855446054063609479208) (lf 105565532881064) (lf 105565532881064)) (node (lf 1990851) (lf 2015350) (lf 1990851) (lf 1990851)) (lf 3490145)) (node (node (lf 1351717) (lf 864785690750451736) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 7896071253637961613364) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726091) (lf 135255500439656) (lf 15906726091) (lf 15906726091)) (lf 105564055535640))) (node (node (node (lf 13355786375) (lf 107214061092910) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 8560117987306438590472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 208914994790460)) (node (node (lf 87420906365063) (lf 774698303697911824) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 7379562407478526738462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810525) (lf 127553416003606) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 963857191810515078) (lf 1080943082922754064) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575901) (lf 94563100704812) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 9002839860469435924516) (lf 15638241477) (lf 15638241477)) (lf 3424633)) (node (node (lf 1368103) (lf 98959670804504) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 1080969471201902646) (lf 14430036103) (lf 14430036103)) (lf 130307833233580) (lf 131948912074776)))) (node (node (node (node (lf 1335429) (lf 1008895937198424092) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 963880277192015896) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 1080969471202000960) (lf 128106595147913) (lf 128106595147913)) (lf 7986913395)) (node (node (lf 110512261177481) (lf 109964249595958) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780147877691534) (lf 85767544733724) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 82472901722126) (lf 135804116066455) (lf 135804116066455)) (lf 3293443)) (node (node (lf 79724190736521) (lf 8264843985735028801552) (lf 79724190736521) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 6641611585233067819048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321431) (lf 134151559610406) (lf 15101321431) (lf 15101321431)) (lf 3342663)) (node (node (lf 1279072873654419468) (lf 85765531074584) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228309023) (lf 810743594062610478) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 9076770962947600744504) (lf 15638257863) (lf 15638257863)) (lf 702640711203520528))) (node (node (node (lf 1409392645) (lf 86866519416862) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 7084261378811794538524) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285601153092) (lf 76974940848136) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16443654324)) (node (node (lf 24740957921293) (lf 1008911880586788928) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020234769) (lf 6420241643651337650206) (lf 3020234769) (lf 3020234769)) (node (lf 5973401625) (lf 1212436) (lf 5973401625) (lf 5973401625)) (lf 3424537)) (node (node (lf 1220629) (lf 756683907336044560) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 8265006128515753967656) (lf 4362543157) (lf 4362543157)) (node (lf 1892581) (lf 1622086) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 122056462221454) (lf 86867055984664) (lf 122056462221454) (lf 122056462221454)) (node (lf 614467) (lf 963865983540953134) (lf 614467) (lf 614467)) (node (lf 128108608430249) (lf 130855172161606) (lf 128108608430249) (lf 128108608430249)) (lf 89620666875928))) (node (node (node (lf 1006706695) (lf 783720904101576748) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 7379472334386467536924) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 134149546344456) (lf 1728595) (lf 1728595)) (lf 7986913337)) (node (node (lf 774704907278172292) (lf 123151745384515) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 7084360459103108497438) (lf 12148170899) (lf 12148170899)) (node (lf 761939) (lf 90170020102166) (lf 761939) (lf 761939)) (lf 3309861)) (node (node (lf 1237015) (lf 783705505637187600) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 783720898263105580) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 135254426697816) (lf 7315726437) (lf 7315726437)) (lf 3195235)) (node (node (lf 88255274414891845003001860) (lf 963864884028997656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 8855337974269622157364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 8707908156658962727000) (lf 1941613) (lf 1941613)) (lf 5100560408))) (node (node (node (lf 11208417415) (lf 95668450983982) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 8264952078723155656732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (lf 7986864191)) (node (node (lf 10671497359) (lf 864770297587499024) (lf 10671497359) (lf 10671497359)) (node (lf 103916265447589) (lf 900806791993557022) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321693) (lf 101166076067876) (lf 6510321693) (lf 6510321693)) (lf 3391803)) (node (node (lf 13745439023113) (lf 8265006115321614434320) (lf 13745439023113) (lf 13745439023113)) (node (lf 499765) (lf 7379562415175108132908) (lf 499765) (lf 499765)) (node (lf 15906676901) (lf 118758396592166) (lf 15906676901) (lf 15906676901)) (lf 3219847)) (node (node (lf 96218610196615) (lf 98961684070424) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259987013) (lf 1080973869248479286) (lf 57729259987013) (lf 57729259987013)) (lf 13503521126143666995246) (lf 774708756574732316)))) (node (node (node (node (lf 1335431) (lf 756694358199435294) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 117653516156952) (lf 2751766537) (lf 2751766537)) (node (lf 128107668906121) (lf 8855446067257749012544) (lf 128107668906121) (lf 128107668906121)) (lf 16577880275)) (node (node (lf 900812293645844612) (lf 117653516083254) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664227982) (lf 1008892084881096732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076770979996205891734) (lf 129751902421006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795)) (node (node (lf 9731948684) (lf 6641539514444890226704) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407757334) (lf 8264925063722461151272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967038111) (lf 1507384) (lf 14967038111) (lf 14967038111)) (lf 3391821)) (node (node (lf 103364630315148) (lf 85767544340504) (lf 103364630315148) (lf 103364630315148)) (node (lf 516127) (lf 95662612332590) (lf 516127) (lf 516127)) (node (lf 16040911015) (lf 9076897063737167347768) (lf 16040911015) (lf 16040911015)) (lf 783715955024183312))) (node (node (node (lf 4630814725) (lf 963857187447791646) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 7895918118056491204636) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040681671) (lf 82472499068936) (lf 16040681671) (lf 16040681671)) (lf 974935)) (node (node (lf 42334217805837) (lf 109956263641155) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583670289) (lf 7379472335485979164702) (lf 7583670289) (lf 7583670289)) (node (lf 5973385289) (lf 134150351650836) (lf 5973385289) (lf 5973385289)) (lf 3440925)) (node (node (lf 46731190542357) (lf 774698304369164304) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 8855337967672552390696) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 130855172161606) (lf 1876131) (lf 1876131)) (lf 3440987)) (node (node (lf 303139) (lf 810740295393411096) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 8855401021365870575662) (lf 1663171) (lf 1663171)) (node (lf 132506789159081) (lf 127557845188696) (lf 132506789159081) (lf 132506789159081)) (lf 92369915805720))) (node (node (node (lf 1543626759) (lf 94568939356204) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 9002749773083725561864) (lf 14430134419) (lf 14430134419)) (lf 7852597337)) (node (node (lf 17043571204103) (lf 117660831105108) (lf 17043571204103) (lf 17043571204103)) (node (lf 1482805) (lf 8855247890182446678046) (lf 1482805) (lf 1482805)) (node (lf 1558297154291384394) (lf 118757322850326) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3326247)) (node (node (lf 47830836387863) (lf 8264952072126085890064) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 8855220876281263800364) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 135255768875116) (lf 7852630117) (lf 7852630117)) (lf 3309929)) (node (node (lf 99517145063557) (lf 95661135872024) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736542807803314182) (lf 1008905279020630068) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194605) (lf 8781713147352444665944) (lf 7584194605) (lf 7584194605)) (lf 5637693464))) (node (node (node (lf 1122313) (lf 1080959579020197934) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 85767007682588) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 135249057988616) (lf 52232641372183) (lf 52232641372183)) (lf 210014103650366)) (node (node (lf 11745222795) (lf 963849490866044944) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 86867056361502) (lf 134702591025301) (lf 134702591025301)) (node (lf 761933) (lf 118758262374436) (lf 761933) (lf 761933)) (lf 3408193)) (node (node (lf 48929945346057) (lf 8265042144118633463824) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 9003074085041038983332) (lf 8560262118987189125158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3441021)) (node (node (lf 1035923583082487970) (lf 105557411676184) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57729259986953) (lf 131948912148534) (lf 57729259986953) (lf 57729259986953)) (lf 16175194287) (lf 89620667088924)))) (node (node (node (node (lf 1597579) (lf 810737553727979550) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 123151745450008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258696) (lf 1008916274136907848) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 2007157)) (node (node (lf 9597722763) (lf 131952334995510) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 6420223629252828135454) (lf 7583686701) (lf 7583686701)) (node (lf 53332287348821) (lf 118756785979406) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 1543675923) (lf 711647911599128592) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 7896017203845363302440) (lf 3825655861) (lf 3825655861)) (node (lf 1585320401457348696) (lf 130854232637496) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342675)) (node (node (lf 990895282651824268) (lf 756691601501437976) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581121) (lf 1080959575597170734) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 127556503011396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 864780748316999696))) (node (node (node (lf 13221568645) (lf 774711505823563816) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 756690504405811228) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040648847) (lf 90169080578056) (lf 16040648847) (lf 16040648847)) (lf 7986667575)) (node (node (lf 86321394720901) (lf 963880277192015939) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583834129) (lf 6641611579735509680158) (lf 7583834129) (lf 7583834129)) (node (lf 53332287234073) (lf 108861583835156) (lf 53332287234073) (lf 53332287234073)) (lf 3359007)) (node (node (lf 83418980840614172431630340) (lf 774698306382430224) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703145) (lf 963862685006069800) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892515) (lf 1900648) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 1351843) (lf 963862685005709336) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 1008905279020384308) (lf 42336097181701) (lf 42336097181701)) (node (lf 1080992019110232232) (lf 135254426697816) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 98966985670680))) (node (node (node (lf 4765048839) (lf 1008900880973979692) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 7379481341585722294300) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 7969741112153366380552) (lf 48933972254741) (lf 48933972254741)) (lf 1693418338862694456)) (node (node (lf 9961448974183116652550) (lf 1008923970718318659) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 86867056181278) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 9076626829067826954262) (lf 1827027) (lf 1827027)) (lf 3244337)) (node (node (lf 84023517546404981246148614) (lf 79169937915920) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466222563498) (lf 7896017206044386557996) (lf 104466222563498) (lf 104466222563498)) (node (lf 7852564517) (lf 8560036937906308562980) (lf 7852564517) (lf 7852564517)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 95663149137944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 900825483422728246) (lf 15503794375) (lf 15503794375)) (lf 132507057823917) (lf 123151745048600))) (node (node (node (lf 79790579942186610048679940) (lf 98966985867316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 1080949679992520732) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038389123694614) (lf 1146892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1966272)) (node (node (lf 11745353871) (lf 6198808649475800924176) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 1008893184392724510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034196124) (lf 134151425392676) (lf 15034196124) (lf 15034196124)) (lf 3547567)) (node (node (lf 48932092846101) (lf 1008885487811330064) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058205) (lf 8265042159511796252716) (lf 12685058205) (lf 12685058205)) (node (lf 7986864231) (lf 9002902921859335503928) (lf 7986864231) (lf 7986864231)) (lf 3359103)) (node (node (lf 1384489) (lf 123151745204248) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 1008923970718318646) (lf 57730333745161) (lf 57730333745161)) (lf 7584211053) (lf 900809546141335580))))) (node (node (node (node (node (lf 1106053) (lf 89620667334684) (lf 1106053) (lf 1106053)) (node (lf 3825541159) (lf 963875879145439256) (lf 3825541159) (lf 3825541159)) (node (lf 110514274869385) (lf 8265042170506912530496) (lf 110514274869385) (lf 110514274869385)) (lf 16175194345)) (node (node (lf 92918464454789) (lf 1080962877555081268) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971407) (lf 900805692481929244) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 101164465455116) (lf 135804250415303) (lf 135804250415303)) (lf 3219847)) (node (node (lf 1140973577) (lf 7379400270195359711248) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508503) (lf 774711499985092648) (lf 65424767508503) (lf 65424767508503)) (node (lf 778327) (lf 127554489745446) (lf 778327) (lf 778327)) (lf 3162439)) (node (node (lf 10330573028832560971784) (lf 774704900767711256) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 963864884029325356) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 134152767569976) (lf 6912794663) (lf 6912794663)) (lf 3539327))) (node (node (node (lf 1409359877) (lf 900806791725080606) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 6346391615862070296604) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663115) (lf 1008923970718318676) (lf 1663115) (lf 1663115)) (lf 7852433461)) (node (node (lf 909820592747806859) (lf 105558753960000) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7583834159) (lf 756691604454309918) (lf 7583834159) (lf 7583834159)) (node (lf 6510288983) (lf 101165002326036) (lf 6510288983) (lf 6510288983)) (lf 3277077)) (node (node (lf 14161207443) (lf 756683905859649552) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 1080956277062287400) (lf 3825655849) (lf 3825655849)) (node (lf 15101305049) (lf 118760409858116) (lf 15101305049) (lf 15101305049)) (lf 3490133)) (node (node (lf 10551960982613777367054) (lf 864777994168942616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304824) (lf 8265042160611307880494) (lf 106115624304824) (lf 106115624304824)) (node (lf 108807456308923179341512744) (lf 118760544075846) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1008885487811190800))) (node (node (node (lf 13221666949) (lf 900827139132686376) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 6420241642551826022428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130856783528078) (lf 1114120) (lf 130856783528078) (lf 130856783528078)) (lf 16577773782)) (node (node (lf 702640716170477700) (lf 5637767235) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 7895990176750040891422) (lf 1466419) (lf 1466419)) (node (lf 14564376776) (lf 9002983966861419020308) (lf 14564376776) (lf 14564376776)) (lf 3178789)) (node (node (lf 98966516703378) (lf 7084333429808762830864) (lf 98966516703378) (lf 98966516703378)) (node (lf 516157) (lf 783720896786710572) (lf 516157) (lf 516157)) (node (lf 1990819) (lf 127557845188696) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 29140078370853) (lf 900814488306286616) (lf 29140078370853) (lf 29140078370853)) (node (lf 125357748953282) (lf 900818886621462580) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906726059) (lf 130857722298476) (lf 15906726059) (lf 15906726059)) (lf 105557613084696))) (node (node (node (lf 10134610055) (lf 864786796906020910) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 810733699934355484) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974708232082422267924) (lf 107761266884616) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 208914994659388)) (node (node (lf 96216999387271) (lf 783705503086870544) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 864777995511398430) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510321749) (lf 135249997512726) (lf 6510321749) (lf 6510321749)) (lf 3408183)) (node (node (lf 117658348609682) (lf 7379562399781945344016) (lf 117658348609682) (lf 117658348609682)) (node (lf 532541) (lf 963864884029079596) (lf 532541) (lf 532541)) (node (lf 15638241445) (lf 9076897052742051069988) (lf 15638241445) (lf 15638241445)) (lf 3449251)) (node (node (lf 30239724216359) (lf 864790088797028376) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 109956263641142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131957302001836) (lf 734173611149213724)))) (node (node (node (node (lf 1597573) (lf 1008892084880957468) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 1008916274136809496) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 963875879145603136) (lf 128107668906181) (lf 128107668906181)) (lf 16577896691)) (node (node (lf 756683911430455428) (lf 5100716067) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 963856087936237596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 101164599672846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 79724123619464) (lf 6198817656675055681552) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7084333443002902364200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 135251071254566) (lf 1843423) (lf 1843423)) (lf 3375433)) (node (node (lf 1279072875734867988) (lf 864776894657298456) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516151) (lf 810743596075876398) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 9003056044246666379320) (lf 15638257831) (lf 15638257831)) (lf 711647910458277904))) (node (node (node (lf 2483134469) (lf 107212987531294) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 7379409283991684235292) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052438445024641036) (lf 81372987424776) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16443539636)) (node (node (lf 42333143965709) (lf 1008911876090257472) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583670313) (lf 6641602572536254922782) (lf 7583670313) (lf 7583670313)) (node (lf 53332287332425) (lf 118757188632596) (lf 53332287332425) (lf 53332287332425)) (lf 3490073)) (node (node (lf 15944596496403) (lf 756683907872915472) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638497305) (lf 900812289551695912) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 118760544075846) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 122058542669974) (lf 963857187447488536) (lf 122058542669974) (lf 122058542669974)) (node (lf 680003) (lf 1008901980485746734) (lf 680003) (lf 680003)) (node (lf 132506789388489) (lf 134153707094086) (lf 132506789388489) (lf 132506789388489)) (lf 85766403489816))) (node (node (node (lf 1543577607) (lf 810742501865848876) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 774704902915325980) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 6125057697579801018376) (lf 5839167571) (lf 5839167571)) (lf 7986815065)) (node (node (lf 774704907479523460) (lf 131948912148547) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16308936883) (lf 7379508364282998194206) (lf 16308936883) (lf 16308936883)) (node (lf 778323) (lf 91269531746326) (lf 778323) (lf 778323)) (lf 3326245)) (node (node (lf 17044108140563) (lf 7379508356586416799760) (lf 17044108140563) (lf 17044108140563)) (node (lf 1414164371881738282) (lf 783720898799976492) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7852597349) (lf 129757942218856) (lf 7852597349) (lf 7852597349)) (lf 3309923)) (node (node (lf 99517413531813) (lf 1008900880973791256) (lf 99517413531813) (lf 99517413531813)) (node (lf 125357547602052) (lf 98961684267060) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742797) (lf 8781695132953935151192) (lf 7315742797) (lf 7315742797)) (lf 5100822552))) (node (node (node (lf 13355901063) (lf 95668451049518) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 8855247889082935050268) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254343) (lf 129751499767816) (lf 65426915254343) (lf 65426915254343)) (lf 210014640652382)) (node (node (lf 11745239183) (lf 900799095143333904) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447573) (lf 900806792530427934) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241820749) (lf 107763145932836) (lf 6241820749) (lf 6241820749)) (lf 3522875)) (node (node (lf 31337759301653) (lf 8855301925681393827856) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 864785691555921964) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 127554489745446) (lf 16443547845) (lf 16443547845)) (lf 3375485)) (node (node (lf 127005338443943) (lf 963869282075574296) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 5637767222) (lf 40136939708425) (lf 40136939708425)) (lf 16175194347) (lf 783715955829489692)))) (node (node (node (node (lf 1597575) (lf 774708756708950046) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 123151745384472) (lf 7046766629) (lf 7046766629)) (node (lf 1044953874296258756) (lf 109956800544840) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16577880243)) (node (node (lf 900812294115631238) (lf 117660831105078) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3154485289) (lf 1080949679992766492) (lf 3154485289) (lf 3154485289)) (node (lf 9076798002144061472918) (lf 130851414065166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 9731948680) (lf 711647909585862672) (lf 9731948680) (lf 9731948680)) (node (lf 1515577) (lf 7084360464600666636328) (lf 1515577) (lf 1515577)) (node (lf 1826975) (lf 118759604551736) (lf 1826975) (lf 1826975)) (lf 3457357)) (node (node (lf 120956816359564) (lf 963856087935844376) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575599) (lf 95663149203502) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 108864805060676) (lf 16577781959) (lf 16577781959)) (lf 810737552788455440))) (node (node (node (lf 9463472261) (lf 963877533244899358) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 8264852999531353325596) (lf 128105521160329) (lf 128105521160329)) (node (lf 13624729743) (lf 6124994647185017716744) (lf 13624729743) (lf 13624729743)) (lf 974903)) (node (node (lf 86321394720907) (lf 109962102210632) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362412049) (lf 774706002963824670) (lf 4362412049) (lf 4362412049)) (node (lf 48933972287513) (lf 8707691946493453205524) (lf 48933972287513) (lf 48933972287513)) (lf 3473693)) (node (node (lf 46732801155093) (lf 7084324422609508073488) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 92364614500392) (lf 4362543145) (lf 4362543145)) (node (lf 1925351) (lf 134153707094086) (lf 1925351) (lf 1925351)) (lf 3473755)) (node (node (lf 319523) (lf 92362600939544) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 864790088797044788) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461640) (lf 129756868477016) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 94568939094040))) (node (node (node (lf 2617368583) (lf 94568939421740) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 8855211860285916020764) (lf 3020201997) (lf 3020201997)) (node (lf 16309182611) (lf 6789149491433807593480) (lf 16309182611) (lf 16309182611)) (lf 7852597305)) (node (node (lf 25840603766799) (lf 123151745450051) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 864777994169139230) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 9076536757075279380502) (lf 1827037) (lf 1827037)) (lf 3244331)) (node (node (lf 47832447000599) (lf 8855247882485865283600) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 134156391448686) (lf 7315693637) (lf 7315693637)) (lf 3342697)) (node (node (lf 125906229469349) (lf 864786790262095896) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1080962874132299828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 9076897081329353392216) (lf 62129722466349) (lf 62129722466349)) (lf 13086916632))) (node (node (node (lf 40133852209159) (lf 98966985687092) (lf 40133852209159) (lf 40133852209159)) (node (lf 3154468903) (lf 85767544553500) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 8560262102494514708488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1720439936224313406)) (node (node (lf 96217938911367) (lf 1008885487810838544) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 963857187447865374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241755165) (lf 127554355527716) (lf 6241755165) (lf 6241755165)) (lf 3440961)) (node (node (lf 48932092846103) (lf 79170474967056) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 8855301941074556616748) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 9076897053841562697766) (lf 7449944167) (lf 7449944167)) (lf 3473789)) (node (node (lf 8486285992611741450374) (lf 109955995058200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 117653516222518) (lf 57730333745221) (lf 57730333745221)) (lf 16040911023) (lf 85766403702812)))) (node (node (node (node (lf 1335443) (lf 89620801306654) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 131948912214040) (lf 3825541129) (lf 3825541129)) (node (lf 1044953874296242312) (lf 1080973869248577608) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 958579)) (node (node (lf 11476770955) (lf 900825483422752832) (lf 11476770955) (lf 11476770955)) (node (lf 4362461225) (lf 6641584558137745408030) (lf 4362461225) (lf 4362461225)) (node (lf 48934106603593) (lf 130851414065166) (lf 48934106603593) (lf 48934106603593)) (lf 3293449)) (node (node (lf 10134659219) (lf 8264852992934283558928) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 864783491727278120) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556818524) (lf 134152767569976) (lf 193520556818524) (lf 193520556818524)) (lf 3375445)) (node (node (lf 1302559) (lf 774706000279355416) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 7379562416274619760686) (lf 4362575929) (lf 4362575929)) (node (lf 1908841) (lf 129755526299716) (lf 1908841) (lf 1908841)) (lf 89619861962768))) (node (node (node (lf 10000375941) (lf 783718705078321192) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 756690504942682140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040845455) (lf 91268592222216) (lf 16040845455) (lf 16040845455)) (lf 135805928259798)) (node (node (lf 95117487743109) (lf 963880284506996808) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835161132335144) (lf 783713200205316126) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 6510288921) (lf 9076689878363098628116) (lf 6510288921) (lf 6510288921)) (lf 3408159)) (node (node (lf 99516339626131) (lf 8264916043329066860560) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 1008898681950863400) (lf 12886417588) (lf 12886417588)) (node (lf 1990891) (lf 1933420) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 1368227) (lf 1008898681950502936) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1080962874132054068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992018976014504) (lf 129757942218856) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 10939187224))) (node (node (node (lf 9597689991) (lf 1080958479508570156) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 7895990175650529263644) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 8560036922513145774088) (lf 64327135043605) (lf 64327135043605)) (lf 1693418338057388088)) (node (node (lf 87420906365067) (lf 702640708586242064) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593337380) (lf 963857187447685150) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827019) (lf 107762206408726) (lf 1827019) (lf 1827019)) (lf 3326259)) (node (node (lf 118208171532435) (lf 79170474786832) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 8855247897879028072492) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 8781397866791225835556) (lf 6778560549) (lf 6778560549)) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 963865983540641816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 105558753935414) (lf 13490512007) (lf 13490512007)) (lf 131957302051044) (lf 123156241842200))) (node (node (node (lf 79791760605864921497911300) (lf 98966985932852) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468943) (lf 7379562406379015110684) (lf 7449468943) (lf 7449468943)) (node (lf 119311441748167) (lf 118756651761676) (lf 119311441748167) (lf 119311441748167)) (lf 1835200)) (node (node (lf 6420178585566483398790) (lf 6420169578360718196752) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 1080950779504394270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 101166210285606) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 48932092846089) (lf 1080943082922999824) (lf 48932092846089) (lf 48932092846089)) (node (lf 12684992669) (lf 8855337969871575646252) (lf 12684992669) (lf 12684992669)) (node (lf 7449927751) (lf 118759604551736) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 2751782949) (lf 131948911968280) (lf 2751782949) (lf 2751782949)) (node (lf 12101532535098123534404) (lf 1080981565829988406) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 7584211049) (lf 900805692213452828))))) (node (node (node (node (node (lf 1138821) (lf 85767544659996) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 1008911876090232856) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906183) (lf 105558754033728) (lf 128107668906183) (lf 128107668906183)) (lf 16175177961)) (node (node (lf 110510650499205) (lf 105564055535670) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105872015) (lf 900805693018800156) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441649815) (lf 129751768203276) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 1140957193) (lf 702640711807500304) (lf 1140957193) (lf 1140957193)) (node (lf 65424633258007) (lf 8264916056523206393896) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054815) (lf 129753513033766) (lf 6376054815) (lf 6376054815)) (lf 3211591)) (node (node (lf 1286173) (lf 783712100156669976) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 1080958476085788716) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 8560262128882793775160) (lf 16040927463) (lf 16040927463)) (lf 89619861536784))) (node (node (node (lf 2483101701) (lf 900827138461597726) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 6641539521041959993372) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 1080981565829988436) (lf 59928551710733) (lf 59928551710733)) (lf 16443654372)) (node (node (lf 1155085) (lf 963875884313002048) (lf 1155085) (lf 1155085)) (node (lf 7583686673) (lf 7895963155152276619294) (lf 7583686673) (lf 7583686673)) (node (lf 53332287348761) (lf 107762072190996) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)) (node (node (lf 14161436819) (lf 7084306408210998558736) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 7379562412976084877352) (lf 3825655833) (lf 3825655833)) (node (lf 123709958095064) (lf 127556503011396) (lf 123709958095064) (lf 123709958095064)) (lf 3359063)) (node (node (lf 105014031999119) (lf 900806791724777496) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 963865983540887598) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 127556637229126) (lf 132506789404873) (lf 132506789404873)) (lf 1080953530431176720))) (node (node (node (lf 13221798021) (lf 963862690173468712) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 774704901438930972) (lf 11745468587) (lf 11745468587)) (node (lf 130856783495310) (lf 118756383326216) (lf 130856783495310) (lf 130856783495310)) (lf 7986913385)) (node (node (lf 774698310208405636) (lf 13086916684) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 8264925058224903012382) (lf 3691421747) (lf 3691421747)) (node (lf 15034163400) (lf 9003056024455457079316) (lf 15034163400) (lf 15034163400)) (lf 3195173)) (node (node (lf 98966046916740) (lf 7379481334988652527632) (lf 98966046916740) (lf 98966046916740)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 8929278100447367282850) (lf 130856380121176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297)) (node (node (lf 88255274414894044227608610) (lf 94563100622872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 109964384813188) (lf 900818887158333492) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040943787) (lf 134156257230956) (lf 16040943787) (lf 16040943787)) (lf 109955995164696))) (node (node (node (lf 11208351879) (lf 864786790463569966) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 810733700471226396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726246480931749908) (lf 108860778528776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 208914457788476)) (node (node (lf 9731956871) (lf 810727101253746704) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 7896071241543333707806) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321741) (lf 9076897045045469675542) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 117657878806662) (lf 864770298393133072) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094074925) (lf 1008900880973873196) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 8560118003799113007142) (lf 16443613413) (lf 16443613413)) (lf 3539321)) (node (node (lf 88859811084653856798556166) (lf 900818886352863256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 109956800512054) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 711654507528044572)))) (node (node (node (node (lf 1138823) (lf 1080949679992627228) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1080973869248479256) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 1008911876090396736) (lf 119310502109321) (lf 119310502109321)) (lf 16443662547)) (node (node (lf 900799099506311300) (lf 10939433014) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 1080949679992700956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191327264458147414166) (lf 1163278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479)) (node (node (lf 79724123619464) (lf 6346391609265000529936) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 7379481348182792060968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101321375) (lf 107764488110136) (lf 15101321375) (lf 15101321375)) (lf 3408201)) (node (node (lf 1279072875734867980) (lf 900805692213133336) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4228243487) (lf 864786790262161454) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 9076843020541638803512) (lf 16577847527) (lf 16577847527)) (lf 756694357259911184))) (node (node (node (lf 2483200005) (lf 89620801552414) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 711654508132024348) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153036) (lf 81372987424776) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2023543)) (node (node (lf 42334217707533) (lf 1008913531800387648) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362444817) (lf 774706000950558750) (lf 4362444817) (lf 4362444817)) (node (lf 6510288981) (lf 127553281785876) (lf 6510288981) (lf 6510288981)) (lf 3375389)) (node (node (lf 29138736029715) (lf 6420241635954756255760) (lf 29138736029715) (lf 29138736029715)) (node (lf 3825639465) (lf 900812290088566824) (lf 3825639465) (lf 3825639465)) (node (lf 1990885) (lf 127556637229126) (lf 1990885) (lf 1990885)) (lf 3359067)) (node (node (lf 122058542669966) (lf 1008893184392282136) (lf 122058542669966) (lf 122058542669966)) (node (lf 1614019) (lf 1080959575597416494) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 135253218738246) (lf 132506789388457) (lf 132506789388457)) (lf 89620801110040))) (node (node (node (lf 2617319431) (lf 94568939175980) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 774704903452196892) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 6789140484234552836104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7986815033)) (node (node (lf 1171471) (lf 117653516222499) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 810734799982854174) (lf 16308920467) (lf 16308920467)) (node (lf 778315) (lf 101165136543766) (lf 778315) (lf 778315)) (lf 3162407)) (node (node (lf 17044108140551) (lf 810727102864588816) (lf 17044108140551) (lf 17044108140551)) (node (lf 1564861) (lf 7895990184446622285868) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 134155988795496) (lf 7047258181) (lf 7047258181)) (lf 3178857)) (node (node (lf 95119098552453) (lf 1080958476085461016) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504451858498) (lf 1080962874132234292) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315742765) (lf 9003056061838852423768) (lf 7315742765) (lf 7315742765)) (lf 13086851096))) (node (node (node (lf 13356032135) (lf 1008901984982138926) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 864776894657511452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 130851011411976) (lf 48934106488855) (lf 48934106488855)) (lf 210014640652350)) (node (node (lf 96217938911371) (lf 79169937670160) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 8265042151815214858270) (lf 101716973625493) (lf 101716973625493)) (node (lf 761941) (lf 108862657576996) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 48929945346069) (lf 900799095412162576) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 864785692092792876) (lf 499757) (lf 499757)) (node (lf 16443547813) (lf 130853024677926) (lf 16443547813) (lf 16443547813)) (lf 3391869)) (node (node (lf 127005338427527) (lf 1008905279020367896) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 117653516156982) (lf 57730333745223) (lf 57730333745223)) (lf 16175194343) (lf 783712101566103580)))) (node (node (node (node (lf 1204363) (lf 783715955963707422) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 131948912148504) (lf 31338833158153) (lf 31338833158153)) (node (lf 972888033719779464) (lf 1008916274136842312) (lf 972888033719779464) (lf 972888033719779464)) (lf 16309182643)) (node (node (lf 900812294115631236) (lf 123151745310774) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362461229) (lf 8855401011470265925660) (lf 4362461229) (lf 4362461229)) (node (lf 9076798001593970114710) (lf 135249460641806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 9731932296) (lf 7379409277394614468624) (lf 9731932296) (lf 9731932296)) (node (lf 35737953558581) (lf 7379508369780556333096) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 127555697705016) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 120958896808084) (lf 1008892084880637976) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953575583) (lf 963865983540707374) (lf 12953575583) (lf 12953575583)) (node (lf 16577781927) (lf 9076689904751377694788) (lf 16577781927) (lf 16577781927)) (lf 89619861782544))) (node (node (node (lf 10000343173) (lf 1008893184392585246) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 8855148809891132719132) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040681615) (lf 7305586267904576503816) (lf 16040681615) (lf 16040681615)) (lf 7986798647)) (node (node (lf 95117487743115) (lf 109956800512067) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834153) (lf 7895981169550786134046) (lf 7583834153) (lf 7583834153)) (node (lf 5973385241) (lf 9002839851673342902292) (lf 5973385241) (lf 5973385241)) (lf 3490077)) (node (node (lf 46731190509573) (lf 7379472327789397770256) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543129) (lf 963862685006004264) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 135253218738246) (lf 1990887) (lf 1990887)) (lf 3490139)) (node (node (lf 352291) (lf 864783491727163416) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 98961147215924) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 130856380121176) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 95660598911000))) (node (node (node (lf 2617434119) (lf 94563637682220) (lf 2617434119) (lf 2617434119)) (node (lf 7315234853) (lf 6641611578635998052380) (lf 7315234853) (lf 7315234853)) (node (lf 1089988771729391762) (lf 7305658325498614562824) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7852466233)) (node (node (lf 25840603750411) (lf 123158389325908) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 900806791724974110) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 7305658333195195957270) (lf 1810643) (lf 1810643)) (lf 3178801)) (node (node (lf 30238650327059) (lf 864770297587744784) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 7379508371979579588652) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 135256305746036) (lf 7315693605) (lf 7315693605)) (lf 3211631)) (node (node (lf 99517413499013) (lf 900815587817930776) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 8855401024664405458996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315497005) (lf 9076897090125446414440) (lf 7315497005) (lf 7315497005)) (lf 117653516083224))) (node (node (node (lf 22541666230281) (lf 864790095440904244) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468971) (lf 963856087936057372) (lf 7449468971) (lf 7449468971)) (node (lf 103366625961301253300994070) (lf 90169349013516) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16175079617)) (node (node (lf 10671480967) (lf 1080943082922508304) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 1080950779504328734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761885) (lf 129753378816036) (lf 761885) (lf 761885)) (lf 3506497)) (node (node (lf 31337759285257) (lf 1008885487811264528) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559197) (lf 900814488574951468) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 107764488110136) (lf 7047274567) (lf 7047274567)) (lf 3506557)) (node (node (lf 1035920284480454790) (lf 5100716056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933166948361) (lf 123151745450038) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317913796782) (lf 864780749122306076)))) (node (node (node (node (lf 1597587) (lf 86865915330590) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 1008923970718318616) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 8855446071655795523656) (lf 1663051) (lf 1663051)) (lf 958549)) (node (node (lf 13624254603) (lf 900827140743299136) (lf 13624254603) (lf 13624254603)) (node (lf 3154452497) (lf 756691602441043998) (lf 3154452497) (lf 3154452497)) (node (lf 5973401685) (lf 82473304375316) (lf 5973401685) (lf 5973401685)) (lf 3326217)) (node (node (lf 12013707411) (lf 8855148803294062952464) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 92364077449256) (lf 35737953558553) (lf 35737953558553)) (node (lf 193520556818520) (lf 135252279214136) (lf 193520556818520) (lf 193520556818520)) (lf 3391829)) (node (node (lf 1288063580368977934) (lf 783713199668314136) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 8265006131814288850990) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7584161865) (lf 130855037943876) (lf 7584161865) (lf 7584161865)) (lf 79170474893328))) (node (node (node (lf 11074117765) (lf 810740302842593320) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 7895963154052764991516) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130856783528134) (lf 101164197019656) (lf 130856783528134) (lf 130856783528134)) (lf 16577872102)) (node (node (lf 95118293082253) (lf 1008916274136809507) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124825265393434640) (lf 7084333437505344225310) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5973286937) (lf 127553281785876) (lf 5973286937) (lf 5973286937)) (lf 3440927)) (node (node (lf 99516339626117) (lf 8855211853688846254096) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416614568) (lf 1080956277062533160) (lf 12416614568) (lf 12416614568)) (node (lf 1925315) (lf 1949806) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 1400995) (lf 783720896249823256) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 864790089602433076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 130857453863016) (lf 7449976939) (lf 7449976939)) (lf 4496736280))) (node (node (node (lf 10134560903) (lf 810743601377476654) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 8264925057125391384604) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 9002758780282980319240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693417238545760312)) (node (node (lf 96216999387275) (lf 711647907975200784) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 1008893184392478750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 108861718052886) (lf 1728715) (lf 1728715)) (lf 3391797)) (node (node (lf 118208171532423) (lf 963849490866290704) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 864785690750533676) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 9002758795676143108132) (lf 15906709733) (lf 15906709733)) (lf 3375481)) (node (node (lf 8412526037914533249156) (lf 1008901980485435416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 963875879145439286) (lf 127008023060679) (lf 127008023060679)) (lf 1080994218402152620) (lf 123151745310744))) (node (node (node (lf 92918464454791) (lf 98961684193332) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049810471) (lf 864776895462899740) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748119) (lf 129751768203276) (lf 119311441748119) (lf 119311441748119)) (lf 16107962560)) (node (node (lf 1187857) (lf 6641530507245635469328) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 8855401012569777553438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510338135) (lf 108862791794726) (lf 6510338135) (lf 6510338135)) (lf 3195205)) (node (node (lf 10330428896601853558792) (lf 8855446040869469945872) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 94563637755948) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 127555697705016) (lf 7449927719) (lf 7449927719)) (lf 3408255)) (node (node (lf 31338833174565) (lf 900825483422728216) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460469257547055112) (lf 1080987063388209206) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7584194665) (lf 900827138327379996))))) (node (node (node (node (node (lf 1204357) (lf 963856087936163868) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 109956800512024) (lf 7046766631) (lf 7046766631)) (node (lf 119310502125705) (lf 963875879145537600) (lf 119310502125705) (lf 119310502125705)) (lf 132507124990184)) (node (node (lf 110512261111941) (lf 105557613084726) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384938639) (lf 8265042150715703230492) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415255) (lf 130851279847436) (lf 135804250415255) (lf 135804250415255)) (lf 3260675)) (node (node (lf 1224988445433233416) (lf 702640712344371216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633159703) (lf 8855211866882985787432) (lf 65424633159703) (lf 65424633159703)) (node (lf 778271) (lf 130853024677926) (lf 778271) (lf 778271)) (lf 3293511)) (node (node (lf 1279055281468375052) (lf 810733698323546136) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4228309039) (lf 8855401020266358947884) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 9002983986652628320312) (lf 16577798375) (lf 16577798375)) (lf 79169333690384))) (node (node (node (lf 4630585349) (lf 89620801486878) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 711654506655629340) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 1080987063388209236) (lf 59928551661581) (lf 59928551661581)) (lf 134706416615604)) (node (node (lf 42333143932939) (lf 963875879145463872) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362444841) (lf 8264898036627138740254) (lf 4362444841) (lf 4362444841)) (node (lf 5973401673) (lf 108861583835156) (lf 5973401673) (lf 5973401673)) (lf 3408153)) (node (node (lf 945853788350218387) (lf 7379454313390888255504) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953542169) (lf 864783492532666408) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 134153572876356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408215)) (node (node (lf 104464276177038) (lf 86866519113752) (lf 104464276177038) (lf 104464276177038)) (node (lf 581699) (lf 1080959575597350958) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 129755660517446) (lf 132506789404841) (lf 132506789404841)) (lf 1080943082922860560))) (node (node (node (lf 7231862348606289805445) (lf 1008913530189774888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 7084324429206577840156) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770662473870) (lf 127552476479496) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986913369)) (node (node (lf 774704907479523466) (lf 117653516156995) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 92487031301390908245950482) (lf 8855220868584682405918) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778333) (lf 9003074038853966594068) (lf 778333) (lf 778333)) (lf 3227941)) (node (node (lf 98966516703364) (lf 783705505100316688) (lf 98966516703364) (lf 98966516703364)) (node (lf 516147) (lf 7379481350381815316524) (lf 516147) (lf 516147)) (node (lf 1876069) (lf 134154915053656) (lf 1876069) (lf 1876069)) (lf 3162467)) (node (node (lf 88255274378863047984037892) (lf 94563637493784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 8265042163909842763828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071986469458493610) (lf 134156391448686) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 109964249595928))) (node (node (node (lf 13355835527) (lf 878307492130979886) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 7896017197248293535772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400518164) (lf 118756383326216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1711431637323710524)) (node (node (lf 96217938927759) (lf 79168461275152) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025331) (lf 8265006123018195828766) (lf 134702591025331) (lf 134702591025331)) (node (lf 794717) (lf 91270471270436) (lf 794717) (lf 794717)) (lf 3359035)) (node (node (lf 117658348609670) (lf 864770298930003984) (lf 117658348609670) (lf 117658348609670)) (node (lf 4094074909) (lf 1080958476085542956) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 107763280150566) (lf 15906676933) (lf 15906676933)) (lf 3187075)) (node (node (lf 88859811120682653817520134) (lf 98961147199512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 1008916274136809526) (lf 48933166964805) (lf 48933166964805)) (lf 7584210991) (lf 756694358065217564)))) (node (node (node (node (lf 1204359) (lf 1080971123422527516) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 5637767192) (lf 3825541157) (lf 3825541157)) (node (lf 128106595131529) (lf 8855401031261475225664) (lf 128106595131529) (lf 128106595131529)) (lf 16443662515)) (node (node (lf 7379454313395251101828) (lf 5637693494) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260750) (lf 963856087936303132) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 118756785979406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251)) (node (node (lf 79724123619464) (lf 6420178585559972954128) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104703966975552176150) (lf 7895990182247599030312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827031) (lf 108863999754296) (lf 1827031) (lf 1827031)) (lf 3457353)) (node (node (lf 121506572181645) (lf 85767007469592) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 900815587817996334) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 9003074058645175894072) (lf 16040911047) (lf 16040911047)) (lf 774708755769425936))) (node (node (node (lf 4630683653) (lf 86867056287774) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 711654508668895260) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939107644646129676) (lf 9002677715489687502856) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 974951)) (node (node (lf 42333143932933) (lf 1080969474624847936) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583834157) (lf 7084324430306089467934) (lf 7583834157) (lf 7583834157)) (node (lf 53332287332377) (lf 130851816718356) (lf 53332287332377) (lf 53332287332377)) (lf 3391773)) (node (node (lf 29139004497941) (lf 6641602564839673528336) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 8265042157312772997160) (lf 3825639449) (lf 3825639449)) (node (lf 1876163) (lf 129755660517446) (lf 1876163) (lf 1876163)) (lf 3391835)) (node (node (lf 999903581552427150) (lf 1080950779503951896) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 9002983994349209714758) (lf 128108474212521) (lf 128108474212521)) (lf 107212987154456))) (node (node (node (lf 4764803079) (lf 864785697394393132) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 8560027915313891016712) (lf 16309215443) (lf 16309215443)) (lf 7986683961)) (node (node (lf 17043571204107) (lf 117653516222531) (lf 17043571204107) (lf 17043571204107)) (node (lf 1089970077883973778) (lf 8264952079822667284510) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 680011) (lf 1228822) (lf 680011) (lf 680011)) (lf 3309863)) (node (node (lf 30238650343447) (lf 810727103401459728) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 8264925065921484406828) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 134156257230956) (lf 7047258149) (lf 7047258149)) (lf 3228009)) (node (node (lf 125905692598437) (lf 810743593928343576) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664485213765386246) (lf 963869282075836468) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584194637) (lf 9076843038133824847960) (lf 7584194637) (lf 7584194637)) (lf 10939432984))) (node (node (node (lf 7305658333200028598407) (lf 1008913530592428078) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 900805692213346332) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 47834326425623) (lf 134149546344456) (lf 47834326425623) (lf 47834326425623)) (lf 210014640521278)) (node (node (lf 10671480971) (lf 79170474541072) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025317) (lf 8855337962174994251806) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241820701) (lf 1343524) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 31337759301641) (lf 900799095949033488) (lf 31337759301641) (lf 31337759301641)) (node (lf 499741) (lf 7896071249239915102252) (lf 499741) (lf 499741)) (node (lf 15369543845) (lf 134151559610406) (lf 15369543845) (lf 15369543845)) (lf 3416479)) (node (node (lf 783718705347707014) (lf 1080962874132037656) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933166964745) (lf 123151745384502) (lf 48933166964745) (lf 48933166964745)) (lf 132507192058031) (lf 810737553593761820)))) (node (node (node (node (lf 1335435) (lf 878297595452440606) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 117653516222488) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044945627757707400) (lf 963880277192114248) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1108019665060905138)) (node (node (lf 1006739467) (lf 123158389325878) (lf 1006739467) (lf 1006739467)) (node (lf 3154485265) (lf 6346436652957855711262) (lf 3154485265) (lf 3154485265)) (node (lf 1777753) (lf 107761669537806) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 1204243) (lf 711647911062257680) (lf 1204243) (lf 1204243)) (node (lf 31339772813337) (lf 810740297540993064) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457348696) (lf 129754720993336) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227987)) (node (node (lf 120958896808076) (lf 1080949679992307736) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819226783) (lf 1008901980485500974) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 118760409858116) (lf 15503777959) (lf 15503777959)) (lf 79169333936144))) (node (node (node (lf 11074084997) (lf 1080950779504255006) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 6641584557038233780252) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966907023) (lf 82472499068936) (lf 14966907023) (lf 14966907023)) (lf 7986667575)) (node (node (lf 95118293049483) (lf 109964249694280) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583637521) (lf 8264916051025648255006) (lf 7583637521) (lf 7583637521)) (node (lf 6510288969) (lf 107762072190996) (lf 6510288969) (lf 6510288969)) (lf 3522845)) (node (node (lf 46732801187861) (lf 774698305845559312) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 1008898681950797864) (lf 3825541145) (lf 3825541145)) (node (lf 1892547) (lf 1769560) (lf 1892547) (lf 1892547)) (lf 3539291)) (node (node (lf 417827) (lf 900812289282998296) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 98961684086836) (lf 46734412161093) (lf 46734412161093)) (node (lf 1049465172316979368) (lf 134154915053656) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 95668450738200))) (node (node (node (lf 4764917767) (lf 1008900885470511148) (lf 4764917767) (lf 4764917767)) (node (lf 7315234829) (lf 783712100693688348) (lf 7315234829) (lf 7315234829)) (node (lf 64327403610181) (lf 91268592222216) (lf 64327403610181) (lf 64327403610181)) (lf 7047159865)) (node (node (lf 25840603750407) (lf 131948912214083) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864357) (lf 86866519310366) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 9076545764274534137878) (lf 1810635) (lf 1810635)) (lf 3211569)) (node (node (lf 47832447049751) (lf 900799095143579664) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 810742496027377708) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 6789149506826970382372) (lf 7852564549) (lf 7852564549)) (lf 3285391)) (node (node (lf 125906229502117) (lf 95662612267032) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 8855446060660679245876) (lf 14430052551) (lf 14430052551)) (node (lf 132507057873069) (lf 9076897093423981297774) (lf 132507057873069) (lf 132507057873069)) (lf 117660831105048))) (node (node (node (lf 40133852274697) (lf 900818892459933748) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154436111) (lf 1008892084880850972) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215151126) (lf 91268860657676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1966304)) (node (node (lf 11745222791) (lf 5829873768000938803216) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 963857187447930910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101304989) (lf 130852890460196) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 48929945329673) (lf 1080943082922934288) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 900814489111822380) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 108863999754296) (lf 7047274535) (lf 7047274535)) (lf 3539325)) (node (node (lf 1035923583015338118) (lf 117653515976728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 131948912214070) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 864776894858919964)))) (node (node (node (node (lf 7158066364012550996100) (lf 864780749256523806) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 1080981565829988376) (lf 7046766601) (lf 7046766601)) (node (lf 5167996939) (lf 117653516222540) (lf 5167996939) (lf 5167996939)) (lf 958517)) (node (node (lf 11476787339) (lf 105564055633984) (lf 11476787339) (lf 11476787339)) (node (lf 7583686697) (lf 7084306415907579953182) (lf 7583686697) (lf 7583686697)) (node (lf 48934106603545) (lf 90169885884436) (lf 48934106603545) (lf 48934106603545)) (lf 3244303)) (node (node (lf 14161191059) (lf 6346436645261274316816) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 963862685005824040) (lf 4362543159) (lf 4362543159)) (node (lf 193520556802136) (lf 108864805060676) (lf 193520556802136) (lf 193520556802136)) (lf 3424597)) (node (node (lf 1288081174635470870) (lf 810734797835190296) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575609) (lf 900815588086579246) (lf 12953575609) (lf 12953575609)) (node (lf 7584161833) (lf 134153572876356) (lf 7584161833) (lf 7584161833)) (lf 107212048072720))) (node (node (node (lf 13221601413) (lf 92369915920424) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8264898035527627112476) (lf 1400875) (lf 1400875)) (node (lf 122059348295822) (lf 107761266884616) (lf 122059348295822) (lf 122059348295822)) (lf 16577872086)) (node (node (lf 95118293049477) (lf 1080973869248479299) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161132302352) (lf 7379481342685233922078) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 123709622509769) (lf 129752305074196) (lf 123709622509769) (lf 123709622509769)) (lf 3490079)) (node (node (lf 810733704834072708) (lf 6641611572038928285712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12886417576) (lf 8265105207707556298792) (lf 12886417576) (lf 12886417576)) (node (lf 1925283) (lf 1998964) (lf 1925283) (lf 1925283)) (lf 3440993)) (node (node (lf 1466531) (lf 94561624227864) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 864790090139303988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 134155988795496) (lf 16040960235) (lf 16040960235)) (lf 105557411520536))) (node (node (node (lf 11208302727) (lf 95668450803758) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 810733698457960476) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762089264516544363790356) (lf 101164197019656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 208914994790492)) (node (node (lf 9731956875) (lf 756683904919994384) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025196665124454420) (lf 1080950779504148510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122060556353738) (lf 118757322850326) (lf 122060556353738) (lf 122060556353738)) (lf 3424565)) (node (node (lf 86871553228934) (lf 1008885487811084304) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362575917) (lf 900814488306368556) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 8560118002699601379364) (lf 16443580645) (lf 16443580645)) (lf 3408249)) (node (node (lf 8412526040113556504708) (lf 1080959575597105176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 1008911876090232886) (lf 15503909063) (lf 15503909063)) (lf 131957302050988) (lf 123158389325848))) (node (node (node (lf 110510650499207) (lf 1008905283517022260) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 864776895999770652) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 134149814779916) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 9346855575561) (lf 702640710331105296) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 6420241649148895789096) (lf 31339772698647) (lf 31339772698647)) (node (lf 794719) (lf 1359910) (lf 794719) (lf 794719)) (lf 3293509)) (node (node (lf 10330573028832560988180) (lf 711654505045000216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592311) (lf 963864884029259820) (lf 4362592311) (lf 4362592311)) (node (lf 7986798663) (lf 129754720993336) (lf 7986798663) (lf 7986798663)) (lf 3441023)) (node (node (lf 22542605918217) (lf 105558217064472) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 900825483691229248) (lf 119310502125765) (lf 119310502125765)) (lf 132507192107241) (lf 85767007789084))))))
set_option maxRecDepth 524288 in
private def p23955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b471f4e59875a3962784c63311fd09be06d801e84d309a41a8826e9e0f135c2214f058be2181a766c407075e120c7664eb586a60d3475a4f0389a63c0626b843e878f159c1e34eff844e07d602f81bb0b2207d277ec05f044e3942368c6ed0da11d363a685a29df716fc6ec4e6989fe39a277cc4dd09293bde0dd859503e139460dd8e509deb1214261471d8ede1c72769c11f09bd0ef61d283bc83cf06cc0f34ec980d23ab23b4c5651c791d560d98ed28e5311cc26887290ec61cc22b9c54d0ae617ec2d1469d8b7e176a328c69d0ca2168a035c06b1d911d2621b84de8bd30ebc035848907c511162f485270eaa1da43a444418882136c22242bf83660afa779c03501211b9e3bd86e7069510062c484009de30ddc17d43cf874e0f3a777c03501193b6e02c8edb1db938e60dd8e389db73b6c36846418b0e19021e4c3ad07911b5626e84db09150afe0f282bf0d9b1b5436643c7875a00fc1e342eb85d63bb617283589dd73a947574ec98b120ebc2028ec89daf3b5c38344018ac21002774c1bb03e9100620085b29dcf029408a4ee58926176a771c0eb02253b8612683588ecf10e408946fd8ece1bf276fc1b30b020c1c0f34edd8366160c0f34e618b16398276dc6ed0e123622235c3a70afe11ac1e94ed99c761c1276bc7390d9d3b562c68e17090314ec2fa447d890211f426f4ed384f20792249c53b0c49124624884d909253b4626283d709811a6e39c869a9d9f01740484ecd8b2601841f14ecb8abe16da34fc75b0d3d3b2624283e28eaf001c001815e82c3000c0b046a58eae1a9217ec2330822024a17cc2fd069e0be2763cde3033d3b1628783d709153b0e28485249c7301b471c4b5386c60db45a9416782ce328c0bb8d1282cf05d40bd8caa82c7059c00781628c5706e401e81d88c530cdc19989e28bc718ac29686288bbf178c29585de9d83111421e80a101f53afe2b781de9d7b02640604ebb869a3ae628681ac9d6f03bc00f4eb585f60cea0fbc39703ed387608d81608ea714a432bc52b0be9194637687528b7719442dd8dbe8ca3194470e8db68ca3195c3288d829d67182c70b4eb182360512757c09901f5190e04c80c48c7f18fc29a86429bfb37f426f4e5d875a3972756c1bb0b2a07da755c3931c853a9e2698ea69d53142c2928ea789ae10f21e5c3ad07953a9628981aa9d4713dc73a46eb8f060d2c37c86ea8dcb1d8c3724ea1875a15ac1e54e9f84ce09bc12380c29c830e5c7204e9d872617d274dc50d0a493a6604c80c29d2f06f4123801e9d2b0e4c1d1470381ca044a33fc67f0e060f426e9c0110a8936262c183d1874e0f421e1c3ad0785194e6e986530ca236226e9cd910cae374a749c3ad00720f2a6c2c6490c8e3612748c04302813a3e02d8e709d1b187c30e894e8d8b1b143b3c7690d311b663ad86d88e9b37b43a646d58ece1b523bcc7790ef61c6a745c24505113a2630f861d162d3a1e22e87710e3f1d8c38f4e85875a103401c83c89d0735043228d3e8c23151430884de9d0316142da460f8c1e18923b6c325066a2f62346c76d0d1a1cf428c47618ee21964347c68f0ec139fe273865e87770e941dd43cd874e0f3273ec7670e0533ce73e8d0303f633ca73ec213040e339a0e3c1b1038d39ee02e808c9cf312542614e7786d2198273ac50b0a4939ce30684de9ce3091404f80fa820331e40808c8c8197046c0a040c7818e00140654e6f8712053c0cf466b8c6219aa736c36d0baa1992735c7410e861bd20a3c4771c621af20a1c143000e051a04ac1b9006e15b4177822d03b9024e04a800301251a0e02183c48d03000434186809cd3146c733c6711ccb378439d46a98ec61aa2731c561078539860dd822903e9397e02181449cbb159c1e54e5b848a099272cc56f008a0f1a37fc7390dfd395e3b486c48c83182c3204e3388b2281a365c11d06b11a2e34586ca8d7338cc35c4e55839a007a349c6c10a361a4c3a24e459c8a1ae2729c5e5051d39462ca81f49c9f06ec0fb4e4d8242057a725c11b02bd392627b86b49c8f03e41474e458ef61cea721c245051d390628980f9035938fe0dd859703ed1a8e3ab86a29c7b182c3124e3b8ed21bf271cc59703e938de357873c9c6b37a439e47258e4a38ce3bd876a8e571d0c3954e318d1e1ca2717c375032d38b637f87390d9138ae1b98e0a9c530e141c78b9a9c4f187c1b486629c4b09141454e238b0e16ca6aac6331aa938862af86270a6a16ca70fc5290c7938763298d128b77345432a8d428b7316e429485ba85870b0c16d4e1b8d221dd270cc0a50b92382a70bc58d0c7938561c88ad49c2737843b54e119bd2381a707c3730745381e1b38e069c1b06f40df83589c1709141354e098c8e19146a146958d2a1b841864e0789ea187c3314e059bea0e72701c6f10d5f1dbc3574e01839637fe1bb826481e703cc0d64dfd824606aa36ec76f0db937ee1d883b309bd37e6122837706b137de27a818a9beb37a43784df3832e064c1bc81449be313d43314def8d8637b63b386cc8def1a4c37b47478cfe1d1c2934deb8236007a6f4c76f0ed9379e3778de58ef61ae26f1c7810d7f1d0c35f4de18ef61de26efc0a504d5377619c83710745376e1bb8266990f1de43bd86ee8d6b0dec0cb46918d221ad228fcc850bf2321a28ec51f098e14726ecc4210879) (q (ReplayFast.packedGroup 6 0x37941c890110342179406684469df3143c77c8446a04f0dac054818ca04b17843035023814a0334088429180fa044a146c29106aa0a32810c0eb0be20a3a736c4e50d1a39b280fc56303bd3ee63378f8d06523ee280ec63317b107862f281e107260a2a80dc4e71c4d40662288126a02f01940f750159c7211027f9cff30ee1404e2f390118722141c338500f8846028a7dac1291f69120629a8480a01b13c433246eb8c660b14375866ea01707a419e5009895a281a803c7611be1401632c8f8d0cdd068e3398de30345394e0668e52a0071dfc3b88f85098e1992800c5e70cd93ffe162831905b539de30f8e769ffb138c25685169ff712d432c4ff98baa13c43334ff789e239b27fac5f101d6110a23bc44b093a11da7f9c71f08c13f862118fe09fe317642eb85449f97140c7e54fef870a19ba7f6c7771f253fae39584769fd3072c16482f29fcf13fc7c247798896127431884610ef219ba7f1c0bb1fc53f962f386709fc702d400f4fe181be028a7efc1cb04693f7636d87749fb70b147ecc6231f813f5e2838f848ddb13b432c8f7f0cc510a637684289fab0b147e04fd383c20c2a7e0c3691f813f462c881f09f9f13dc0ca4fc986f63f227e6c5f105151d9637b87649f9718c43374fc989ee3dca7e3c4ad15093f163b58e269f8715a40ee4fc185ba1b7c7dfc7710cc53ef61b784f50b9219927ddc1cb05e93ee631086589f6f0f7c2a24fb58c320bda7d9c4d51ce93ec6032801e99ab14b466a4faf8c3a187c5e24fad9be218745034fab9f0a18743be8de91cfd3ea619286331f0a187425a8f8e9ef708b47bd4fa789da389a7d2c2f10bc53e0e1cb8f829f470e443378de303413e86097818a9f3f05445fd4f9d8efa37a47134f9b85f63e661ab82669f2f0e8c1aa82669f2b13b430e86629f2718746f84f919c26198a7c7c6591f1b1a3c3bf4f8b8e3e11727c4c4f71db53e1e31c866e9f0b0e2c319866e8e2f1c5c2144f7d9efa10aa7c1c0e71d713e062c581f09eff1a3c3b8417d9ee205f27bec7130d653dee01b80908e571cac3c046ed8dda1dd27bcc7711eef1a3c32e4f758ee61c4c2164f73817a065a7b8c6af0d4d3dbe2b38f6d84ca3dae12485da99ab14ec2ed41d98082076262ac4f71c5d30d627b81969867335461a805900ae30ca61accd518aa015461a4cd5809601340278cd49e03158c01b81da80f3102478040498092040c03c4f69807605126f5c0631bd53d9e2c181e488cb1ba438d84649ecb046c247428780ca0a1a7b1c51103553d863a885a29ebf00f408a4f1f88b63c7a797c0651e5d3d7601e81da9e9f01047a74f5b8a2206b27acc0691dd13d5e01f83c48057153c0154f558ade01141e545758aea0fc4012854f08fd3d4e12783588b8b1714127465182360bb40a2447f8ca201ea23dc47f08f6137a7a8c25906b11d5621687178e261c5a3a4c4330e9115f62be87549e9f08bc2b18f4d85da07727a5c55f0b650eee2ad83ba8b2f165c0f9402b8056094c0e34ecf882200dc1188ece9e93134c2474f4786ee382a7a2c563081216242db4f438ac6076a380c3931bb91a2e380868b03913d0622c83bc857f014c13b8577057d1a7e2c2869e9e7f00dc1344e2d8ab6071c71683bc9e7b15bc0ee4f3b86e60e8c79cc35504d53cde2b781da9e6b01740454f338a1e122a798ce5703911d062c1805904f21d02143c2871c3b1644727426f823609bc70e4f2f850e1cda04dc25d0b86026a796c5190da61cf2795c24d0a893ca626c84dd08853c9e29985da9e4b171404dc09b049d1cd61ca87349e4715742da48f18976128c4784f218066044278fc55707793c760a983d28d0b09dc0f240d98d0a036276dc37503290bfe17f8eda9e3702740614f198592049a34fc6030b65080e1018d5f040e355a342c69f0d093c5e76c83d29e2b136c2924f138a1a06a2788c03907893c0603087309b13144c0d44d8580ba05923bdc00702c91dbe2b083c88ec7128c25d8a088a9b15342d1475b8b1e0f8a3a0c7411b111d6626c84dd087d1d2e059801e8e8713dc0c947418e121b440f2421d8c0616e2101c21d0406356239cce750a163c1a39bc59103e51a8e35180008e6b144c0d647338b2e0f8a398c58907c51cbe73a850b1e011cb62ca863c8df319146c2466b8a0619aa0e2c1b1038907260d881c8877f0e941df43d3874e0f4a0f2c1b303c903ce1cb80f287ab0e9c1ea46c18df21b0235bc6f90d6d1a8637c86a08db71d0c36d47238e861d0238ac7430e451bb63a187148d571d0c35542c78dda0b1a344c7390d111c1e39c87068e271d64389470f8eb21c3a36fc7630dbd1b4e3b786d286971dbc1a547118ede1c42374c77b0dd11b863bd86e084871d6c12145278e96149a268c73709a11c6639884d08e2f1ccc26846e98e5a134236dc73509a11b4e39784d0889b1c6422646878e2e11321a5c6e906950b1e36d82c684871b4c12140018d0e0002342c68500011a2634480009e1f13dc74d4edd80b23b720fbc1bb03ed3afe0dc8ebe9b1301646c44683875a1a0a786c3931c1d398e1d68e62849f06f412741f3837607ca0f8c1bb03e1077e0dc81de83bb06e40ee41db8372076a0f7c1bb03dd0f161d683c487c70ebc1f142cf837e0b3a22ac3b308a907660dc81d89be30dbc6f84f0b80d239422f4c5930bd139860348e609c7f) (ReplayFast.packedGroup 6 0x2ca61bb83a316522e72608c37707462f7c1bb83a3173a456c0e58237046a03f4502832519f60a9413b82791822322c68c85ff0b62016c88a915d806602328adc37707462ca614e8b28a2b317946f0866ca227143c88951519df245427f6c36f1bee1adc7f65157800a03ea8aad1431589454e22a84dea2a32e5c5d78ac502af14141c88f8702ae3b1a8a7d14f04160824623514f9a06088461d514d871e3f2a85cc52d0b6905f61b7817d1bed2cde1b781852172386c59b514383c6450a89dc38d2275452e1928a04a29300cc13246738c5a19ca6f1c2450512389406685e51bc6417a83cc1d720f11a9e38e86a6a28f0e541d141f5851e07d4144514583de405c03481a6a2870c8c67d50f1816e43c28a0c3951bb93ab611e823700be3ab270ec05f1c3944fe01a82f8a27b0e6433d513b8bce42fc6f1cde3202144e635f87811fad44de3ab8f34a26b0914723509d8bb24272723c3971c8d44ce05f8264a263053c186512f9c020d5c179512d8a0e39ba895cef71fa238fc0f7901700d23be2894c00303dd449e3ac848ca24b3bdc71f81ef00d21242891c37f063a0e72890c6330cd9447e164811b05e544761ab82faa2370d8c3315119956e42fc5a74e478be2391a88bceb703594006319900084fb09f4336426d86ee09b41795115839609a2126c24d0b8d444e86a848ca2230f5c20a510f86c241c2886cb1101a62a9a3c1d0ab0f05442e1eb8440a20b44145b24b41837e436259bcb41201a2cda846c3852119394e8088e5320bd35d62138d74a213386c83751079bd21abc27a906f0cca02942e48f46a20b3f5c55b50bf8a0e42fa846c76b0eee42348555027969e409c52e4eb781ea3ada1a4c4f50cc909f61a4827d0615440e1c681a0a20337a433250ff807a190a87ec2c91bf143e627a836f21f2062a376c61d096a1bb287dcc8b202e33ea87cce1b1be143de7068544a1eb075474c50f39d5e000c32150f1817e007a877c62505e943b631282f6a1d704ec09e801ea1d3189417c50e7866a0c7c4fc50e5a07206aa871c407087d43861ab835105e9437e0d58dfd02c943761658616a1b70bd417b804103b51aae35586f48b8f10842e350d98592007a86bc3771bf238341658544981b409c35b87771f2630327fdc61d1ff5435626e843ca1a70a2c866828ea197065486581969e5738347958358a1a30a841568b4ea19f00f47a14e5180ca3942866c0651dd1432e01d80c4a193065c0ca803b0c85431e7388eaf1c01431604c8e00a1870b2c1ac50c1875a0ebc20950bf81a6068285ec26d05f542ee1ac8e0d0492151282bc3b120ad42c61bb90b0a1732cdc8388a3ea16f416c73750b580be07ba859c09f049d42c613390af85c60d62856c37f1c0942ae37b839ca1530e0c0d050a786ee072c83d82faa01b173c806502789ea409a136c35704d942962f585ed0a89428e1bc8194a143072c11e509f8a1e110a84ec37703ae426e1228266a1230f5c2484e3387ea38ca7d5c4ff1f550afe10382be9fcb0e3c7f242d98ab20b627ddc0e305213e861b38fa09e830ddc7dd4575843215d2716c0311c5900be0178f408ec712dc3b1468580a61a12343c3ab0d0d11361d5844c858f06dc1634243836a090a81ec36b207941d628390909f0f0e2c7c3506f86de41d21ddc03107753d9e02c8f669e3f00bc78f4ff986da3fe27b9c37b1ee5361e1ca8eb88ca7194c322864d0c96361a0efc56903bd3cde2b5906e9e03011479b473384623c02036c06d0e653afe0228ebea1330e446f28de10a0e42440cf862d0292123a81ec4f32079425e279839d1c0640f21e3ce59078e099284ac5070ed637946f081a1212709ec8085091872219ba7dac36f09ea1abc6f4818b1f6a37c2847c4ed02620dbc0c54f878a063e1a846c5071bca37840cf83030cdd41c62799070a11713fc28c50898bde15141658df88bdf07ac2f78e2489fb13f42748518828f051c0cf508786aa42161a682668273025c0148138a10714140a8819e9c2b0e2c70a50818a2641fe07481aca0fb1464732ce650cdd41ee1ab834f0396099a7d8c28b051e02647d8507986ee3e6417a507786c63e5283ac4f503190c461888442a0e71a4c0d0507181560632188ceaf00ce10f20efc03d04c2077a187c311068e0c3a0fbc1f7035541be02183caa0db00c42ad83bca0d7120c31f4ee58aca3b9216cc2d903911d363a681e48d17156c0188f1f05b21a2a6e9c0131ba538ce0bb8e32a0d341a4472813111f941a609b813311b5419e2b39065807e0f2a831c1330391418601e9060a0ab157482a50618ad209840ed494d925e02c44a6505f8a0e068282ec4f506de199282dcde70739165e0368596a0b309dc49046a38a0e3f5c6f18e6e82731a8c09c5057875e10f282ac6050b69414e4b68903016224d27d1c5071f4541462c582290b6937be6f7857ca09f159c1e1504d816224b2825c53b0bc115d602785748057084c015504983aa0992823c5330bc13b7676e86cf0e0e0f52822c935149202ac5ba46d79cae1b5a821c501205519fe1f2867ea08316c420b503f87060e7281ec0b1031940ee2748fa0a073056c0ae801ea06f13fc27486d2a06b1314248503384960a3a818c4ff1fce399428c502f89d2409c71b851a8d431a843a2502d87ba104a26dc4dd09b6123a815c1a11c8b391428c50299bc2))) (q (q (ReplayFast.packedGroup 6 0x1c007808a967f13d41b78b3f20dd45e601e803b05e52fe63198bf897572eac377516d896a05fa3bdcbdf0ef60312873c5b104793e3e3198f8ea0bf000c0a04bdf801a000c0624ae78a0e0e440cf4a5d8722417a0beca5d1c8205f24ddd0e717bd0eee1f283ba82fb26ec0be9181137605f4573514ba29612f425a8c18a29728642588a0aa1fb43f43b54ae7a2da45e415686a315cd26ee8be817d067226ea873d0e72295460e3ab8e7aa2fb45f433d4bdfa1ce2f7a8c0cb65055a2f7a8bfc39d1bce44b28beca5d22f70dc474a51278a1e449a8bcca05055a272a8bbc5e5019a0a3280ad015051945d635486bc937726ec154916ca2d345a43b551738f0619c28b8c1bd03760a2a8b7c45102bd076e179856d03b545b64e58ab70d462d928b4cde122d245ae2f29010a2d30e246f28de120be0c1406686e7047e0a3a182c38b0a0e41d4182819e987300ec01e82f88be717cc1474b71988e30ec1008c389623135c21190ca94bb05f45888a5c8b8b027c2e24b1196220ce45b85167896a308a8b2c60b1c3e189268ec6331a39451e3958472a22f144c6fd91169fd71af47dbc6a902fd3d76221844108423eda24fc5030c723e1c24f844b02a63faa553c56d1eba0bca52eca5d154e19ec1bc9146954f2a9c33d50d18ed63e527a9c6330dd92a9e52e837902fa0e8c1be8f53052e2a9a2b6c2f30ada0bda5cec62d09292dc68688b711739051e282849f028d458e17a856921b5458611b823d00be393a5b8c2a1052e2dc28afc7810d7e420a5d5cde120e929765d58a5d02fa0a5c5284bab975605f486850fb80c6057a813c33700ea060a13ec3871bc21b8413e86e6981b016c0454bab82fa2eac6068b7097570dc45d5914721f52eae0be90270d6e1ddc7c98baaa2ab0cd461e514f9bea37c288cc395035944160988feca1f705f41c782971ea7446435f878122092cfe35b8b3e814302842108f52842f314c625821718b5378e8a78d1521f6083461e4b4fa29e378c61e4b1196220a5c14e8b0496232c441548b4ea28b132c38e8460a27b1c4c38f842d099e1182701ce0307393dc67b88182a20f13bc88351399d5e000c74c510d89de0d84883c13103153ba602d805f051117ce2f98ee9051143f66f08fd6a1e318cc32c5001870e400259bc37705c62cda85cc3cb1eaa00fc1324ef786ee07548a44eeb801a07ba0f6c587217218f20bec17d03da0e4c89e8bdf072e2b9c3518a049d8f02dc0514df986de41c26fbc21b1bc7087c1028d6499933adc6c44b9786de37da0f6c67b02fa0e7c0f64aa7972e2b1435189dc83db19dc0be8aa71c7e0e541aa837701fa33240e582670c0a180411e81ed088133260be8aa7072a3bda553c17d06aa0ddc33b8aa70396099c3028236954f2a9c5cb829d16412a9e0be8395154d32267f885c78b8e1512553caa7221a0c8c6884aa7991230448aa41ed80b6431a0bec1ed227a43c40be85e515ce2a9c5ef417d83da44f45738bdf071605f4122828f019a44e482f41478896051a553c8ad029e2812456c3910a0e3b1c80841ed83da22b46f181bb02fa09141bb915b199214dc2c890fd1f620994176819083db43c445683391bc605f412280fd199216440f6858b1d562a9c06689bb1dd601d46fc4eeb9dd626b2664c17d115a0ce41228cc921a543c6720817c9bf3311c6fc821305c630e2553c37722a22a9a5fcc63117f13bae1c8905f0d761afc3c08baf1fae29da6f1c17d1c4a33262f8867699170e446f14baf86de441a553d049011522b6786817d915a05f433d8339216a07bc034914521e126ee55389bb0d462c820bec17d0cf52cfe3bb8666966f096c1ac417d915a0ce40be8baf167e2cdc6458b11172e2774562814f199607ec6644b3780ba322c5888b3713b92cfe5d7837706720b8c59f8c8b16222e5c4ee8ac500ea053c618835900b609640804b3f80ba2cfa5d7c377067203f47758baf22be09947388100a2bf03f48a890f199162c445cb89dd158a01d40a78c30975f0ce407e81d5175d3bae07e8757175f022c59fcc8b1dd52cde03a8c3b03f630e20bec17d10df144c423c1ab00c606b20bec8ad0672211c1bb80fd10de05f48ad8e0d06b23a5c09d8191166e091c8ad80fd06ee43c44238b3f20722c444ee8baf098201d42548c44a2b70ddc09e80bf03212cfe123903909820a744dd8b21167e18dc254863f1a9143c60459151006a064251fc2ed1ea206420becea5115a0ce41898149147e2c444ee8a5d00ea05f40988baa947f22b419c8313053a26ec5908a3f06de18cc8ad4eeb9622277403a8c4290df22b419c884706ee03f40df835705960b24171826704ca2cdc878886e966f3bac0d3486f908e2cdc0b2484790de0a744234b3786262cdc294853307be176c302860119e616644dd8a3f0c5a0dbc8adc6ed16752cde82a8ff119e62cdc51f51518066022a77bc5971fa23bdc0f7901700d2322c8a8512f80ba057a88fc5a70a8943167388eaf04d5322e14e8b21221a32265538c118c663e8a594c3d70a1e10f2456d13d1652072c608837707462e74456823d0b16393c0328069034e2b9c0698c8c915b0ddc1d18bdf1652072c6088b9d115222b407e805f140a322c57390c701a6053c644911f02bd322e75290c503960ddc88f8d850a22322c0d650c583960ddc01a8033225d322e81c8e972189) (ReplayFast.packedGroup 6 0x33428a84c10a1e2ca482b84230ed203e407a8395168202823b4c4ff09ce486a126c379042e483c7538643032d085e90785150006482c10b837703aa093420b8419007e0f04021826506ae39c417d8513087a137426086070ed2189424a85351eb244747bbccf311f1093610b81d506ee483c2cd860504d2099c01d803f06ae24b420a82f30c32125c18984e709fe14647bb873e842f14549078217082e10641e0902508422ca426042178a2a483c004800b07ca18142d285ab243209342a282cb0cf60dc41c9921f0816010c02282fb2186183471e82811d8a082410b521f8a2a483c30285a50b564864126920b09ce002c004854501f2033420a84970eae1304287844f092a031c316911d09fe41f47d1838b122548761b786ec985330a4635842718c5486e28c873b0e7a37943578a5d0b294866004800b000a144c21e8dd90a8a0b2c33d8371072a0282905cea7027a428a494c4ff20f92116422881102ae20fa48fc929123e24ac9058922963b40c458e521786f204f401f8190a09714b482552158a2a19ea47cc8f911be4414495521386f22d0417b82f5037243aa908c37900ce0ebc0c882e506b2383404f90eaa41f1454768920d87ae082469b520b8baa3eaa904c3912085481e1b1903e9d933b242455205988634e4694857519dd1656902890c83ef165476481f698c306e4630520591ee40f448b50bb8156288a857c1d1008d411e8238791052a1e3a823c2ad054221227e3d17901913e6e557903d14513916298853f0bc135fe2949046964b040c6214005800a000c07d4927924e2c94159829d17352c964b1829b1289249e4938b0d05422c926bac3772175357e6ba8d7e916712dc25688b29ab312dc7e34d458112044a678c4ad16ed31860dd8234953f368c6d883f118cd2a5e79b82f4925b0ddc7cd42e9806a0bea110c11520ca105210bcd451a0233c469581fb0e81085654b8a9e81ff323407f8c78841312ec10440ff81fe310a105c5011c8a067a104c4a31259080617490ae83ff26cc18f89b483fb07f410481ff0402086410b420983fa0884105821683ff31341068d5683fb08240ff81fd042a085a0ffcd6503fe3182104cd5f1ab2082462749b7897612dc4db52038ad6189285ec377007e010c85e511d98f20414621445587c614d422a50d98a8a45c46e949259d3e09a4133803b2239248649089249f870de461cce0d21b20d625a2c27b04ee341a478c8f107ae2c2e25684b712dd2c0625689731fee24e2492cb0b1f8624945804b0b968a2c2c154894295ff45e461c860f0aca157c303492195fe2482900c5350a5218928ffc1b923fb06fc55e50ef897612b44d44abd8a8614c48774a9f953e2af41498aaea3f741dc1b18e04a3f337a47fb453b86f214ec85990c289732d1c25c89bca3ef0e34821492585260a5c49251cb895a24e254cc0bd02292a5e8e58a99052a2a5a8e5c29b054e2aa250bc4dd088d24b62568a169243472c49682a712412bfe15682a105662bfa8fac31f11cd43b615082ad137915b62b690eca3e70c944aa51cb852a0a6c48f4fc3853a0a4c499477b86f205943bd813b03213a0628391f28dc709ac0208fc28caf3a042c2865686930dbc3578de920de0d2405291ca869744c4162834b0dc547ce1b48e139fca384c806507f8a260e5483f51f19c2619928f7c62b03b206428f6c3250301472630f91c8a3d70ce41674dd3a39a374c2a2515780b6455c046430799f60c1c66650fba3ce43ea899c1cd226547a601b808aa3cf005400780fa9ba7374c00c80faa3cb10e420941218242184c16751e381ee0a32590c633164144b68968fc4a1fb43f47fb51e1a0023e367c6865aa1cb144487251df86a62a9a8bad17503393a961ca8ea4a17f0e3c85f51dd8842137a8edc3630cc9476601f8642a25b0da48d2461197be45722c9c5930c211af689686bd0dca47621a5c24106ca0d2a8ecc6332261475e2788e26a3ab187c3305131858a0c5c898466786d2199a8afc39122be3f2a8e9c31705b937f66fe91169c230d9c70851d1839e08da88fc5ad223d473e13285bf0ad2176a8e6c017002203ea8e5c5c904d1472630e8bd0a30f0dbc8c351c78c2a114416751c5862a462a70cc39306e638628bfc39122fd0b6e16282da9e0f134c7835173870a45ca8e1c4530c2d470627a91aca37f0b341ac51bd802a001c06151bb802a030a729cde51bc2394a8dcc0f91d5546de31184ed02663f028dac35d0b89469616291a4a3670f5c20c51b186d240328d7d18f1c363e9a8d6c3271c063e828d5c1b9037608da8d4c0330185469e29485f4a34b18cc13e518189ea46022e2c3850b89468e37791a19bc23f2a7e9c63307160c64162850720ea3e8c375877f019a08fc3728fd30511467e305863ca33b11b40cf4fb79f6e1ac2708ce110de21716194839c85070a0c2e2519b84ca46562b49194a333179433541dd807a158c0ee51979bca29728cac03703b938661228e190efa1aec72951938d6e1ddc71351918ac609a235cc6b91c4d46068c08e06a31f0d9c277813703153f6627a81371fb14636378918b86fe0e7270cc36f09ea1abc6f48e189ca70e447295189858a1df43bf86dd0dca1a3c16e830d02da19628c3cdf91c36403270cd06f1c3219927cec4f51f3a3f5a79ec0451e7946162af8626a3031dd43488fa0a2fb)) (q (ReplayFast.packedGroup 6 0x17ae26285eb082d2a9e28a867b0c0e145455385b109892a9e28a8ed106e2028425080df01ca03a428a8ea718b20e8c1a98aa722f21304725850f23fe436449180c898e70dac0c6421589fe146439d90290429316608a80a09087430425b884296bb42347fb4b259fee291a588cf8715a5128608980a08933128445d8499116d23461b191008943128425588d0942f40f45ae48339c060632224c4ff0a3240ac39d8833102e37848a641d78a1e16242c38c8481ff139c28c40a1889217c407f81d70142179424b84e7078a285a54bca9705e5285e27f85190e76378477649258706420a478c6af20de02941bb826b06ae3ed223ecfb520de0d5c6ef444981fe028428a8ed108810afe0699102820740c452b40ff814203fc081921522f611f430185ed214207c41e282bf161623c420c4103814217dc2248925121a11f42f8921507320ce47e883c51616040a224c47d0be2285c05083c5242a0ce471c88f1057f323c680844920b1040e6228c8f1a86340408182be942f180c23ec0a108f9249620c890d8c0611023b4c50f0919136626c8a168bd7159c7aa83cb092639722e3c1bf0b8d03fe05080ff1a6e0f1458540ff81fe180c906841881ff34dc0508209088223c41ef83d701fe031c1bc8f07032e11045888bdf213e0f8a2e3c3570596171a27ccf0b091511f62208d3711e20f165928c8c808b01141e242498a8a092464444499ae231cc1038c58876b399428d42ef962210fa172c4ff1fdd0a0e211843e84370d4c1a682f483af144c0508515035a0e5433d4015802a001c062418f884e31e2050c28306ee02842f585ed0be2180c3009215031e075c79d80991af5085e08f814083af063c21d8439086a0e7c1438217000a0ddc89c8e9f223a075c3b48b0b2049085e19c81ab01ea145427c890d21be0bbc23e841919e626dc69b418f86ee10e40c790a11e5e0e8c1aa839504ce43ec7aa8b4f082e26dc10d418f89ce10ec21c84350a2a0e7c19c821722b60a1c1348e71124a24b4094818f09be11241728683098a15c46e9844f1bf90b9620c8417092e0ed41724f7783f6084462b4eeda02219c41c3c90f070e244a172ccf309fe146439d82e50e7939c628a82f11d424594851841709aa13142458dfd8ec634da59bc1b921a5243648f890d09f20d540de81d51bf924968ad8377042e099c134892d037a04ec0c79116923f0ddc13390f504d524361bb892485070a0c05085f10c0648541b883a3050e0e5411d8b4f21e6447448f42e5a0521c7422f8aa285070b9405082830be248541b8839f12191dee262877a921b0334879911d166e2432728cf55082d2cde776819085cb03d407780a1050610ec21c8603242a0dc41cf83390356430c1438e1705c91dee59b8d3685cb145417280c7223a08047bb42e5a1961dec26a848b06b21314172841723b2064254ed031153935ee06181d51f3245e266fd03115592cde3b189b71ca233ca51fd031122522ce1fb8d9685ff0dac84b421786ee0b8c51f40a181420bfc10b806300ce22cc24b91130ec522ce050902484371454262821a842f085c90a80a10a2a22cc78683931c4a0ce471c84c51ca241f2491d0eb032922ce10b8e71242a0ddc86290c71d5e17243029017223a09944918b4f073e2cda17fc217242a028428980ef072a415c6ee81ab204a22cc3b189b72072075467782111885086e6338d971af6337c6b48da307d6086c17f50d98766150429b863d092943561b0818ca1a706f41334d7f870a0e72580c23b0c0e35fc727490d89ce2c0486990d521ae482448650d7a07a1adc3bb8ff6a1ab482448b50d3a41223da580cb01239612b43ba890712e61a4481e4c85a1aa125257fc25504a63212495ce5907861a0c2b582f8842f085c05085150cf60dc457f8515098a24aa29ac67b06e219ec1d183530a6a181c8b184938aca124c2f04aff95fe190a29ad0bd0b6e436c29a8624a17b157c2b182f4897313fc28d42178a2a085c25c4e518a1e0194728912b0916124407c916e9f5713fc7364d71840a087c6b844b98a2a028426284b9018e24ae88e8b0b1a6d12e685e850f242a0dc425c8b110879248e4958fab124512e690a839f2422026471c90bd07be019c287905706e2145405084c51a6e22cc4db88f121d6190c01e8cf31d960bec14e82a906ae434c25c50cda42e0f1285ec0a120fb1d8c812c515098a34da72ec04305f11c5671a86628deb1c5437a40a1814216c472e8417242a0ce47aa823c9cbb02842d885151cba485275ec3931c7d397619c823d1eaa3b4420d4217867219ea022c0452179028690782170142105c72e8606814348540508377042e483c30285a50b56409475e83551d3209aa75ec5151d7a43341bb83a31c4a1da61bb90c50026033428a83cb1d3e105417182ef092e13046ba844f21ba18b427387689d7b144c07783950356415c75e83cb02b6130420a4a758c6629d2513d031144d40962d585a5242a028410b920f1d4e033428a83cb09ce105424b84c10a1e2ca482b8dd909ba108c851813b1d7a41f41c990fb204a125283ec4e706ee03341d190d721b20bc486e90258c5a1da27acc68f0cb53af61bb80f5072a3a5c61c476989fe41f47d1838f07162aea126c4e509c62312050c217241e028420b8e5d0c0e028610b824d1d7a483c2d583cb082a447490a8371092e) (ReplayFast.packedGroup 6 0x142480888bb1bc61e0431886bf1a92467469a47c78bca1e7e28590568aa70ec41d9845908b7148429184de88b30ebc22c8cf080170eb4690800b08b2116c1f48d3888b70ebc6944459875e34a46fd83eb07ca14dc29785b70b661a7c0fc86051a7a310c69d8233046208ac2a98d1119de33fc01880591bde323a214cdd3172d00be6fe8df8803313d4214905c80171f3400588d51bf63fb446a852f0a82116c3128d3e8017377c0c2801d00161f1c00c83af075a10540a08089082637ec69b84590fa614dc1d78ca91a5205e40b68d11199e41547308d3b19fe154c02c858309523c5c01740199bf606140058019018634dc22c88c50f3e02ac63c47cd8f9a37ec6bd873d0d5e37a4837842720b935ee27a84b88f9b1f346fd873d1af623126fec0ab1ef91f3628e84bb0f9937ee1d68d209bc714dc2a0863a9bbf148c2908dfa8faf1ac438f845e8947128c25d87d69ba7386c82e4d7b8d5e37a45cb845b1be135d630c812921f11f1e3e39105116d35c60528b17a212417222cc45708b243e22e1c5bf0b860a3a51dc133025e28ea51bcb17146e04c44d84d5980be3bca0f3cded1cfa3c740f345a38a9e168a678cd371a720fb46944cdf8b7e469c2ed4c8f84aa083c0e34c8986de381482e4c858a2a19da639c4bb0e052cb60849150962b2cb43118b1498b301047a64651808219424f9c76d13e60c7c4fe4593875e164a61cc6311729224e3188892982318642e4865e8aef09540e3405380a6081c13b857692ef17442ea89768e9b0dd40c845918b0a164411c45778aee1d32580c1311f6e441a381c38509ce1c0a54ec5e71cd12a6618f918a8d9b14341ca81aa8577016413c857d0d9a0aea54bc05b0119289e2bd8746936f39f41ea48f1970a1754610484589fe0ed2421c05f03e520ce007905e8ef712ec28e4779872a43923b1c14f0712082a3a2c4f703311c0e1b1908b12521cf43a28de90dee1bae88d8649073918363b0911a8bd7169c30345c787223f2a2d5cfa70c463fca2d2c38f12510286050921485b300b416c453b8abe414229ac367207514ce16691c2889300946774437a2e23ec2137c50720510886281877883b70e2c37541d780c609ba081c3851f71028608181db014241fc19c839f022a044c54c80b3017203ac07281d70c063c9421c82010442105c1d68ea1079614c42504221840214543bd41d7822a2a6405980b90226039422480eb0a760de428a8607219e075c21b85ab044218941d78e0d094110de21b85310a7216da21bc43709a63a9c82b85891d96128221bc3792146248c21b852f0b6d075e2608ed1098a143c0eb8dd90b56415c87b4449a0c23914249844909430de48758b4105f50986768826085c70e2c5c6424f86c220ca081c5150cf6076c050837120fe0ce41cf81150226039412781030942125c0ed80a10c06181459b85330b4a16ac171826706ae23c424b8fe31aea114c10483d71d8a1da48cf8e4b125914ce59b84970b8e1d8c171852d0a5e14a42af850f0c7a3f8c49684511ec9128624b80a1022603ac80b80e5022a076c25089b7108610648d9843907b221143038fe304ba46fc7f841038142076c08a824f09ce044c07580cd073e41fc1b8810305c60d2439e908a85c70b8c7a844a199e6096612c8200849f093c24b80a1022a044c06f80cd014a41fc064803f094244443068a96894343bc52e86bb0d5e41bc6ac424f8142044c08a80cd014a41fc2504103944e47dc08141d78a1e415c29981d7049e1d5c61c44a18a3a139c39e92090d5e337c6398a2684c3105c26241db83b6485210ac0e90225076e0ed80a1042a180c2f685f10e0641fc85081f3169e098424b89b723660822130d0a103e62d3c2738113019a2a7210ac0a103b62a6428a867b0142076c25080eb01ca098410a85a71c9e3f7a10ac0a103b60ddc1308605166e085425080e518b20e8c1aa853506ee17ac2e348f1875a0ebc20a45eb892e42e488882088b8f125c2db87630a6e16242c3850f22263f8c091848a8a6b076c13086050142128427380cd20fe482451384ff0a3223c439e42618142128407580cd20fe076c1bb86072142139c62c82610746086c80b8353169e0bcc79b8a9d092e106c4db42158abe41e20edc1db0c06085411d8287094110ee1c09094842b076c2f886030142171c08980e9086a10e421d8f2f169e139c29a82148bc313fc73385188b8f076c2f88603014241fc08980cd08723cbc6f184e7153a14d624b8419136d076e0ed9214889314bc29e85e0886f14dc29c90ea83b702841b884a101ca037c21b860508920ebc08a83a306a63af48bc823b03b639148758fc6889310dc30280a10942039407585eb0a2a10645808534886f028430384490b120ebc25080df01ca0dc421b85b10b56171c08a8c851f8e47fc8754a97894612ec4d5460d894612ec60889f6886f028430384490b12128421b83af01be039483f83710bd60f8c08a83a306a642f47e3917924261864312860d09ce34dc8779099096e1dac5538cf0893312ec4cd44498c0e0dc42f584490b6216942d58415075a3c042e38a968893028475384a101be039407580cd20fe0dc42f58c5907460d4c1be91791f8e428c09d8e4b23fe139c00f911309321122553c36d0cc517ae55386050a2a3b442f54c8586e204548ef83a2953b13fc54e83912055)))) (q (q (ReplayFast.packedGroup 6 0xa2464882d704ee21723e3c7c719f1199e0dd81b90cce0e8411a466786ea0dc41ad878d0fce20f427a8f510d6e1ddc30f86669ea313d4773818c8553383415483750f5f002400b87ae85533ec41544f1d8a7e3e7a154c37506e20aa4004801701fa030478e8f509f633ec41d091aa9f630dd4004801701fa03041b8853f04663e7e62d8543037231f468b8cf51e76461442582d71a9d3e660de81bf06e60d62441c61f11053e3e30f887e98bb08440fd8c5c8f731ee409b87a89efb04bc4014f71862a3dc27bbc5db166d3dc61a4918c9beb0e147d38df50a813d9609881330fdd32de6168cb907d632da7aec36723593d6e7ad8317062a1f027adc7b9063a21d279bc61f1e6d3d4641e85310a86189c30f8c7e9e9b187c41e4f3b84ae094c67a487990f2188c4604f378c3a21ea154c2a9037606f4159829d056e213c424885b07263f3278ec83901521f9a77cc63312bd25de4bb89370b9e24f2776c17d12e1030e006800301853a5682d819e9aab13cc055824e8d6713b4369418989e604c40c483b70d661ac4389871f0856133c22f4d01872e3ae25fec151094a082a5ddc0e91b112e661cb80e7034d2c8e1cb8eec915b449c22081490bca22b20c1c1830cf10afe1c291a084ff157c71e4183830613dc33b418393f63c7456f8375032a04a46aa8bfd057e2fc4272818317320e3425d9043041603340a489290bc218b42f2827f1f3e3be471f8ed11a01060e74a8313097613944b085010a321cec39f8de50d52060c0388a5d019a044a15fcf1d15be27ec6aa8bfd0a020dd40ca81290ef61cec39e873f1bca37a435482bf173212ec8138b230e022eec7d38bf69aab27ec78e8adf22be2fec2848375032a149425f8be917ee2fc43418d549e5747e439e4f1d913219dc61ac37509ee30d46c3819489fb129427e4d878d9a3a7c6c34f178a020afa346c4ff09c61a347d34f0b87ae1da2078c245016e03c480746ab83061aac1ce40f38a1a03ca77fc38506ba4702776c50d1d72002c0d54edd9fd6067a492c33506c62492765c361066a3af67019106828f05440a3425f84b6097c1ac4eb7840a15f274fc0990076002a74bc1ad1d170d340cb4e25848a4214712458f8b7e163c2a24e7189c6146209ccb97027241ba6f5c3631f2a37d445d400b801637aa3bcc00b0ef1248e00589229ccf002c90944a180161282124c00b04912d060058b409ccb002c7e14e5d801643aa664c00b199139560058f5c9c8b002c8524e1b80163ada702c00b1e5510de00584369bf7002c8444de380163fc26ebc00b207135fe0058fe283af002c0eb4bcd80163a5a2a2c00b0a89007e005801e944f0e9c513471589ce13fc494851906861c522d5c4ed0b552d6e5e68b570b9e2d6a5e6c5d50ba22f326b2c00b18c2447a6abc31d22fd316e2ae86050bb92e2e7208b8a8333023401a8198989b39f41e648b7916e0b62589c3390bc52a768fc86f0947713d41274a37902220541498812936f00cc04849b18b06016476e48b7936e1b0a44ec0351cf506260988188912f002c135826701323952449c3df1df122261ab835105e51d2e00580b90e95219e6668c3d02d2328a430c861136a0ca44d84861865e0cd45894817947628da0b0c00702c1087e10f8c47040a340a10fc21f040e30ea3efc3611531088630e84ed044115061ae8327073914de28883ac8a6b0d846bf452f8c3a0882251c4bb0a6911661c78a9c87670e4c71243b19bae09e46b9424d895a40c2009c0bd04c9002e00585370a8218f400988970766125c3ef84a31d8a14ba009c00b00260ec41268459102e2ca4444424d8016225c1269030905712ec81848178a6e150431e84c1102d1f4e197865c86d70dac883452f8a5e150431288b70fa618746a3481791263522101c203041f083c10981fb1ac91ebe064911c8a7b3ddc6774517842207ec1098c5a875f355c1028c4c803b0e1419a824e8027004c0058896802709343d784ff0bca14dc00e80130a820ebc1ca88170a2609340d5863d02ca14f424b85170e763784338838f0716218240bc5f11bc51ebe27f88670a350ebe6f185e50be20ebc415881709ca0e3c2f084bb0f5d0ebe27f85e5075e0ec480883910f021afc0d080cd087e143c251824d0bc1219e6f185e50e7637844334535913a14d21d6c0e7075937be8f8901090cf19c41c2838f0be2219a6f3d1eb06b1063e690818f1a75378e0058676912718cc4494ddf8f9a3bfc7864dd386ea0e8a492c9251bce40fa6bdd10702623dc222cc3e508b13576735839c8fa712ec25687d29a6b18cc6a848d5817a044222cc4c508b10d1e194861f06c6389c7e08777068e42aa44bc89711aa14dc29785410c4a34d26aac3b71a4117161c285c49a6b18f430e8d5499e3343c61e83f11a29323e1f58c4698a330f468683eb1a1d17161ae91a30b892cfe6ae820518a1231683d8f4091770d8c891489d9c6e1472412c0ad18f91f7e25b84bd0fbd203e1ca8f5a90030dcc7cb47fd86aa09923e6c3931d1515de2aa85768f8f094c59f453d875e0ecc79944fb9f1e3e121d6c3970359002e005853d0a5e0eb427d84f70bb62004407879f8b9e34ea2a9c1091e0513ee1d883b30a16137a1d6c00b0cea0eb43e384fa875b377c1d783ad0826180c3cf44fb9bbe154c1d783b107661ff444e84f71e1e0e1426f882509f6) (q (ReplayFast.packedGroup 6 0x2c5c3fa889f0bb602f4706800900221e64431829d108217fc04684f10376005c1be87cd01f614bc4548cff04f239a2297c4f71d36065425f88a1025214bc45247cd8376198667f827704f2180464945178fde06f40dc82650fde0dec3fa837710ea46bc450439b87361fbc28b87cf037206f400982530fea207c0dd81b906921df435d86268a2f0e6c3f781bd0372145c0c286610f821f3435b877720ba17246ed918110e91f3627a81bd037241bc7d080a51bfe21d2330c1bb001206f40dc83730f9a3a6413245178fde1f3c1cd87ef0a7e14c40dd8009037a00443e087990fea0dec59b85db0a2e21042ff808d0c020a3414580cd072e221440f81571f462294316850f0fcd17fe0dd81b90c0a08e228bc5390376002400881f900ea022c2ff90550a2d17fe0dd81b9189618142ff439b8fde14fc29881bb10120c4c1cd881305520dec59b85c90bb619843b58de51bc20cd431387f10f59204e404831305e61e52404c809030a076a404c5390a62150c0df82a906f63814154837b166e17241cb881306c62022409c7ad104e206c45d84f10ff11ebe0de81b900260aa43d7836103720e141ce83490de120461b08f70901306ec3c247f991a21bc23f8c1bd1c8d19860df81b90cc2476c30c84f105ea21e2009c37b00251e163c2903e8fdf1fbc3f887f91099200e8498a5c8ff3030419d87f90182213c82388490a7206ec2a185dd0c7a18cc685827701d232523fcc0c1109e00240de8011002e17741cb8e6503b51fc629c85430c7a347442647ef8182213c18f884c8fd314fc2988f768fcf004400d83d7165213740af84948fc7221435187c08fb70424132424f89e6093a1d7c1bb03720ebc0fd821118a51f4e7cc80c08f9f0e4c7cc47c785720a9443147b9814205f23d9c4bf1ce91ec65a28c8c8f1f21d40edc78f0f52076a3d7c335063e1eea3d4c5310012006c2a181b9028243a20edc1db05511e3e154838506260d841ce86bd0de218643578de9172e04a40ed878f1f26214c86b88c08f2b0ca418f887285e70ddc17941db9e6e076c87c478f837e06e4778478d81d21ce2179c1bf03720bd46ba82f28f0b1bbc6f28de10c4d0aa63f8831f06fe0aa212bcf3b18fa095c12a8c748ecb0b148db46bda29e0e72333c3611d79189e52e9177202117763d9884d0d46204a21bc7a90fc61a8c3f843b190ae0a5443643a19bd620b207fc501097603fa1a5d1fb11190aa68fd880284a706ec0de83970551078e2578e7083b7076c3dc87ce83b73d947be887a83870e743b2865a83473d6c4398885064e1eea09fc13f1092218c1578870827f04fc42782a310b504fe14a8299115d03062a180c10a7218f40e1813f07260e541be81bb0022006c0ed833902be28dc28381e310761ec4319814f19ae09dc13c81a283c706ec0dc863303c61edc0a78cd303f6335a0f1c1bb0526078c3d9814f19ad076e0dc80c1069a47f409f41c3827e03041a681bf037221340e1883f06722af20e1c3930526217a09fc0c10726076c09f884d10be0a4c41f413f8a62150c31380c10a7218f40ed8f3707260e540dc813f1092217441d81c30c66358a09fc5310a86189c1298811107220f4283836d027d094e0dd81e30c6635ca0edc0c107260d2c42f8873109a094c79b85390a62150c313839f235631841d085b30112076a1d0d1ab037218141d0832f0f750e866b082551b1d0d2e79b80c1072614e429885430c7a189c1a5885d063218cc1cf8d90869714c42a1834b0c4e3cdc06085430a7218f40dd863307620e7c30191aa86973cdc06083930a7e14e429885430bea18f4313853f0a6217741a5884910e2174469a434b837618cc1d842539e6e03041c9839506fa204c40c881b102a0b14120836d0dce1dac7fc882683b703041be81db109a0a5c3ca41db84a60a5c0ed884a84a71e4c3c787850c660d2a0edc6bd0f6506363198872827f09040ed40c181820e8470640c184a60e8c060813f10b6173c428413f86e2212c1ba87e90cea215c703876b1bc23f9c42640c187460dc40dd81bd0a8606e40608203230a04fc301828b031a0a4c42e418d838606e4196861f1ac104fe0dc81bb040607e429c85310b69030621b82530a62150c0dc835b06e20dd406087e7107a13d43138f4d1c0e06343c640c18ba2150c8d59185027e14e429880090372005c44185b30f1a0224060413f8a8646ac8c2859b037606f42d886750c060a2c09f87ef10121fe430f84b709ce2a9c3b8868f0fa61ea209fc4f5027e21fc43b84b709fe095c28c8e3720dd04fe004801b027e199c7c787db065e04bc65a46678372199c27f87b70482076c3dd478d84ae09546404667825e095464f4437837a06fc1ac83750f5e0e841b881bb0a8606e43338203230a06e40dd8f37086d199e1d08c6106ea0dc41ad87e7107a1e3427a81151c0e063605287750d2206322ffc207189d10de62e8b3e8553039c14442539c1a0aa41b8866703f214e429881bb037a06e467985b50f8e212c1298cf50bfe0a4c145885c84a7212c0dc81bb19e600240de801b03f6094c1498d0518ee21742ff84368f8f14c42a186270c3e06ec0dc8d0903f633e2333c37506e214c42a181b90cce316c3f3883d1072189c30f87c698b70dd41b883a10a7e06ec00481bd0a8606e400b91ab1e3a461462d80c10212345c67a8d051a9e) (ReplayFast.packedGroup 6 0xf5c36a8b288807141c26484671d46100c3dd84651009100e1d583a9080616ac57386bb0d66228c1b18383066a3a522d5c40302521eec7c48ae70d761de42d5440388ce100a3ddc46707560ea427a86e90da61ab435d8b9715ce100e1d283a702da05a46918d2b080631123dbc4f70a49141619a91fa8993132428287b70cea141c45183ab075213b424e86e9114e1dac3d98f9309ee1fda232c3a507560ea4276861d08c91ede285850708ce0eac1d4852509c213dc37487b70ed61eec1b787aa8f771ebc80688d68f6f230c3ff836f0f5f0eac1d484ed0dd2434236dc36307560ea437486ef0ed640fc32a911a8a0b132428284671cea138426b84d5073219e436d83d716523b1439786030bda479420c8039079614b431e46db87560ea446790770a0e3f72282c4671cea13841c1836307560ea428286e90dde1dac88d8655073913262648467074e1b6c39888cf07ae34aa3d6c3d7100d1ea627a877989e21ffa36dc79507560ea43bc88a30cea1ecc46b84e109ee141c36d88c3100a1dd43d0c5cf20b91e5646787798a0e171a3a5cf8b0d6100662e780188e630e941d5861d09da3a1c83b472787ae22b2375c36307061baa233c497097e119c26487d48b8f13b423a44c98a0a0eac1d386310b8e11ca233c4bf09921c7439384970a0a119c2e3ce310efe171a393c497074a0eac46787198c3a13b422e44c9897e125c39384c9098e119c27688ce899312fc2838727092e119c4678475874a0eac1d4861d1f161c62233c3ab074e054423a446388c6132423347039bca3784401462583963ab22d5c3a907561b4a0c3ce03030d078e2578fa70b561dd4265872303c517761bd80bd1c1516de18f83250632278a2dacd0d1a2a0fa4687459386c642b488d458f80ce1cc2235c05907ce11ac76c906c828300ec8dd81408acb0b442a2c61f0bc6346a172c38506c61c0c273839d0c9e19547c882e48a87139425c4539a0462972298ceed178d128665183b1876212844c68137140d1286097813315090ec653089e502622f121d7c5650b82006a1d0c213039100260048e9e869700242c7432180122c8a183c0091b0d0b4e0048c348553002444b429d80121d2a005c00900150a4e004877884a7002414e4249801212820edc0090491075e0048e5c837b00242c941bb801233220dcc0090551068e0048e44831b002470d413f80120b4a07dc0091bc503060048dd680ab00246bf401f8012075a00dc0090a89005e004801e8023015476f4009801206f40c6400981f606ec00481b90406166c0fc85390a62004400d85b50b6e0304302860322e238941be8393072e005c0af85dd075e0a9c2048411092204fa07dc5390a8618f2060c0fb0346094406041a38346218c004829301f506f61cf87d28347002415380fa831b00240fc833e802f00243d4888506421f02004c0090fd64852004c18d03b61fac00488a9002e1f3c3d04017837a06e40098253034500260c687af03b6005c004413f8f8217fc45240178fd606f40dc801301f6094c09f87bb0c0646ac1898017052a0d8c3db886b1ea6217a00bc36d0fd100260ed84f701f60944004801b002e03146f941a3876222a20c6c7eb0a72150c0c6863d1a82068c40f87ad0742206a0d1c62506260e44319834b0fc506363f585430a7206ec31e8d41031a0da40d1888510361e543c280fb052a217a0d1c5390a8618f46a081bb0022006c0d1815f06760c1a0edc1db0fd7030412880fa83b7076c3e087f5220a228231bc6371a811fa63e08885064a18cc37688a08fcf18f46a047cf855a03ea3d7c5390a861eba3e3d00d0f8e1daa3e6c5cf19111eee07487ba8f8f3784809432d865a18a23ddcbbb0022006c220878d090a05923d4c31b06621eea312c531001200442a180170c4a399c3d447af907e18f43d2c6331a811e6e3188d40857f41dc15f876a8f333e442e3479382922e723c8c1cf21351e3e0b9816f188919860f491e289f338e427c45ff8c623f2c2548f8c81b3014404b80d88adf15bc62c453f80c202320d3c1a9034e134c745452f800e000c0b24517809a3ada21bc0351e690e6e1138d5885e7060c53c42d586324622169d09d1bf50aa62878e54808b413c022429d86f2248a124ce45049109d61c4913084e7357428c41bf8c3e371207dc7ef073603ec1b98b37037a06e413281bf017a09cc29f85310bb6172413a885d10d2217c1b484f10cca1dac6f086751fce21b213ac1bb1c1a0e548e6866084e70dcc706839f23fd06fe1b98b370b9206f40dc8265014a2c5c21b83950fa503ee3f781bd037203ec59b82691bb60dec052878f04e606fc3fa42738f1e029415481bf89ea464c83740fb87361fbc07d81bf069a0df40de81b904ca02942e4827304ea21a41b184f10cca1ddc37b839d06260ca48ff885c84eb0a843cd836309e219943bb86f7073a0c4c19491ff0f2509ce0de81b900262c5c15441bf8f5e172413a81bf1c1a0dec13941bf837e06f4434829d06b20dec3f5427584ea0b4c43887c70f210b4e15082a30f4909d60dc81bd00261fa415483770f1e09d41518811113109d60dc81bd00260aa4408885e84e70e0415483610b9206ec0dc905d19121dac3ba83130d220bcc5cb878f05a60b54373827304ea18046ad429d8f22098e0558b1681f717241cd87ef0a7e14c428b80a504c6))) (q (q (ReplayFast.packedGroup 6 0xfea1fec66f0ce218b42f2846487f70e9c25687d0874f0e9c27384ff07560ea479643a787fa0fec1d3448984ea1b9425343a7803223641d380190fba0c9444a43a780320e9c41a85070032171c46943a7803214441d38129091222ac1ca87dd0356234c0a486ad0d4e05fa244c385074e04a400c8363073a1bc438e86ad11a50e9e00c83a71156234c44a836309da1b6c8c588810de20de40be8de903221e8c33280bd1192175442c43a78a220e941d3880f072a1d3404c81ab052600fc69184851a3d11e61ae86210dd20e72215c0090355100e8ad818c880311440ad813b1e310ff600c880b07fa006440590310fe50ff6271880487f70fec00c84e709e223220d3c1a701c3038406d8016821f18c4264401987fa13b408783fd0032100c21588b909621b4c3ca840088570ff424e83fa821f0ff400c810f08060eac1d3889b114e126c2818887071618e439343fd8032233c1fe8403116a20bc1c8848887fb0ff42d5842b00321b341698149100e11e4718877f1c8245343f645ab821e228a264c32f0cb1129e3bf90748857006428185070803201c169883087fb043c36088a287f70eac1d383a90a0618c439440198802006483f842a80330fec00c84970daa0fec1fe84f30fa220bc28383910992053c447447587560ea4395442b87f60ff427984750032125c1d283ab07521e743c3842b02621e2c22f872b0e3510ae00c84750f3a0fec3c38131030a10041d283a70d9a1214243815b0f2e18cc6ca8e9119750ff646183fb0e9600621fdc4750032125c20183a5074e0ea41fd84a7100a1fec3c484eb0b561c84387871307fa10ac0388ee6894f10042018375094e0e9469043fb8802006424b8403074a0e9c35d87210e1e22c41fd859d0cea232a35dc019092e1aec2d588048d77230c20084f71db604a400c84970d5b0e941d584ed08bd11d600c849708ea1aec46186ad0f951aee23a84010032125c1d283a90d761f443d7870d0e221bd44028c55014a13c421546f5874a0ea405584f308551aee00c849709d61aec39085aa8d7711d42008019092e0e941d4870f0e261ebc21580a5015631543d544758802006424b8403074a0ea445887c5116a13ac23a85ab0ff61c843858c548d5b1ebc386871d0b570e941d5871888e70f840464401821e006444383a70c6635048358d28805f121c6a0401980321424292810f0806226c27b86f50fed006600c84f71d85006620087a9005e03f435680190b5500be20086750f5200bc00c84030d761e2423987aa805f1e9c40683a5075200ba35dc40108061fec00c8675117d100633a8401119511ce1d283a7097a11ca200c675080622c42ce840108061aec4584401874a0e9c200470b8e26029421546ad880619d446b880d0d5a1b5237ac8a30da712c436a45ab821e0e941d583a90ffe1e243fb907f0fca141c2e78716821f16ac08786d28dd31bd423146d3918612c439846bb8962230a2d5c403021e22c229fc0c11e25129e3418f570e89122625387ac821f043c35d853f0da61ba427b88050b561e743e088cf111e18cc0748bbb0e5e12246a446e98a7e3a6a190c37b1c9202dc0ca80bf06411b6e1d283ab1f4e188c74346d38d761cc2239c077188a348c2398d2a8d771b6c20186d2821f043c35d86db880622d425e87d08da712c425a87c48d77100c35d84b110451aee27585070db51ab625888be821f14fc398882f021e3a8c402410f8a0e100c45a83a507560e9c1d484f30b561ba4369879d0d5a1c2c35d90d514ba0294066810f00e20ff23d7c3a5074e01dc1fe472b8a0e1ba2359c63f1a8114fe2018385092e13c41b187310fa20cd41ce86f11bd23fdc88d8e2710aa186443e8045074a0e9c68f906b0f4a223a200cd231a8610046954473807214fa201c6b308e6100c3d746b38d6603a439587cf897e1e361eb872e8e5711cc1c286b31776052439588cf11221cc483b8633092e1dac8ac878c8e57140c7e5872b08f11f0e27b837b1c9200240ca47c1870a1eb23ddc3a5075613bc09887d7221918de31f86368f5b0eac1d387ac8e4f451c7e546b388e60eac1d386b3092e12fc1c28727119e1eb63188fcb0a06451a393c473092e1cc2359c6b30e4e11cc1c287ac8f5f0e1441791fb063e20723d6c4730fa21ef43bcc31f23f50f061eb87692226449c22784510c0647940d183c103191c9e23983850ef21c9c882801d0156230a393c47308060cd48fd87268ef3100c27a84ed0e4f2014787882e8d671e742398731096a1e1a23ac4f5074a0eac393447388e611d41b786b30d821d2c74d867509aa135c3d785030ef200644638ec51652390476a47798daa12d43f0474b892e1b52393c61d0e96423a36ac4f5074a0eac7c9861d1d0d1b0646180190cea235a359c403105219d400c883688eb100c35987e509ee1ecc4188475105d1ace1d382d3100a187435985c70a06201c3d684bf0f6636bc75384d51d663b12359c4b50f5500661d283a9003111d628184ed093a11d2239c6b3114e140c201882107560ea423987f709ea1ba43b58f93114511ce318850307560e9c78784971c8211cc4328e310efe4532359c403104212fc78787f7114644143e145ab874a0ea488784f31bf911e61d583a70c6211e2268c3350a6913261d583a909a21b040cf44678e4e03340d08fa30d7e18b43c0916b08cb) (ReplayFast.packedGroup 6 0x33fc646854b00a50a0e2d8833907ae3c2c20c808705063ac44048f031db51a3690a8339076b139c1da46478b4a1fbc34644ab897243ba1dacd370c8e12ec25584ff071e0ed2323c5e31a6e191c69f4809a1f63c2a3a0c3e507ae1d04694415fa376057a403cd371a4232a47198c42900b019402d823a9007073411b416782ce30ac61e817918891ffe2948f26811f0914774808f006e45223fdc7fb1b7617ec6e147fb8bf217f46de47f99eda09a23fbc5c1213d1fd60e590e11c011fce061915c8fe301d45b847ef8a3a1cec6f287e50a0239bc5c481e317251f963f28ac08d1b276434689ce8957276425589d48fdb479c00281448fd709ac2b48264891f143c24783588fd3471c1ac44739e1611cc3b447e59572078c4ce448fa38e122c24783e11c991f8e2d691d08fc30b1409791d28fbb0fe41f98c628faf056c16747d5882600e420c456b86c223ea022c3c30ad601123e9c0c1203112b62568a0e8fa316b430347bd9a5234e41f483f11a4200e462143c19eaa0f2c2ec8f0504d244e43de428387ae143c1e080c101de0a0a257caeb095e2692218c43108f51f2e3e587d107d2323a3e8cd2d07ee31023e5cd1f1a4a0fc461f47c59cb209a23e0c34d1e7116d667880390b691ef678d843e8f0f41a448388ef025e253a0f8c561079501be037878703e214a41e547bb9a9a33e4699857518911ebe8fa88e88f5b0cd48f947ab84d609a40208bcc8f53140483947a78d063d5c0c842cd859a40622dbc32906763442194c7a70b6e0cd419489e08f4f16dc4f8832f17651e8e30f861d177d1e761928b1a8f2f12ec476479592323e9c488478b89aa3d223c4c4ad097623ba26cc4c5206a123470b84d88f0f01bc7c0841685c7187423040bf870a0e3c17140b7816e02fa3b2c4510a661d1426f8495086206e20f1c13303c502fe05f80c08147135c0514731848a1cc23a5c44f0c2d1d1e76884648e8b1d2424a473186f644ca395c35d2389056605b81588973143c1c885010a2a1ad425c85191252082c39d862d0292426476884948973143c24b90990e7612e235ac37b09aa114435a8195017e0512394c07101411c9e1aa884717991c8613282690aba3daa201c403101d1c6e18b876489df10048ad81bb031a05740608bcd09dd100e20084028e3310e430347178726374a367c00f00060512104c20922ce2872352c24505d63c3232ec6210cb91a2634486ce88f30c9c25a813308f119063208d4082b302fc00b400182b21a9400047118c662fea387c2c506323f62386c633163d1c2e28383fa8deb18fc35d8d408dd3187c30e8bce8a4f1a2429346db89ce3cac28d447d8d5e11f236ac63316c51b4e1ca8dd28d7718cc61c46938c662fb2271c5010d263c5a260cdf90d5e1cf42a141fd812607f212ec25d074b0e944fb43218396376a12ec25d06420e1427183631aae0cd48fd8bf28643390426040d989ee0c8200cc01901b104e600c81388003006400045278032149a356c0190e8d1a2600c86888d03006434044c189820972353d10f0b8f1abc37884d089c70cd48fd8af68983130431f87a51729130615083a684bb097450184c10cea097450883a7143e138c8c3899289c7097450f83a70982280c27182d31356171c15889c88b8f287c50884f11e1a171c6f08fd713ed171e3b582b71c4e26e419c89ea89c709741d384c11406276c1528675143d097612e85c7098219d427144e98b9e10b2271c4e309d2441460f44e9874e461c27444e3898219d454a83a71516173c2718a310d4e2a2c1d38a4f0bbe031c41246a7a276296c1c982451ca61dac806836914ce45ec19c82b71479138e15284e2831302ac25981888b8f097454091051815097626085c70d7619d426086ad0da63e2462a825d0d46060a12ec6a317da0e4c2e78d3b0d4e177c12e861d0c3e3c341758bce8da713047c4812918aa029427b8afd15e613c42e78e75092e2bdc30e865f0ee244f43b946c18466024a356c3a70d821a8c1d386c10da6034c5d88ba51752173c35646d394ba1afc3c09011172a179c0c146c195fa0a9456146bb8b8e2b943518bdc8d5b1874353cd3b1dca34fa2e6cf570d061d0a2e3c4c105a6171c5b7836d05a6173460586ed0cb318cc5ee45cd85a60c945ee45c785a613dc1bd8195180e04a45ee84f11e1e125c3198c0b064a18747fd84fb228a1d7a2d5c4f51f4113be2118ec689c7390452d44c189c628741d38c23098212d430e817d0bc6351a274d1051849138e10484c11a6d136e25d903117d9132618e90b685cb0b9428d444580320db41c884e70a3639a439d873d1bc237a483a8aa70cca18242bc85510b9a1112258c4070881129e3198ada88eb1bc43ef4273866a09ca22fcf951c6a3ff2172ce6b05c90c161c88de51bc20c1437343fb86c63e146438a98875709141d4ce531f890e9e4ae83a58c7e1e9200cc3a5074e00641d583a9206e1df47f387bc874b006427f83a709d20eac1d484bb1e5900661d38019074a22ac3ee88d3096a1eea1d2c01911a600641d383a5075613bc3ee813107f61e8c0be8881231e1ac438f845e87f70e9c00c87dd026213bc1d283ab07f61c6c22fc4b508bd0fee00c847520fe20d21d3c3fb00321f741fd8019074e12d4469442b872a1444215880e835f144406081ae89371fe42a0446589b6427a1fdc3a70976)) (q (ReplayFast.packedGroup 6 0x1eee2ec87d086cf0d9c3f0454f86ee3fa21d0c54f074118de23486368f7308c47a242019e1a09141c9837304011af61b086bc8f2b0e0c74a41e78b06079a3b2c08901411d661c08383158d19ce6f083fc8c4b001449b427386c612ec13945a594fa441460242e5872219ca105c51509761894821820b0b4a179406681490c5a0b92339c3d70a1e37946f081a1033e03340a4910b0eb2179433984948c4b12ec2f04465800a1892172c4652216131213dc4ff05c909de066827b04ed1d5e26284bb1a6d006608c80188ea70c7c8fd89a88c4b18944b247419cfe18745ed438786ee0d243a083868e9f28a47d08ac88e83072c19f42779936110413b8e3f1ad91c5636d8ff70baa13347ba46a19fce285c5364669a1da238a312c6db126506a6088811501ca02420d3c0550221028e2888401014602e405980e1018206a2051c511080218940d380c101c2028a312c379027a0642309c63313e117b614b89d28b470c7c4e8457391c23eac47640a3835a0d540518e968ae338fc72785ed08810d2e3a9834a88fb08b42b843dd86d22d4a0f7c3c522ba0402002c005242a321427381ef0be244d41ee8eab09fe2c2c06685190e76465c51f443f9c7e18943b444038c6625021c3cde908f90a4e1c586a0843f405c21f41ef800a321427385150f1207bc2b9821f09fe146439d8de10c260e1c2d280a10bca18b404991370b46424210fc57303de4854642800506e614441ca880f0356211c1d1901702b6100c47c821f0c0a42c439381d501424544134421f8526087a2cbc0370b2d15ce002878909ce13fc74685190e2a1cec39e8de11bd215cc1c386690f2a410c13d88e31292078c49f45a3898a143c7688ec11652442c753806309ba1d122b9d21503de0dcc25541efa42a32141b981ef0672072c6ee83550436099c900860522c107be0028c85242a1e2427381ef09fe146439d8de103f217dc1cc82510a2a178c1c38e8d1a8e1c5416084c50c5e1b641f285b10e9e35342b985a31a4e3d5467c43878bc240441c344378ca637320f7d215072a32142fb800506e614540f784c51da216c421b8ddd0746178c11382231d1a1eea21bd215072a203c2a58087086d07be90a8395000a07ba2cbc03511123bda0f7c7891bba178c7468d4680df165c8929017216a07bc262800300d201ba103cd39040e33fa23ecfbd08f910fe775843e8d430e3c4a046259c7e3b22309c90f12821a8c47143c79cb20f1c13345ef8bde091411181e91cb6426c0ac91bf01f5164676b8f668b0f15ec1ea8ed70a2d12463f2849089b316b400d448f872a152a21bc757082d0ed62c183d48243018c726408f9d56377c1e24005800a390490a8515011e0f7433b408fa42a00147208f0d072609141b985150242377485882eb011e0f1c1da412186e60e4c1228359098a04821eec3d70a1e0e4c12283730be23a9c5948eab0766137407b83591c9a0f74309874487bb393439684948243143c24787e90c26048431e83df09190ed628a84c5100d0aee30e8acc840308041324293a3d233ca102c55d232102061ee85870921014e1ab812717990016102808100a6405c642800500b62cb48f482690c02181467983b484c32ccc8828a38800b4854642808100a6405c10283d706e614543dc911d095600148f3913904c2087c3018ea7028a3b6a029c20507ae143c1f28081242a1d043ac8c850bee243408083c505263b6c21b849522a2017c8b28052840b145490a80810576024c33b87b906e6447462184ab04c23abc102806519fd12ae1ca833d074511ce2968e1e889f17ec69e443fa25206ba15dc08101260f12130c4ff09ce146c39e8de920362c242718a9a81030aec90a837304c20e8c1ca83550a1e0f5c64285b10102479c40282a90c023b02040c5b1242a0f5c287837307460e5408083c50e8210fc14980810fc6108c0ca81590a5a094c72584e70bc61d942558624857748541b9826107460e541aa83530a1e11cc64282bb00b6431475785d90c0218147008ec107be076c22785e30c2e120c2dd42bba42a0dcc13083a3072a11cc64285f703f20e64128911d1d5e01940338591057511ce90a837304c20e8c1aa83c510123214350851510061314030850f08e6113c26c4809839a4522350d21506e609841d1839521f648541b9826107460e548c183c4820f14743508106900702340e6803304d218144018ead1c7e40d23f2c44f0c79191e83789848c4b139c31686250c8d1f8e2208e1d0fc6068a3a0c3d71e05164611d82350ac61a7a15dcd2919fe0aec69e44b980b222da1e0c2390b22393a141ce271795098690a85150506131464285b1073e0dcc25c87410a960984040822d0781098626285b1223a098475780650eaf3d5411c4741898a021c88e803f04c112e690a8515050613141eb850f067232142f185b106e6125c4078101078a11047818081010e08b4206829309ce18040ca81590ae23ac43b2862d097216943f243c19d5e3a3c13243b599fe1d0469e42938a1e10fc21191a8850748546428283073e143c90a8339076a16c414983d70832104c04383c082bf1d5c061815e8fdf0fd4716468d839e08e22a5c50f0356056c0c6429386e6144440781ab02b6152c407911d01320a4c01f91108a97021c1168727018202641324283a42a0ce435a8c8505061a32029cd3f1a72) (ReplayFast.packedGroup 6 0xd408a40a7814e090e31f879a814f1394053420989ca1454104851883c7039414040ff8c7e35047fb86d4814f13fc28a82090a321cec31f8d410d761c0c253406f80de139400280a701fe13fc25d8a8103c614641cb80e70e761cf46f08de90cd617947218b2481ff41fc27f84e508be03fc25281810a323cac51140ff81fe28c2053c06f000a029c12184e509fe12ec28c873d0d5e1cec6f080e7072e082c35091991c85090e83f80a780de139400284ff014e12ec28c873d0d5e12ec272820b030210947cd420ba0622f72053c0a709fa1cf4357903d0e76378427281811f0e117c55640a7800a13fc13884e508be12ec28c873d0d5e40f40538ab483c72a04514818187222ff2037c0050c7e139403784bb20621e6c83f8bdc80df13fc27284bb2062146439d8de100de457c8a68aba80df2e5425b8ada800b09bc03784e7000a09ec4ff410787061322002c005190901be0378e4109fe09bc28a84e70976082c24c8518800b09cc288824300de0e4c13784ff020e139c28d81ab1ba61cec0a483131bc200147c289f4800b13fc28d873f0d521cf46f4800504de01bc13b84bb05de060403a8b1d0e0220ac14181e31769041e27f8243000a09bc08389c511da40bc4c7410789ce13fc121800504de041c13b902f105629c2139c26f048600142fb806f04e213fc13987c9134e11144e2427384de13fc121877b0e763794002806f0bee09c4273820b1cde222c2228b60848701bc29b827300de17c412185150ead09ce13789a70722139c422863313e909be0378e4104e609bc21684e504f6268a216c06f04e609bc27f8465000a23744cd842d135e09cc137800513360ac446e442d815a13942ea8e6d1fee1dcc2f88713085a12bc20e8b2888cb3214037826f04e6117c4cd8ff70ed6378427f8f8513410b1e7868373048a08043f58e2b0ff20cf42ed82230b7e0eca140c07f022509ce28084e50a2a126428d426f8a8609bc39e8de9058e0014140426f8a2a19ec13982c706ea01bc1c9873b1bca3784002851515ce41d472981490c5a092c1378ed10f16432a1cdc8ff015a2912139c543058e001439e8de904e60a0627f84e5073640c427142738a020a041c184e504e50a0616382810a021cf46f48005164a13042324281858e001403783930e76394c6f08de50c4e0a042808e6f0fa21782009c2450025138e36d8aac895b108c12940dd81ba038c00b44a38a021cec6f28e6f0e7a37a43a044998e7611366f090750c5a40442f28de515ce052452e80cd0e8e09ba212c6af14522ebc3a7439b9fee1262163c2c724290cae430832b0c510b1e642806f0726128c6e980eb0be23c1c8858113051a0e6c76d40a1848a04ac05083931ba60dd42ee85ef0c020eca121c0eb221504ae05e820081ff12ec27280ff0ec61cf46f48ff71489029e8c0910506de435c25d84e50a0203fc3b1873b0e7a1abc6f4906f031637c482e80a7084a04ac30d85cb1e5a1a1c2268243058e0e4437344a38a2a19dc037845f072603ac2f890330222044c01980c888bf0e4c122902088b33de4713436ba0fe2672051c3950a2206ac0ad884722320dd405180e1053a12ac0418114850f41fc4d740a186ea02f400986e30e9901be273806f0142001414384ad06d62712143c06f01420a1c25d836b86da13fc818845f17d50bbe1b684ff08be25ca143c00504ef12ec8188b60820f18943cb890509fe146439e86af06d625ca050c06f020e02844eb4107a42a01bc083424d941e3e9c4f3410789ce041c4fa824d141d041e273907f020e082e25d903115ad041e273838f0415028627384bb20622e42037c0a100de02b4272871480df028403782768143041c050806f000a26f45a885cf0ef61cf46f48e7f0c3a2d2a083c06f0142041a13bcff70eea1c8c3c4851c820f001427284ff08b2146c39d873d1bc21abc7f3879281430284037800509ca13fc28d873b0db637847f38b428143028408384ff071e150c39d8de107fa161a083cd370143485428785f700de00142348515092e02841ca810706ea446486484c51da206ac26b83e5090e2ca46948d410c061804143857f079a34e469d82070e0e15247b04107800a041c14b84e5098240c45224107800a139481885e08143041c90a83750a1e01bc0028515098a3b4417790c921e63a9c3a686010fda063c20680a0820f125c28e873d1bd201bc00284e50ae6138c251838f1cd209dc2ca8729020d165605690ba8ae701bc28e873d0d5e1cec6f2800509fe16542b98e6f0bc323fc86b893080df01bc64242e587ae09ba037c7a9242a01bc17284e509fe146c39e86af0bc21f8c1ca8511101e036c0d580c1010a310c08a80a5017200ec3238177195101be3d484e500de125c27f838f0a3619cc39d406f8a3a1cec6f087a90bee03f428a84ff071e19c42f2876504f238fc03780890b62045490281df0c0d1d9628a82790eca01ba172c4e50a02146c172873a89473fdc25147a98b0e40922f0c4e520fe40c455d44b789ca0e343d485e104ef179413b44af896e12ba251ca231556128c4cd42799a7a09e467f47e59fee27323c9c2f3207a2d9a137cde11bca143c1378ae720ea13743c947e3897626723f0c7e1015602b452147e1a09a23ea3e8c0c70201161e25d84b7201113a60278586890313c427441e780ae079a1a5c4810695))))) (q (q (q (ReplayFast.packedGroup 6 0x35c0178119070a09bc12682a1065909be1c28351049a13c41508363070a23741a388db1c2223940e583490de209ba1a3c4f706f6065447381290c6e0d1c12e84ef11c90d46283835107f627421a8c2a1087641dc477432d8536237a126c24d23f6276208cc0d7023200ba177c3851911080630c8616823304647e482ef050e0e1429a8c89049e1bc42e4834904020d0479e8d5e85df261414d898084030d8c1ce83870de104661b184f1070a080417780a502322c5c12786b70b920c4c3bb86630c32231419442ef870a08042db9115049617241898c888497072c70087f51aea2222100c3851f92262418f91fb1321065e1fd898880034534000402f81ae023c0178201138a065c47682ad13fd080610089c1032e435c7fb898b0ed613dc6f082ef06a2092c86542ef9c8e09cc4d1420185de0804720899a85df0d7c0cb82ad1fee1ddc37b826f9532239a0cbc1971f0609ba16fc3fb13e9065e0cb89c11f06268c2838ff70ed637847c289f0832f065c7c1899b0403141c1fd89be832f3e0c0cb90d712fe0dac4c4419786be3e0c27b83851fee1dac3bb82a71bca378437b839d032e0554194419781c63eec089899900be189a0aac379214604ec14e8196805f00bc0aa866913a505560aa89c10bda23a20aac29505422382017c02f13fe271414a89d6805f035c10084f1005e274c4de83630baa19943bb86f715322742017c02f13820e040aa89be805f0a541c78ff721ae1dac4c58de11e1e3f2c5018bbb0c2600ba100c20113a626f44ce836b13a1080610089c1133610ec83b89c684030a544d18ff70e061daa0aac31f23f6271a06bc08f05be035c89a808f065a0b7c06b8a1309e2117c479817d13da09141c983a91359035e19682df1426277406b907f11e605f44f6839509e20e3c713876b0ee21dd46f086df0d22144c7e58df9143a26540d589f9016e080206bca1309e227744d680d711e605f44f681398d7242fa06bc9dd14260b7c17789ad13f21f647eb86330efa1e047d186af1bd21afc06680d715ce055446a89951f2604e2177c9ad0c3e0da427887991c4e2874226876a85bf0cb450989cb05de10944f6817d11e627e422289ad0a6e0b7a222c36d072610b68b48ff6884b0cb41778e41135a272c1b283931fa627e2177c32d084a26b417789ed02fa41fc47942ef884a26b44e5832d1426277430f8ff90ed61dd46f08691052e40f4479899501460bba212c9cb142643f44fc436b86be2d72196ca13011e0dac2129135140a26b41c1832c884b28144e5835f1fee1ddc37b8a9913f10eb63c18fee86d728144ee8381065b28144dd91fb14310bbe8a68a1c85bf18dc50e411989e64352000cae714ba41d408c80d70c660002163c63709de0972161c4bf22210a1e199831f13650a0e6cc8db107ea31a2140c32d10c109362d189d2811f023c33b4201858a0da41b98191025228643118fd505be0c4c0e087fd1ba502be2f18d4e811f19e404785df015e271450a85d11a7502be33c808f015e27343f290d70ed6265c6f082d3058626ba057c08f0bbe1e7a047c0af04022854476808f054a275a047c08f1c82269a047c8ed142a44ec4eb8393048a3864729898f0ed63e24078808f01ee075c1264201815e0a0447a84f104020b4c4d7828313be034c7d1863313f50a0e16989af1f120e4c1228e531e1a1dac71382eb13dd080647a89971bf21adc3bb8200850302bc1408283050e0b4c46e82a513390a1e0578281050e0a9446d87a10ed6378480088e6850f238c8c3898485070a04057850705060a94143876b1bc23e144e842878b9e13c432f861d13b10a0e2e784f111c6404c3be8de90cbe1874477428189e20a04786831305060a1c06c8f8902520b1c4cf861f1faa2682163cf0d048a0e4c17542879c8225fa141c5cf162e02941634281848a0e4c2e784f11ca61dac8d8865f05063e2430e89e90726374c12282ea815f3f240578a15131e0a044eb828720fe269a143d0130efa1e0435786bf0a7241ba140cfc9131e3e0c70c89a6815f02bc14382c31bc20a02161cfd713f50a067e489970ed608067c98a1a815f3f2410080af050241fc4bf42818f421dac6f0836b20fe40044d040af8402173c2788fc901fa141c05789851fca1df46f4865f0c3a2642057c5070b9e0dbc3d08b171c261dac3ba80af0f6a37943488ae714ba00645cb42018b9e3f241b98393048a3e0c7868313050625fc1b787a1162e1dc405286df1c5608041328281133d0a0e122839306e6322c7298e190ed646c44c390c313121cb43d242818382097c30f82c284f7377c7554277823204e2139c61320e909be4ff89f50e16269a105c15302a22b5a104c20914c604cc5444209825e04c45e5406f89ce01ba073c95901522d82037c0e7000a01bc26d4181920e40f449c40ff86ae0d4417b406f98e601ba053c24304b901be03780a701cf001412140a7800a0972037cc85014e3904272800500de029c07384ff0976146407f820909ca12ec28c873d1bd206047fb8aae84131cec6f085dd0b92128c58840ff89ca082a073c0ff01ce0eb45cc84d31db638bc08d829d00ba044a07fc0a109ca13fc07f84a50a321cec39e8de11bd213947c381811fee2ab207fc4ff04121cf46f480a101fd029e28a867b000a41fc05340db872a02f47b9874d09a644640d580db0016) (q (ReplayFast.packedGroup 6 0x6ac369843f034212140da82d32082131221fc395014e14440d5880f0ca243fc3a641a1836a1b4c169843f03420ce458985b10d2a0b3c6a341a186ea0684255443f8a2a0dd405380fd101e432426a86d30626138400083950a2206ac169843f09f213043f885a2887f0dd405380fd101e145486484d50a2210fa260c4f90fe213042f08445896a111221fc2391c8210fa28ac0a7072a14440d580b722390d3e01a80330e9906d6169867683430b4c0be40a7a0fe029a0cfc6591ffe147200cc36f0f4210a458b876b005237940da819f00320682029c4512032014c1a782668a27146c2a4829f0b290016309851315a2145453582d30cf1000600280008a63001429846a1800a3be234ac00523911a4600289ba8d1700144d64687800a257a339c005158919c6002897c8cdf00144b4466b800a25d2334c00514ed19860028bb88cbb00145f74659800a2f9a32ac0051831194e0028af88c9f00145fa464b800a2bb2323c005146518ae0028adc8c5300145674627800a246a312c0051805185600289ec8c2700145eb45fb800a26522f8c005141517be002893a8bdb00145b245eb800a2ada2f0c005160917760028a508b97001454345c5800a29a22dfc005152116a600289088b47001459d4595800a2cba2c3c00511e515ce0028c268a93001460e4543800a22f229cc005182914de00289708a3b00145e3451b800a2e8a28cc00516f1144e289851514d5144e4f7851322be2f52289c679000a144c5eb84f718aa3e2401d800512a627bc5eb87b317a61b3c2f18bc9011a187403b8c488a2700145eb84f71ee6144c2ef8b5b015d14565e9910513dd144e30e8bd288cf11cc711439b8a0e119a171c39b05c5143e6998d1f0d16329a286c6791f1219da280c099021246a227fc385147513f612291cf1c15139e319859d23c1039e07e80e6820b00148e485e30209139603083e289c73a6470044db886611ea269c4f72145015602a81148577187c15d443789a610dc3298d8b0c9e3752269c6190df2194c6e786551b190b8e6a382e31a990cb6319895a820b31240828c7e85c7192c6a04283865a0b8c459828280cb38fc0328e4e899313c47ea44c1800a2c82246c00512a2257c2468978832f24440cb894e81ef17c407b8661202912ee15f8afa848f001412343ad870a0eb20bec00502f912de0028978895f00145e844a586324692226c5d10899128e24e80c089330dec0ac8e0a873738246a041d98c6229d2073c0e70735064e31581d9032512467398532840302d410040e781fa039a142c32f0509030627680c0891b13b47ed42e3892e0b8a167c587229506de09282ce816b02d40db447f8a1e1d121f6c50f07d90e6e1cd8a7088eb044c004811484330fdc10c847e88cb171412e445f980a04dc5de444d8b9e2daa222c61d074b1d8455340519bca06840da8050830306044b940e78156039a037caaf06da3e54571400580de0014190c445074907d60fa8112827f091419085d7027d0ba601b82e88897074489f444588d2090a109c2131a7110ee2d485af00351096034823887f70fec2fc85fb1b910fee6e885fd1b950fb6248848c860b075c0c84277860a1daa0c5d2011e950146028827703150b3e30a82ce875302ac0548b56871f187453242f786720bda1c3c6310cb10e0619290f086a341fc33d43498c7e35041a3c6310e210d161ba91ee865b0b8c633406580ca1102171c7dd05050b7e6558c9d02e230aa16acc69153e0fb463242c7810a01fc00b429182363a42147c5890881076e2d88719082d068e0ed81a30bd5051e1c88631028d0a1e5d58534850b12d432e427385aa19ba137c3450d2906be21181ae849b13cc7ae42478c7e2fe46a0420181ca005a0dbc2471fc106d60da81b70dcd07ae18c912c834f140c31884770e4a3e520cbc3910441055e2f383b71b3904d61eb8ea70f65030622582e2811f015479f811480bb2eec074821500ba023a059c4f70a1a42045dd80e9069a3a5c0ca80b90166046c0608d850429046625f841281af072c19c8ddd210e304410d40d5814a10ba047c15b034d00be07282908003000406b8675011d000606b808f005e000406a89ff023244d44d14119823223a427889f10c263f5c0ab8fa30efa097406686af1bd214246fc8e270be23c1c22084431316278c1f084ac82333e0c7e489a3131627c47eb8f9d0efa0e1c4f140d581aa046489a89a68233141c16f40d5a26a03544d083850ea503562f8824509e203541b18119050e405414287848233394c14786ef0ed603343758fa281ab141c1b185f1048a1eec06a8329240e1e1437786f103d637847298de903b63fbc1a98285223618b4794820081ab17c43308507048a0c8470085c9014a476c58b8777032e1bdc0788159240e075c189854e8003035c017800113ae035447682a113fd03567e4898f13fe0e0470889e713ea0e1c23a400181ae00bc08c800101aa23a409a89a3131627c416385b6826b37e435b87771f26280206ac00111d2274c06986131f4500061268001134626d44e98215216a27c419f91428003274c7e4898b0f7e28041b78fed1f2a04d43b58de51bc2297406a8000849b13c44e9826f13460e3c7e4898b049a1df47e58a0301d208545dd8111010602d4060426f9f92262c278824d0efa09ca126cde90692389c0e589e28233) (ReplayFast.packedGroup 6 0x1ef400081b3095e350488e901d044e0e146aa827914b105061a88441026a0cec022815b031a0734288843d08f2121c24b80e901de011c07c815d03463b9417d82e90281068e15487cb0981055e0e6823d113a165c2da84a080eb073418983a3047a165c194401d9cc6110407480ef008e03e4859818d06ae000400e80930b7219d4302833f078e055c2f1832b09ae34fc61e8c5100ea2c520abd17903aa09b200ec497088203e4859818d039a398c07480ef008e05241ab80011a82055c33a86050b4e1eec13483c70552068c72780a5046a185c1898619003a0a8c26c901c85470e1435e91fb04d718cc539401d836609ac65b817f026213cc00e896682ff241c1cd88fe82af110407c90b3031a073407480ef008e12e20a0c149000204a40a0817f223a1aa408186f302ae0e141ce82a30ad512e673180010cf21c846ee83070a0212e465b878709b301dc62144b9876232a2257cbff05de2a0a225c7ad12ca0b4c4b943c782821eaa154d15d1e7d01061a8851106b2420475c81ab108e04d4077854b0292056c0238041089619d46ec8ea9078e125c1d184ab055247ac29685da89570d4433a8e41000212ac049912b0b7207543e581b30fe22cc41528b0c88970d448408eb90a2206ac0778047018e01040a483a30cea177c2258327026a0004754849704d6447436087fa88970d448408eb90a2206ac0778047008219d42ef80c71c82112c08189770a3e370c2f387e088970d448408eb90a2206ac07780470cea177c063854b095e063a135c959073625ca0d9c957073625ba023c4f70f86432a020c3511d7214440d5854b026a42047208359000206cc6ec804700821db46884047878624ac29687d6808319e40238041007a00dc65b87cb0c0a44741358787215e2482023c679008e344404983290896183c900855f22c1011e3e5860504ce031c02381432186359449041b383660d621e6c5a709b10b9e6d68dc107d2368216cc2e70afe0b62173cdab0c8a369216cc3d500b235ac3228d6e8403393c73082270a520f0c3e541b386a23ae42a58021026a144442381ab1c8211a433c8ea7067e0cec73a81f903a20b4417582e7090e35040d98e4f1cc2089c29483c30f960f320d9c1f909c206cc6988d071aa633dc2bf84b8836707e42bc820119fa34cc67681b30c12156416c86c30d5a16f43228d2f0c0a34b2100c57903f20804673805907aa1c24368857c840315e427c8d0900b20f543828e570392151c1e1820089f306c42bc86090ab20b643618e7d144e0f542de864500b234143028d0289c332bc6538cb11942327c2bc805907aa1564798870489af178c0a187871d1a32d2260cd41203a18cc26b43cd898213846758ced19f215fc1e68e7d193e1bec78f44e18a1e07242bf8c4d0d8507f60fc81fc86cf187c28e435186a2027c33d435186a213842df435180020d4427c85ab0d621b7c30f836689f300041a891810cd113861a891af0bf61c6c33444af807244721a8c3510b8a185488284ae815b02ac05681a086a30d440be84e10b0e027c2d4839506de0dc41d183130d421bb425b44e786be2a741ce44e182fa13842c384b5096d13860be84b70d4219bc34882d289af2fa415c895682af258c4b2894302ae259a00cc36f0f8e141c00c42d585aa2a7c1fc83ef1b4905ee6188cd102f6333226ac3350f390f6e1f083db098513061008cf90aae33aa100c55b0ab2349a086d15b06ee02f40c8813b0402043225dcd41091f18c4386448d88f611520ebc20b029e2bca086c1d702190b7e60f863917d5075e1bb80b51ee606440eb80611e0505de16f848d02d205dc668448d988a05b461840e181c23c4a23cc4d71e2911de25a839a864f0c9c604800117e211dc57a809f151a0dbc19286330dda308223bcbf10d460002193c001070a0cd48fd8c2085c3171c88642198432457c25d4285800a04cc549421984320afc54981031f063f245d682951709086615f8572820725ec47a810312d641dc3b8868f0c3a0cd425a90f112c1040e4bd8477123a23d433886cd029212d41cd8960804f12d40998621064e0e0c1ae8507236a040c76e86f10de611e4355862f029a1b74347802705c20a142ad821888ef258435188f4888b41fc215443fa09e1f12215c5f70cf10e6e192843e8033173c00c4189970a2dec49e818917010b4e30e84ed0c1906860d08a4706c62934522831f0c660b4a0d0ca450bba0684511839b149e18c428186cd02923e1c3bf8e3108ee29321cdca4d07362924522842b130510fe319838b04df18741c086ed04de1d72215c4b30342288c2ee867514a60c942738e4114850e6e0d08a230bba2914525867514a6177c31985cf1aa2390476a813485a71bb44c141b5897e0e6a0d0c9830d462912087c4a9021d054e0a98b510baa2e9a0a9c5d10b9e2d22082cb81054a2d2206dc5d11495029e52985d51519028e0a8815315bd027e1698001020a027c051866b096e17bc27886870d420c9422240a38146029a04fc0db06ea0e540538511035602dc0c88847101e1b4c04f84aa81b70dd41ca80a70a2206ac05b8191025204141698ddd0da60c4c06d848c820b029c4078105069e123a082c0a7101e14441ca884705a61b4c0d0842b020a027e0eb809f05d506861ba82d3034205f425541a1814e203c28a80fd0e9a190c01f83950a22))) (q (q (ReplayFast.packedGroup 6 0x173c2e88b748037006c0e6804102ae03b402e80d9156103b6076805d855a0172076c05d00360a845a340418082017600d805d126a03b448a81af12d903b602e801b126a390414a894481b3006c0db84f7138603cc68080ed04a62d546fa8b768037006c07c40b789da13c4609401b816e006c0ab800100ba22ec3778de11f0e0974277814c816f000405b8bc309e203e418e8faf0b25006e00d804181f213d43ef86f10d5e010205bc385016e00042a086f11bd203648eb8ae881b30d74283810701f102de02e846506ba0b441c281b702ba055c27b80d901f2392435a800111760c74162871b016e1bbc5d08f1304fa18b423f415d89ea3d748d78a068037017400d88eb1bea25ba00dc05d129623ac0ae814d00ba0e141cc84ef0035057602e836302ba097202ec1cd038e00041c2833523f62bac60984e700ba2dda0e6c19b0299071e1c281c71412141460b41c786c6057415f8a06836f03e418f837f23f619520a6c385029a47ec50381b381f21a8c575414d873227ca0a5c3250c660e04802875f098e451204bc4c709f501467eb80f8808303f40c290d5014a010488780510de237a483b8c1280a30e141b0839d05660c4c595824b01f21cac5e1402986c60e141ce86ef1bc240442838de521521e543788de90d5e47ec5cb84f520ba37c4708906f0aa2186c014828700a205340a580970c5e16f429341af86d603e2056c8fd015a298a0d1c3a9129906760bb8000831b05440a78b1e808301048224189864a09ba0bfc6a301f1055e0ab8a2b01f21a8c4c6415781f22634542815714f6172c366814908ed055e1c2815701f105762818631066a0eb20abc779150903e607c815717b103e632c867517c6057432c80fd17d2111456a8e1509e2173c00c8a6f1f922d7c2ef836d01f237ba0aec15d17b219640bf818d02ba2f6432c818914de027c56a837518aa3e244ab913b171e0e4c786824505d6322c365833d03d205620c6c95716be06341588be8831b05745ec86750cb106261b7815d17b2255c32c8be320e21adc3bb87a102ff19d45f4415d8732055e1c289f323f62f920a0c9fd17b21a8c570412d896a259a092c38509cd04864d2908f15d503467208e4e819f12d44b9402d829e0b141c4832f0ed61dc46f286e10dbe067413a830905b60b7406880cf0c6a0794016812d0d11039e319838b06320b146f086e1094a1b9c336830b0ce608fc0f0405b89ee1d0c0ca915d00b63aea071c61f0009037630e849d200d02ee33a839306e6091478680e70176099411184fd051502ee1c9867506e6039c3808f0d1f92050c05d81210a5a09141ac91eb001e3b8c044814081773c34073800101763f243808143048a0dcc7c1839304ce08b4111828b051210d407180dd06b239340928156824300047c185db0b8617047708121021206dc0abc45b02ed039e12280e682833c34122837304f63dec3ed412f97d21a8c5774105846616e207cc5f91a7503d60418f5e81df18c436a40e7872603ac0fa409b83ae082c5f6407580ea17442e78b0280eb0c9c2ea8b0680830944020905301522a0a00dc90312de3b2c4b14003888201d4010800300360e541cb837d06aa0d341a983510002144407481a5026a026c0738ea7087a065426e849503ee11cc1e180ef0eda03e40fc80f5194632746538ca519420cec0f382d103a21b0c64f855b039103d607a83b081f3024c19f886681eb07448b282fa81df3a9c0ca849701d20004077800100ee32a43de8ccf188605ac17e8d1081df18b43d6844b01de03d447f8deb120d03d676582ff049a093c49c894f014a4122077c901243a259a073c01b034a444a04dc01b034a444c00d80750076010c01a81a501d2000c1ca83970a2211a421e84dd092a07dc04d407580360d4c07780e700e903be1a88511088e108c29f40e780360e541cb83510a2211a407480f5034a063409a8451011a12540fb80e708020cec1948d191a1e33ec2748c3c81cf144400d81a5031a114424a83510ed203d41cb81f7026a1a0c074808d072a11a474c809b986618b424b80010cf2026c07387ca8137000404d80e78c0a44740c7844a813734a42fb83cf0e0e1d4469e8d2119fe310c69c857b041a153200dc01b0a96006c28881af088d01d607787d30319006e00d83510a22390484081ab026a3aa424380750cea026c1bc85b68137125c0a4835b000216dc1bb809b018e350463c863301cd026e3d6817f1602259c4a48295127101d60008679013e0dc41b985df018e01d488e803719de2bfc0d08189020a02ac28f407582861e1c4bb8cbe808f00140978284808302b4829401d92de2a1460991871835006e7b1815d02b60524020835100021444220843d1bb203a407780f9031a137423c90b3008e04d424b8487003a006c049821f00ea026c3e586831cb201140fe88171951026e1d1892680eb0cfc19e80450955006e1a880411ec6056c0ae85111bb2110421e84dd08f204d4243801d01f242cc12880e901de011c0c68357039a01d40ab809b1bba2c4c0a1874b00360ec46a08cb10c8a32b200dc1f906a21104288843d08f2121c0ad818d004204d407c8dd902ba11a410085990472006c01c854719de0b9c0e386c31cfa0b6204dc5111bb2110407c90b306a210f423c848702b6063424b813501d203bc023814906ae050430385c90136) (ReplayFast.packedGroup 6 0xa1e0a185e31961071e6948d21038e34e2142c06702fd0a0e83f816284a309441b28b5284fb0e148fd427b824644ba13bc0b704eb0cfc688427394fe014453e41e583ca30fa138ce5b069a390a137cda11b5a0734638426d9a72079c69042678c7e1bd46a082a1070d093603d867f0d2d033e0678633089509260008b7d04830e14282422187b611020c3c361030d087e16786950bc613146a341eb8262128a08cc0f115c6194c33a89a915f62b6406b8919064a04641208a2e823303c4571865303d62b647c4822102522b04578870109e22b3415d8fd481e3035c48c80f1043d03de1eb811881e32bc41c289a9066a07ac06b89191aaa28bc15682a115662b043988ad909e2164c30c82bb01ee03c40e5824883d707ac06b891915460acc57141eb9546035c48c81eb056e2bea120d18715e1088606b82a5123107ae33a865281af035c5668ad9058a0e2c1118afb03d62acc2e883650576400c18c86330dbe1b94347830d05ba43c40b689a883d7194c7e48a2f0446088457180bb158213d406b8acd03d62b6206bc22315f6194c120824d15c61c0456c8ac120021df46f4829915663f2406b84f5145d09361cc82230cf10906551822315f609041558ab28483088c3298fc9145e090456080bb04422b8a120caa304460a7c57d42238ca609045598fc9145e088c33a8ae28483194c33a8ae315e2194c7fb87710eee1a3c37b82a7154600bc1208a2f1d4613dc24b815513520aec1c08ad8848313444d4423f8366196a111c38504463844566422395b2088c3bb8df120ba18642e4823f09fe029488a8f4715460a6c560423f86260c6c4628aa284471bdc35b853520de0c4c18d80a504962a8a110cafb070a0abc55982b515462bc42e787cd15b22c5c1898315014a092c566421f85722bea106c36f06da0682105c35523361f02100cd2103ca34da0ffc5030c620eb203dc3e500f507f61f283bc83ef0f941e941f587ca0f420f4c3e5079d004e1fa801283cf0fdc00941e587e6004a0f0c4bd0025075e1dc801280e701cc00941d587e2004a0e8c3ef002507361f58012838f0fa400941c187ce004a0dbc3f9002506ce2d08012835f167400940c1893a03020d1cf57087d067e27b8743006a37ca073c4b30025007600e84c70cc6039c3b541898312065631b825c831313dc7b9863f013e058c7c486750bbe053c3198325091241d46a88cd90efe2d6c372833905da0c3c03a81fb19a501de03b801281830884060861d09da0d0c38f8fbe82cf00240b3417f8b12057626d83e2815b068c0564157810601f400b414d889e34e2040c0812059052e0b882110fde336a0a0c0010652219a09cc2830836004a097c4db08a904ae11885b88243063c1938d3b021717f469c40f989b6130a079c69f051e16ca076c425078103661c186aa817b18c41d340b7816e0cdc199832313e102de26a81fe815f1eb43d740a188320b54009405d882e1f2c0094051876e004a020c4b5031100b625b802d0d0e3ea42c3402d8a0e0d44313401d871609ca00dc38b0295004e00e801b1802004c0ab910513f900760168041003a004c0ab8001211e304c6fc896f088a19d460d40418082004c0ab8051140e01747c9405182fe010600e80130242055a00ec01d0082004c0ab91050365007601680410d9a052435886a90026055c33a80f9064a0144222801d026245b2028c01302ae441460d40418d6e1ddc0098fad02ad00b600981570be2441432a40138036004c016805112c600040208b9b1c52006c14b8b6906f613dc73a8195092e3004094861d029603e2028c013003601045cd8bff005a3f245b48ff70ed602cc3818ae080833904009801b0281004e0098041013e04bc50640418cea00b600d86250a7219dc04f864b005a146c1c980410142146407c836d0859010600d8625005a146c1c9809f0c9614e429884f100820eac28c40418a6e05f41b3805d1ff100b601685390036189404f864b0a6e14c42788138805b006c312809f0c9614e4278802d017a13141678655087e348c63d861d0e06109c3b5865e805b1464120851906da1754278801b0c4a027c32580f904ee03ca009c04100361894016851b00260b4429883750bee014405e80b5060a0394085807d0a25014614c8518805b010400d862500260b44298812b0e02146415585948027010428e85390bee173c73b876b0ee21b7c1b38369005a14dc028819f0382004c0574051803618946f0809f0c96404c28d402d808200b4152851a805b010429c85cf1cee006c312809f0c960adc1b4854304e203e401685f08083010406c814d00a202dc7fb91b112963f245aa40af8bbe03b2028c76b029a0364215809f008217dc028891515963f2430f85df015d0536215800101b2027c0a68fc902fe24520a6c42b0002027c7c480410bee177c0bf8aeb156218746a7829905e21c5c55f40f39fee197c30e8b7681db178c7d78d4e81b310ac04f804101b203b41c98f8909e203cc7fb865f0c3a3ebc3528b7681e73154052876b0ee61c4c24084cd1bc23e1407c40ed808210ac04f8ae900ba02de05b865f0c3a304a06cc0d915d244ec5cf40d9854a2afc2788ba10c3a197c02ec76b00a3378402840418b9201047e4837b00ba027c7c485cf12da2ba489d8b9f0726091478686cb19161264175900a80bb006c2e78bfe8083)) (q (ReplayFast.packedGroup 6 0x66067836f201a1dac6f085f70bca179c00c8041074e02f431f8f8702b225048dc8912808300642f385e5019e0dbc80687710d1e061401681350556010448789130e0218cc4858323047e0002020c02d0d9a39040a489410526100c000804112910aae74685e30286075e3c38cc081c30cbc0eb4019819e0e4400c40cf81c2033c4b2802d12b20004366814908ee25ca067c0010732033c4ac429d807e04520c3d115014a41bc35b877703960ddc84d907b1f2637c430c82fb05ea04a418980bf030e259a144c0150b71092631f80bd1a8108760a781e123d90816788847c833345740cc4191897e0c8206ac46308ba04a426780d50321062610e80150d3d05664bb85df1aa104ee016809f1f1204a40008189027618741448912827700b400081890cea040c7c4813b18aa027c27b8371028e0e9c3d990cd035e08140ac83e10452024c2dc805c84530dc419c8ddd0396086c7728f96840b00b427b87b32192177c5ef89771c96352c2dc80151c4616cc2c28892831300b400086750206027c48c895b0a0e13dc192863303123e143d9877f03c206bc7ac41d19d12346a03ac21100e907362ba8d8a837f042421c86070241054e012821100f500562ae8d3b0b5a005433c414b831e041a00ac14b0aba16b42af8563002a0dc40e6861f1a7d052e2ae8563002a16b433c8f970aba157c2d686790ac633bc0df80150a5614a40a583a3039a0e4c74e81d10bce054a0e8cdc705ae36020e6c67910022d6a0dfc0150ac6157c2d681cd037e16b400a855f05a2038c6c141cd8b5a00542b1855f037e157c2b18cef05ae34fa0dfc0050297086c6ee8678824b09246904049824a31b2017c059076900560178563046615841518cef045215742af85ad0b5e14b42a381f9009206fc0a58c6b18ce15dc22b86c90dfe0efc00a86768297012403980131ad236cc2bb86c31bda145c6da843919321a142c08e171b7101260398d971b36318c6b3857704aa1b0c3648ded0d36145c6ce8439192e1a14024858101ce36842f4814a80e701cc6cb8c6303a2364a039c073002607346d1407398ca0704633402f805e158c67781f90466158415185af0aba02e42bb86c31cfa000403984c281730a746cd407388d208a411985610b5e01cc6328c5700b202e2039c4690b5e08cc2b0822900e602e46944125856e3672017c5af005e148c262402f84661584114855d0b5a16bc142802f0f620a340898d3b078a049408185f91b3904961198113078a00b400a8946805f10c426140158b5e01440178125002a16b433c41bf98de004c6db40158a1608cc189855d0abe16b42d7852b0a520ce400a820506e61e440df809f0bea0c442198d3b078a173c08141bf800206fc03b8c6b18de173c07141bf9d1a256c4a787870991005600085630ac215742af8015018e095c614807712ee06fc497401598aa3e2400a8f68824b16bc1198248805f00bc2d68125067219f2092c1250b5e08cc2b0855d0abe00bc34a8dc5055e17e43b38dc6805f04942d782330aba00bc2e7829c805f04942d782330aba00bc0898439054f17e469e402f846631ac14e8013005d0a766d381cd18d5092662181cd1a51075e0f0861f08b1049609285ad0b5e0144119856108e609bc3198bf682ff038c15741258b5a16bc02881d704660c4c2b181f9024a109c677811301d203ac57d8bad071a19dc07e82550aee2e143638fc90db22a4c12782c0824b16bc119855d024a004c63541258aba16bc2d68677005f08cc6d98523022600bc0bf411d872217fa083c24916d5038648b850712e600047d4895881730f542c18c57039a359a013c0e1057e041c013907f09ee3dcc05c8b7f16b22ad47408b4c8173038408384f71ee6009c2fb85df1d46142c71780b920fe3b6c2f1811d0212039414e84c3023e0aac092863f0a66083c15391dd08750a9e1e087fa841f3afc80f874900b904965528b3516322c3c1b287c6823b13dc01385f701c23b6c089811d001e00bc03f80611cbe0ab208ec0e109ee3b6c75181130002041c7b980270bee177c1ba907f1c5e0a74261811d1a8a10441a287fb19de1cdc7928359073e083c5528189163d041e751871701d6130c0f18d45056a0cf2070c42b004f009c092800101c219d4605847717b9038627b8107214604ec09e8027024a00040a480e10cea2b940a78bdc852b401426383a4820f04940138107000212d401381250cea0a9c5e0813300362f72083c6751815009e0008363004e02cc5d48e4101ae141c0838bf2816709040004027857e13dc7b9800101fa0a545ac8b83004e02cc55a42bf856a0afc75142218112439a092c22115fa027c60784f71ee62e1c0008bfb063a0492110cc2509ee3dcc5c380010442303c0c481828443141c07e835f004e0cd40029173056a179475180e5044104960928326857f078c26142b7839a36a215ac4f702a90ace0e68cdc855f36ac63781cd1b3d0ab62dc81c6854f2f043108c0a854733bc224803118c50a860ea8c428343357c64140db814a063a053c0a70342174c06d429f889a2dcc2e885d5064d09b61368c4283cb311c0f28c4485333d5c788811482cf04240b3427384e6118c53f4201840234e214bc351052d08fe0f0823e852f19a42fd86a30c8d0a3e33086290d46185200ec6330c3e0da400e4289896a006a125cd710495) (ReplayFast.packedGroup 6 0x4091c0e50203178c08040e581fa061400e82e705ba086414f404d809a0014023813305ba23c2026c11301fa17f40728cef1a7e0a9c69c80250a7610e4026804f19f904860fc811301b234ec07e80e319de0a9c0128439009e34a2082c11301fa33bc15380250872013c65c40d981fa17dc06c8113020a0ffc2058607056e0484728833b0441009601285770d8a054a090c5e31e7a3cbc1a082811bee3a246bc81cd1ac104160828107856e0d041408d10820b076c08940f3995203960ba8d1081b30adc19d81910bc631248aa87a2817303ac32b409d808223da048c1d51859023e2c4810c80cf00040f08d3680cb16140864015801e09a2009c1e50026079c0db8d228017002c03285b9002a03ca032c00b02260b142218111013a00cc0078065019211040898061058a110c088809d0066005c0488067011e073c2618485059a06e2047c2c5210e014c0d6848502c5019e089811100661104030809100ce421c33c8ddd0285019e0e5814280cb003c3fd800b0882044c03082c50886044404e8033002e3b3415a850d0bc6001477985330002130c07181b9040a060c18b8d828017019c00580498532071a005c23f00161434086858b0b72037c075806500ce03a4007808f014e02e4052810901920124083803d064e08d41898339053e1d6412740b9822a063c399825704f22d22047c00b08ce143403280670002003c05c8d5102121ccc082818b05f20a3c0d08649198d019e15587490016019406f82ab001e0a140338529011e001c1e4850d019206fc08a408f85560394097400b81ca0b14155800b09ba047c246843c80171a0c06f82c50556003c04780350212002c3a481270241023e341811500121d24261805d08ce11fa032c0df01ca0aac007808f002e019406c8123023e1d2434182c5023e0174093c4671cf1012602485f90171048e00780e501b2023c03280df002e0b1415580531eaa03e421e805d09ba16e409381cb045e0d4c707814080a7014c26140d9821209a47aa812b0241023e003808e80cb039406f82ab001e002c00b81230e92019406c85b90ede02e40ae81070bf201220aec2470a9d041e710817e81b3068c02e4065821209a47678f55038d003e007860500ca413c0e3406584023bd4000815d001e0adc10082ab0c0a413c0eb81c70b92125c241847b083a108c1f084db07be2eec088811300ca02940388157020e0b7407d8533059a18640948fa501b2344458b84f10cbe1dc438f833504e5036658b824b145a0d8c19a80d8820f044c0888033014a172424980c904a607bc0838251044e1e8c69f4227870a089c2828bca844f15043788de923a907be27881ef00a2035c69f87a306c60e0c6ab849b176d07be278842f0e261dcc1ee866482bb413c00786010c0a0adc10082c5055608ec261815d038e0f840f7826d1dde4574046803701260b6412d8271051a124c3d6822705f2135a12dc3e103de099c3d8825a84cf0f842b8425b921e250c4a483830a0908ee10082ab001e181482781c709b6075e261820082bb071c0d5814d072e099c124414d9b120f7c033400fa09e003a036ceb50355003e00787ff021a071a007c7ff001e177a033c06702b9003e33c810d04020b141558cd5001e02ec16e834b00da044c2218065075e00041148143029a04060718047198101b6072815c80cb0184272809109b63c82007c00f01260434827826c801f33541b9810d04020aac080806500da0f8c11c823b001e096c1cf8de680cb136c21883191d560194346410186e60804155806109ca3bbc26d915d03323b9411481011d1a075a100d04f062a08020b0c1611cf5004e0f28d4300263492105c34d04150c662ed869d0fed0c5630287ff0219039e02880e71b2d0c4615b8e2280f301e42c781128383070469b430f859e0c1420983cb08e6122a05ec269017901ce20a8072861b0dfc3bc424b94fa10a4125845e804f08cc100401d804e007215ac2b5003903de07b801c8323064400e430b8f9e0072184c78d0039067e0cf801c817702ec00e405b80b600720dac1b500390c1e3db801c860b3ecc00e42ff89a6007209ac13500390b0e161801c85f7173400e42f58f660072175c30700390b9e7c4801c85cb315400e42dd9f92007216dc73900390b663a1801c85af1cbc00e42d59e1e0072167c50900390b16290801c858312fc00e42bf8a16007215bc67500390ab6292801c8557148c00e429d89ee00720e0cd290382348214bc76700b906f60de8490852b0eec37e81528527007401d811b1b0a1ecc27b80ca851f063c10441a1996606841044247867219e210fce750039080e7e7801c82b300c42ad81fc821b16e400a85b281ab1ffc791402d840646545a7401d8cf603541a8868b0c560074314838b0c660c9408c835102b200b430e9105096a0a5c14a810d0bd50356000829d052e1a8c327867b02b200b4351865d09e2091c1ba861d096a087c08685ed052617543b587710ee60b9438f871300a2035210fc24706a20a3c10f91d705ca1daa14ec6a3220a193a149c5ed1fee197211fc76f02fb00e414e415982fa178c34a8d3e8297159c74940bd84ae052a020c019020619d401640198032033c279836f0b9e37bc80687710e3e1dac6f080411c26132c800800112b6187425a813108c10106020838b224101064a08e411225)))) (q (q (ReplayFast.packedGroup 6 0x1fc0448009056e000401082b51a6e09d4005808502f205cc65480cb199d00860058089020d002600f8c430012002c044807f004a0084033800b05823444667833f067a063475282b502322884552848f01b9008601080258016019c04482c10c7e350419b848e8043002c6888411042634e41038cef1dfa0254741400980123444005800900420b040448283016d008e05b873502c5008603384750201002600582c1003e34a401084111cc2008c08f8009004a14f2004c00b0582008c08f84110012009608a806503b9002600584111cc2315c02c85830816318c67782a3022a00240c840238016104408a800b045e07e42088e6118ae0004005841108160a8c67780590b06318c004c113001230b4011870503e9008e2ad8e3b1cae418c0fe40218016008400582c1023e42040b140218112017408a906700d1007e694800b00e2008c03a8113022a008401e805d004a419c0d2801f00d2026412c8f00807b01c408a8e61009e08bc01e8f4303ba09641cf833e809f01c467f8583009e002c07e84490a7a0932010c021199d01d603880a100e615840be83ca80cb0964867402580160b040b140238002008466780710226045400480f280430084000816f1a2100860388021042233bc7af802300420844677807100ce05a4012402380420844677814900e202847a7819c804301940108449004601c4012cca905da0092033c1910015019600081711a6e01c408a81691a5232a4052800b0582013c07e807b0d32395c71d803b00ca01340a181450b92419c0ef801d022e3484677847108de156c14a81b103fa13ac340841f0ea9019600582d105e20bb467783a10392156c2ac8dbf0816367a029d04b0c0d0126089800b09620b6a005c06701c6012405e807d055601d402980790172002a029c0bd01c6067c033800f00020aac02480f9022201d47668083090a0344064800b0c0e08ac3dc8e250216014c05f8d410f6206b45c68b931d96295a029c06701a202f4071819f02ae003c03e8049090a020c15580f90222032403a800b0c0e1ee4029814305a208cc11585f703f203f43d88d1700ca33a2068c0bd01c6067c0ab80670306003c15580d109be108402480751d9a01f40aa85e3001614cc1e68606833f02f403382ab0092034406f842300ea110a05ec19f0092044c0ea806680cb155412a82bd0dae0712024c067017a0124032800a817b0a640e381a703b6069c0718231056e181414c80bc834f0a6409240e3834e16e407181d70352076e084890c8353069c2dc81d7056e181414c81a9006e02f20ebc299024a038e03381a701c607561558284834f019c15584c30532071c26d80e2833f0a6413640d1859e03420b5c63f19e612ea0a5cf55029609a2019c0070066067a0a6c4850299010602088fe826f19046a140b3826604dc4bf406f856e02cc037838b15a504c630f8e271efe043a06bc631034e03040b586ec80df0adc059806f15ca0b3c1838a2909ea019c4d181d50ed61dc46f0871f01ae187425a813108c2132c1fe41d5856e02cc0378ae5059e0c1c5148f9315c501be15b80b31f961df438e89a300de28a40f58ae280df0adc0598fcb0efa37a416e806e816702cc06b41cf84fa073a014c0d718162a3c4668331005100b60fc83410059074e0e780d722be302a0e7d1051502051c514411f823e0cfa082c0a1058204120e6c261067207345318a710e362a220e6d181220a2f2a0dfcf6f04d106e61b98720836f20cc77741ad86060c0466541a3824a023c13641a18c62129a0ccc37304160e8a0c9c61f071d05d60ba890680b7016c01a889d152e36220c1c4510985034626180668133419c01f81130132018c00482b501923a84496406983060b0402690650a52074c11c806901a2058a0c1c4c3090a3d5c02e417f856e04540bf833b047905fe0ef804d1eaa04e20bac9671dfe253a09fc33303fd0396157876f01c9010e1eb80a1082a010c0f840c3872e091409f8f47123e030c2f9415d86de35ea0a9cd29054234e20a0c6cf1ddd04be0988a248147028c5fd814f15f9049e0948202803b007412e4123807e010c16c412199b60acc61b411d853a047208fc39502c5047617383750d9e0662085c373011208c4119800f1f2d041662f8d7703aa35f2048c091197904060798c4281eb0afc21e4091812232e2072cdbf1a66075462440e38226044403089b681b32c9c59a8925154102e63ad800f0c0d01d603084310eb501361608d3b003e0224208804d0bc601d42fe8dbe80eb3a24000859f066e17dc33c907f05760474374404d803e02241608191009a0adc2f18341050201d46c187a31d1218745e7892505362e2c111407585020d042a2404d83220014197801f0112038c2f1833d1b05007e06c8d3b003e310c0268143053a0b740c9807519dd013606c80011a760b04091801f0226036469d82a70172042a025c5e301c630ba00fcc430002007c07a8025009608bc079404b8582007c07a8025022603640008d3b0096394400084390ff60402025c11301ca394421c87fa804b044c0a18145023e0a7416e820e803f04840fc8113022a036469d82c101fa013401d801f020a17f467780250096013c670840519b904160a182dd058200740c280011a7603f410c85e3053e0bac05183470c7e3392026c0d9000234ec02681050582) (q (ReplayFast.packedGroup 6 0x14400c890680cb36846c98d670c6626c202dc009000e033c08185cf1b7501160048007008a00ec08181af009a0004242808f1d4a338404e814f008100ee0038009020606bc02682e705ca04ec01d85e31d1a04746df808f01c901160048007009a00040678103008a13c40d7801901c2014e483813b129d01160038009001e000406781031a7625dc0d780e705f6398c022805280b3125c10f405780a2348202ac007074e12a431889110c3e04dc6a34053800e1e1c0038e8d0bc6050c662404f8012068a026c0090cf1008e01181ec807b0b0404040338046195a00bc017062100b61608f0a80530b04762402780462902010c0231679005e00b82888037008c2dc40178b5a008a004c007000200a414e801b056e00245ed802704ba0bd400b8033152e0234030890d05f6071a00bc2bf000e0adc014829d0002006c004802117b6009c12e82f500ee18741568017189211ec1ed84ad0bc5009e06b8027018100a600d82b7005200244f8402980360adc0048a6d220a2f6a013c35b024d006e004801b0002009c1208a72804f0084000800905c21a9c5f54025800e031a00dc001000e0cd41b1801b057e008414e82ad092e00241608077070a0d8c19a839923f61aac09482ff067615945db4021800e002447382b70f5a25541c291fb12b5006e0ff825c80130adc004401782a600b40924009800e0654319801b002e00046a0831f004611cc004802107ae078403b83c31a26009c6224021804200f43ea830e80430f0c0e0400980363504239831f06fe125c160906b0042166c004402182a63a140e340178002001c124801b063e0dfc0108017096a0b4c3338024802f001c1b1831f0046241c00b8a9905de1bc42e486af030e0602010c2bf000e006c1b1829d055a125c02780291aae03c40298e8d06f20bfc200813d057e001c14e82f500b60ab40a681bb000601340104053863e025c306404f861a006e003804f11d202bc09689670c3a18cc00d86ed200e04a41ad82031201013e0008633000e008c0298d410c7e11cc71e86a302320154160803d05aa16ec6028a7f0676435c1318b6d0b92072c0279115214e030c303829301d901560f080771a6e0afc0038487035636241a9834d1a7e310c3d182e9152d014e6a091650c3a34fa027c007057e06ac1aa834d06a6362401181cb09c63d04404911d007601b2026c149007a01ac3b784c30242121c137401f800e007a024d18100922a4c54485cf05a2064c2f18d4f0ffe335413587e68093188c09982d1050d00f62d8802280630dc417b402f816604ba016c12303e100ae0078d3a8053001c1964025800e3c22011c2b704ed008616084310f4e017200fc2a90119005e003817511dd002e1c881b4800f005c0108007053a008c0058001003e0adc155806f005204e404481d300020cd48af81cf004900a60058021056e001c00f82ab00de0e4400b829d0002180c0248ea7019a10240e9802914ba37943778363073900a608a800106261e3c0b3817a802f008c010800b026a180c07b400986c6070a003c00b057e0ab400384050011001e15f82ad0056008400582f50046078c00b8007010a015414b802900a6454a015c2bf0016037c21190e30225005e00582bf055a005c0148407001100a6011800b022610cc20b40178016078c00b8021057e0adc15680011fea00a407a8607080e0f6408a802b0192124c0aa802f03e60cac1a0802d03a100be15f82ad001603d4203817f004100ae07d85d90bae06f2014c2bf0042002c0f18017056e0ab417a80230002007c300804d056a2d0414b808900560324106818f01b2169419b813f04fa00a2015c2b7057e0ddc26f821708a60cfc2b640238042002c15f81e302fa3d5475083cb0ac2159c3038023055a10340268113022a0ad406f8435002e0324769892c804705f400583cb0ac20aac01183d7061d008e0be83cb0a5a14a431d82ab0ac23a8417140218042002c16083d7026a0c241828f3301d63b52010c679003e058c015802f004200c41a4863f009e338c01181d9007a0294058826901dd013e000801f01361acc01181d90c62015c05280b102961b52018c63f0042000400f8f550062013c6a08057803e000404d80db0045013e7aa863f19c6008c052818f007b18c434940318c7e028c1a38ce2805f002c0158089057e177c77287ff19aa035405d80b5108618ec66f82c70092042401782c902d6097c2b4839f0bb63bec2038436805f002c044833d033100ae0108349022a029431f8d41004707640008b170b9e441416f40218016078c15f829d05ba0c1c0aa85df0099007e0058215177603a4840830b0112047c0118d1080231644017400980020024694800b007a015c00884130142022400f817308da34440b68ca91a7207a42b7870519de395c0158c790aa6087a00fc0091a6d00460048d371a5200f402b81490002007c005817308da34440b68c43195207a4010840f1e9e1c146908cef1c7600442ad803103fa33fc22b853b1a7d00f6667800905ae0024005801f188602240428021007a0c140058f3303da0c3a01ec0e902c5004669480590016160c01e81f70e121b442078001009e12d42358cdb03f60042027c03d1a52000425a80590016160c0fb87051c76103c02781591b41013e005808903d900f62548000804b00a459c40218016) (ReplayFast.packedGroup 5 0x16002804d013e0022002c04d0e6a027c2808011000a01dc01b802b002a0072015d14100990016008804d072a021c6ee801103f2013439a809f0a020e54002801d06e60e8c0e6807d14ca297c116804d06e63a94132808d02b6127c045401d809a027c0338085014231f2008c04d0e6a01bc7528097007214bc72080f7006604d2007c08f0312000a005c00b001e00048af829d0021006614e82f480230bd400e400f8002066c00b800f08d2054462180af199d003e02c80250156162c00d81f9002e002c00c8011001e0132008c017136200440a78389043a01ac8ba4019811e34a2007c2e705ca006461d400b800200ec005800100b2003c0cd8045004a006c0c480ab0b16005c015809d014e00241d98049028629543d8807f185501160128e6300b6015c0228a7c80b7011453f40598002003c351805a804b06bc69c400f801e0614012800118f201a403686a316c1003e0078001001600ee8af808a801f000405b800f0076003c05b910500fa301201dc0170076022435886a9043a0162007c00106e606140078e59003e02a4058401f802e310a007c04f030a02a405a81c700c2003c00f40b5814a02d205bc399009901262e782088013002402440b5801206e2058c009037d001e00381b6815f001c0b0408f8012023a056c0070239012e004804a8157002408640a9800e1fca053c00904510296004812a80ef001c54b401780ee005a051c0071ddd028600380ac808f0024023409d8012029a04dc0090315026600487fe812f001c6064095800e057a049c0072379023615f87268117001c12e40899bf2005a042c00916b5020e88e80168103001c8be407f800e455a03ed187002d01ee00382fc80f3001c74c4075800e022a037c007012501b6054801680d7034c00b40698156005a033c0090bbd019600380c480b70024179405980122f8202ac00915bd0016004800480a7002451a40518562005a022c2b9002d01061528016807700241934019800e002404981410452184200bc007002e000401d84a9074e002c0048007008201340818019007623dc14e805880830024003804d02060064000803b096a027c483403b8012001c0268001019e040c27885cf003200ec483861d0cbe1dc43478381008100ee0048007019e040c2e7804d09e2005c000829d013e0b9c09d81291d1a197c3b8868f043e0b041d3810f032d005e0048007002e0e9c0268001019e040c278803b003204c4029403b8012001c0818017074e06bc261804d0002127c0a38041000e0134000809f0276015200bc009000e11a402680cf020606bc007803b008a016c00b810d0036398c2c581f900ca))) (q (q (ReplayFast.packedGroup 4 0x1cd4031816500160014006c2c10085002e0268ea502361cd4031809f000a0a440b2800f00ba12140094007802e07840d781b3004e05740104005800e005400c801d000a001c00a80870196085c01640058016001c00a82c1000a046400e804d001a0b9c011801100620ce417c80ff06a60b2c0e58733044a10dc02880411c2e0a2c554401d8102001c002801d001244bc1609090803b007400a4023801601341738005023212d40068024803b002c026801d05ce001408c84b5001a001c1608023004b0aec0178cc280470204002804d001a44bc1b88007004600e417482cb007a18f2011c023000a020489780070582007403a806107da16340058005023212d402682e7002202641fd401d800a001c01a809706160022006c00d000e005413f860b240603da00ac63f001b0014004800705824244002800704f600a2004c6b300160682003c06f009a001c17382e5069e02b46ee80a30672003402f8009046e072c0324009814a026c10d40078016001408c80110012001c00a8313004a02ac052920105f2441451240158016001408c8011001201bc0268015144a187419c80250136346a00ac00b000a04640f0807102b900460058005220a014a004c00b000e001408c81e105a20cbc05986210bc6330c65a807b198a06bc029870f00a9) (ReplayFast.packedGroup 2 0xe546ee801a801f005c0028c46800701340048ea5001a121400b8005035e000c0c48c688013003400280090582007a006c04d00160b9c006800502ee0254041400d809a0e544378735000a002c0bb82e70106024c03c803f02ca01cc09c82c3011d002e00580050d06013a005c005001a00240268ea50236)) (q (ReplayFast.packedGroup 1 0x3a94006800b000a12140018007009600440484007800601340048ea5001a1214243800b05ce001402380111a82003c326800706720412008c04d0012) (ReplayFast.packedGroup 0 0x400680030582090c0454003801a130c00b804d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23955 : (runProg 6 (evenMask 217) (s23955,get4 s23955 0) p23955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h63 h64 h76 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s23955 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4156 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R (R Z5005 u76 76) u106 106),Z993,Z993⟩,⟨Z1847,(R Z5710 u106 106),Z1847,Z1847⟩,(R u128 Z2868 128)⟩,⟨⟨Z177,Z4451,Z177,Z177⟩,⟨Z1186,Z5142,Z1186,Z1186⟩,⟨Z2222,Z6956,Z2222,Z2222⟩,Z3319⟩,⟨⟨(R u24 Z356 24),Z4757,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1369,Z5316,Z1369,Z1369⟩,⟨(R u45 Z2386 45),(R (R Z7416 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3641⟩,⟨⟨(R Z590 u16 16),(R Z4905 u76 76),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5477 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),(R (R Z7708 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3885⟩⟩,⟨⟨⟨Z35,Z4211,Z35,Z35⟩,⟨Z1009,Z5057,Z1009,Z1009⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5798 u102 102) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z233 65),(R Z4526 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1209 24),(R Z5199 u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2247,(R (R Z7189 u16 16) u80 80),Z2247,Z2247⟩,Z3399⟩,⟨⟨(R u65 Z446 65),Z4785,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,(R Z5358 u91 91),Z1421,Z1421⟩,⟨(R u128 Z2467 128),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3712⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4925 u76 76) u91 91),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u128 Z1645 128),(R Z5544 u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u60 Z2648 60),(R (R Z7746 u40 40) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4270,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z5084,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6784 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨Z294,(R (R Z4594 u102 102) u106 106),Z294,Z294⟩,⟨(R u24 Z1227 24),(R Z5228 u106 106),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7269 u40 40) u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3467⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4814 u91 91),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5408,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩,⟨⟨Z883,(R Z4955 u76 76),Z883,Z883⟩,⟨Z1754,Z5602,Z1754,Z1754⟩,⟨(R u113 Z2713 113),(R (R Z7806 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4376 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨Z2159,Z6833,Z2159,Z2159⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z331,(R Z4736 u76 76),Z331,Z331⟩,⟨Z1333,Z5258,Z1333,Z1333⟩,⟨Z2329,(R (R Z7371 u40 40) u104 104),Z2329,Z2329⟩,Z3572⟩,⟨⟨(R Z560 u76 76),(R Z4845 u91 91),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z5445 u91 91) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2551 113),Z7519,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3860⟩,⟨⟨Z936,(R (R Z4979 u76 76) u91 91),Z936,Z936⟩,⟨(R u103 Z1809 103),(R Z5659 u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2785 u102 102) u126 126),(R Z4107 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4170,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R Z5015 u76 76),Z997,Z997⟩,⟨Z1854,(R Z5721 u102 102),Z1854,Z1854⟩,(R u49 Z2895 49)⟩,⟨⟨Z186,(R Z4476 u91 91),Z186,Z186⟩,⟨(R Z1195 u88 88),(R (R Z5158 u102 102) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2235,(R (R Z7053 u16 16) u80 80),Z2235,Z2235⟩,Z3325⟩,⟨⟨Z380,Z4763,Z380,Z380⟩,⟨Z1381,Z5327,Z1381,Z1381⟩,⟨(R u109 Z2409 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3651⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4909 u76 76) u91 91),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R Z5509 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),Z7716,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3979⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4219 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,Z5062,Z1024,Z1024⟩,⟨(R Z1945 u40 40),(R (R Z6723 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z261,Z4534,Z261,Z261⟩,⟨(R u24 Z1213 24),Z5208,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u60 Z2252 60),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3434⟩,⟨⟨Z459,(R Z4790 u102 102),Z459,Z459⟩,⟨(R u60 Z1426 60),Z5368,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4930 u76 76) u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,(R (R Z7772 u40 40) u104 104),Z2664,Z2664⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4314,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z5092,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,(R (R Z6790 u16 16) u80 80),Z2083,Z2083⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z298 u102 102),(R Z4603 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1286 93),Z5236,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2298 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3495⟩,⟨⟨Z512,(R Z4819 u106 106),Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z5422 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3767⟩,⟨⟨Z907,(R Z4960 u76 76),Z907,Z907⟩,⟨(R Z1762 u106 106),Z5613,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2734,Z7818,Z2734,Z2734⟩,(R (R Z4085 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4386 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z5122,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2189,(R (R Z6857 u40 40) u104 104),Z2189,Z2189⟩,(R u63 Z3229 63)⟩,⟨⟨(R u103 Z335 103),(R Z4740 u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1344,(R Z5268 u102 102),Z1344,Z1344⟩,⟨(R u45 Z2333 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3591⟩,⟨⟨Z567,Z4854,Z567,Z567⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5454,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2555 113),(R (R Z7605 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3868⟩,⟨⟨Z968,(R (R Z4984 u76 76) u106 106),Z968,Z968⟩,⟨Z1821,(R Z5668 u91 91),Z1821,Z1821⟩,(R Z2810 u39 39),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4190,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),(R (R Z5023 u76 76) u102 102),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1864,Z5743,Z1864,Z1864⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z191 u76 76),(R Z4491 u91 91),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1199 u88 88),(R Z5173 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2239,(R (R Z7077 u16 16) u80 80),Z2239,Z2239⟩,Z3337⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4771,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1385,Z5335,Z1385,Z1385⟩,⟨(R u109 Z2421 109),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3672⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4914 u76 76) u106 106),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5523 u91 91) u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2614 113),Z7730,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4231,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z5067,Z1031,Z1031⟩,⟨(R u103 Z2015 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z267,(R Z4555 u102 102),Z267,Z267⟩,⟨(R u24 Z1217 24),Z5212,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u60 Z2256 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3454⟩,⟨⟨Z472,(R Z4801 u91 91),Z472,Z472⟩,⟨Z1430,Z5378,Z1430,Z1430⟩,⟨(R u113 Z2510 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4939 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5573,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2673,(R (R Z7797 u40 40) u104 104),Z2673,Z2673⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4334 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z6803,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3066 60)⟩,⟨⟨Z305,(R Z4652 u106 106),Z305,Z305⟩,⟨Z1307,Z5243,Z1307,Z1307⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7300 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3506⟩,⟨⟨Z519,Z4833,Z519,Z519⟩,⟨(R u93 Z1486 93),Z5427,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3799⟩,⟨⟨Z923,(R (R Z4967 u76 76) u91 91),Z923,Z923⟩,⟨(R Z1788 u39 39),(R Z5633 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 Z2749 62),Z7823,(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R (R Z4095 u76 76) u106 106)⟩⟩,⟨⟨⟨Z141,Z4406,Z141,Z141⟩,⟨Z1148,(R (R Z5129 u91 91) u102 102),Z1148,Z1148⟩,⟨Z2207,(R (R Z6861 u40 40) u104 104),Z2207,Z2207⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z342 103),(R Z4745 u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1349,(R (R Z5278 u102 102) u106 106),Z1349,Z1349⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7404 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3615⟩,⟨⟨Z574,Z4863,Z574,Z574⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2574,Z7612,Z2574,Z2574⟩,Z3876⟩,⟨⟨(R Z984 u91 91),(R (R Z4991 u76 76) u91 91),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1828,(R (R Z5676 u91 91) u102 102),Z1828,Z1828⟩,(R u103 Z2823 103),(R Z4142 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4202,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R (R Z5037 u76 76) u106 106),Z1005,Z1005⟩,⟨(R Z1869 u104 104),(R Z5769 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2946⟩,⟨⟨(R u65 Z221 65),(R Z4498 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),Z5194,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2243,(R (R Z7145 u40 40) u104 104),Z2243,Z2243⟩,Z3352⟩,⟨⟨(R u1 Z408 1),(R Z4777 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),Z5346,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7440 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3706⟩,⟨⟨(R Z722 u77 77),(R Z4921 u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1606,(R Z5528 u91 91),Z1606,Z1606⟩,⟨Z2626,(R (R Z7742 u40 40) u104 104),Z2626,Z2626⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4254,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),(R Z5079 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u63 Z3018 63)⟩,⟨⟨Z284,Z4567,Z284,Z284⟩,⟨(R u24 Z1221 24),Z5222,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2260,(R (R Z7257 u40 40) u104 104),Z2260,Z2260⟩,Z3460⟩,⟨⟨Z483,(R Z4806 u106 106),Z483,Z483⟩,⟨Z1450,(R Z5397 u106 106),Z1450,Z1450⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4946 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,(R Z5593 u91 91),Z1725,Z1725⟩,⟨(R Z2679 u124 124),(R (R Z7801 u40 40) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4351,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,Z5105,Z1127,Z1127⟩,⟨Z2151,Z6811,Z2151,Z2151⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z323 u39 39),Z4675,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1327,(R (R Z5251 u91 91) u106 106),Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z7351,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3547⟩,⟨⟨Z536,(R (R Z4840 u91 91) u102 102),Z536,Z536⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5437,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2531 49),Z7495,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3830⟩,⟨⟨Z930,(R (R Z4972 u76 76) u106 106),Z930,Z930⟩,⟨(R u103 Z1797 103),(R Z5653 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2773,(R Z4101 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z4434 u102 102),Z162,Z162⟩,⟨(R u24 Z1155 24),(R Z5134 u91 91),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2215,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z2215,Z2215⟩,(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R u103 Z346 103),Z4752,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1357,(R Z5293 u106 106),Z1357,Z1357⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R Z7408 u16 16) u80 80),(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,Z3620⟩,⟨⟨Z581,(R Z4884 u106 106),Z581,Z581⟩,⟨(R u93 Z1532 93),Z5468,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2586 49),Z7702,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3880⟩,⟨⟨Z989,(R (R Z4997 u76 76) u91 91),Z989,Z989⟩,⟨Z1838,(R Z5693 u91 91),Z1838,Z1838⟩,(R u24 Z2844 24),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4162 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z994 24),(R Z5006 u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1848,Z5712,Z1848,Z1848⟩,(R u128 Z2871 128)⟩,⟨⟨Z179,Z4454,Z179,Z179⟩,⟨Z1190,(R Z5148 u102 102),Z1190,Z1190⟩,⟨Z2223,(R (R Z6984 u40 40) u104 104),Z2223,Z2223⟩,Z3320⟩,⟨⟨(R u24 Z359 24),Z4758,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1370,(R Z5318 u102 102),Z1370,Z1370⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7417 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3642⟩,⟨⟨(R Z591 u16 16),(R Z4906 u76 76),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5488 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),(R (R Z7709 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4215,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1017,Z5058,Z1017,Z1017⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5838 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z244 u77 77),(R Z4527 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1210 24),(R Z5201 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u60 Z2248 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3417⟩,⟨⟨(R u65 Z447 65),(R Z4787 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1422 60),(R Z5359 u91 91),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u128 Z2473 128),(R (R Z7446 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3713⟩,⟨⟨(R Z750 u13 13),(R Z4926 u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5546,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2651,(R (R Z7769 u40 40) u104 104),Z2651,Z2651⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4276,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,Z5088,Z1065,Z1065⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨(R Z295 u102 102),(R (R Z4595 u102 102) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1254,Z5229,Z1254,Z1254⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7275,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3488⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4815,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1468 29),(R Z5419 u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2519 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨Z894,(R Z4956 u76 76),Z894,Z894⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5608 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2714 113),(R (R Z7808 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4079 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4378,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R Z5118 u102 102),Z1141,Z1141⟩,⟨Z2160,(R (R Z6840 u40 40) u104 104),Z2160,Z2160⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z332,(R Z4737 u76 76),Z332,Z332⟩,⟨Z1335,(R Z5261 u106 106),Z1335,Z1335⟩,⟨(R u45 Z2330 45),(R (R Z7375 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3574⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4849,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5448 u91 91),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2552 113),Z7564,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3861⟩,⟨⟨Z941,(R Z4980 u76 76),Z941,Z941⟩,⟨Z1815,(R (R Z5663 u91 91) u102 102),Z1815,Z1815⟩,(R (R Z2786 u102 102) u126 126),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4171,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R Z5016 u76 76),Z998,Z998⟩,⟨Z1858,(R Z5732 u106 106),Z1858,Z1858⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z188 u76 76),(R (R Z4477 u91 91) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1196 u88 88),(R Z5159 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2236,(R (R Z7071 u16 16) u80 80),Z2236,Z2236⟩,Z3328⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4768,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1382,Z5329,Z1382,Z1382⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3652⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4910 u76 76),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5514 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2605 113),Z7720,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4220 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5063,Z1025,Z1025⟩,⟨(R Z1946 u40 40),(R (R Z6749 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z262,Z4535,Z262,Z262⟩,⟨(R u24 Z1214 24),Z5209,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2253,(R (R Z7195 u16 16) u80 80),Z2253,Z2253⟩,Z3437⟩,⟨⟨Z460,(R Z4792 u106 106),Z460,Z460⟩,⟨Z1427,(R Z5373 u102 102),Z1427,Z1427⟩,⟨(R u113 Z2507 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4931 u76 76),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2666,(R (R Z7773 u40 40) u104 104),Z2666,Z2666⟩,(R Z4051 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4318,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R Z5093 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),Z6793,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z299 u102 102),(R Z4607 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1287 93),Z5237,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2302 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3496⟩,⟨⟨Z513,Z4828,Z513,Z513⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5424 u106 106),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2524 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3773⟩,⟨⟨Z920,(R Z4961 u76 76),Z920,Z920⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5618 u102 102) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u62 Z2742 62),Z7819,(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R (R Z4087 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4394 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z5123,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2197,(R (R Z6858 u40 40) u104 104),Z2197,Z2197⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z336 103),(R Z4741 u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1345,(R Z5270 u106 106),Z1345,Z1345⟩,⟨(R u45 Z2334 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3596⟩,⟨⟨Z568,Z4855,Z568,Z568⟩,⟨(R u29 Z1508 29),(R Z5455 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2556 113),(R (R Z7606 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3873⟩,⟨⟨Z969,(R Z4985 u76 76),Z969,Z969⟩,⟨Z1822,(R (R (R Z5673 u91 91) u102 102) u106 106),Z1822,Z1822⟩,(R u103 Z2816 103),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4194,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1002 24),(R (R Z5024 u76 76) u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1865 u104 104),(R (R Z5754 u102 102) u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z192 u76 76),(R Z4492 u91 91),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1202 24),(R Z5174 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2240,(R (R Z7078 u16 16) u80 80),Z2240,Z2240⟩,Z3339⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4772 u91 91),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1413,Z5341,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7437 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3675⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4915 u76 76),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5525 u91 91) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),(R (R Z7733 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z5068,Z1035,Z1035⟩,⟨(R u103 Z2016 103),Z6766,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z275,(R Z4562 u106 106),Z275,Z275⟩,⟨(R u24 Z1218 24),(R Z5215 u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2257,Z7243,Z2257,Z2257⟩,Z3455⟩,⟨⟨Z475,Z4802,Z475,Z475⟩,⟨(R u60 Z1431 60),(R (R Z5383 u102 102) u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2511 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4940 u76 76) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5587 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2675 u124 124),(R (R Z7798 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4342 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),Z5098,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2128 109),Z6807,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z308,(R Z4655 u106 106),Z308,Z308⟩,⟨Z1310,(R Z5247 u91 91),Z1310,Z1310⟩,⟨(R u109 Z2313 109),Z7318,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3521⟩,⟨⟨Z522,Z4834,Z522,Z522⟩,⟨(R u93 Z1489 93),Z5432,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3800⟩,⟨⟨Z924,(R Z4968 u76 76),Z924,Z924⟩,⟨Z1789,(R Z5634 u106 106),Z1789,Z1789⟩,⟨Z2750,Z7830,Z2750,Z2750⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨Z150,(R Z4422 u91 91),Z150,Z150⟩,⟨(R u24 Z1149 24),(R (R Z5131 u91 91) u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2210,Z6863,Z2210,Z2210⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z343,(R Z4746 u76 76),Z343,Z343⟩,⟨Z1354,(R Z5279 u102 102),Z1354,Z1354⟩,⟨(R u45 Z2338 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3616⟩,⟨⟨Z575,(R (R Z4869 u102 102) u106 106),Z575,Z575⟩,⟨(R u93 Z1528 93),Z5460,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),Z7630,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3877⟩,⟨⟨Z985,(R (R Z4992 u76 76) u91 91),Z985,Z985⟩,⟨Z1832,(R (R Z5687 u91 91) u106 106),Z1832,Z1832⟩,(R u103 Z2832 103),(R Z4143 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4206 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1006 24),(R (R Z5038 u76 76) u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1870 u104 104),(R Z5770 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u65 Z226 65),Z4515,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1206 24),Z5195,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2244,(R (R Z7148 u40 40) u104 104),Z2244,Z2244⟩,Z3357⟩,⟨⟨(R u65 Z434 65),Z4779,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R Z5352 u91 91),Z1418,Z1418⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7441 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3707⟩,⟨⟨Z724,(R Z4922 u76 76),Z724,Z724⟩,⟨(R u24 Z1617 24),Z5532,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2628,(R (R Z7743 u40 40) u104 104),Z2628,Z2628⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4258,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),(R Z5081 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z285,Z4568,Z285,Z285⟩,⟨(R u24 Z1223 24),(R Z5223 u91 91),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u60 Z2261 60),Z7263,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3462⟩,⟨⟨Z491,Z4808,Z491,Z491⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R Z5398 u106 106),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4947 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z5594 u91 91),Z1735,Z1735⟩,⟨(R Z2680 u124 124),(R (R Z7803 u40 40) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(R (R Z4074 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4354,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5109,Z1128,Z1128⟩,⟨Z2156,Z6812,Z2156,Z2156⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z328,(R Z4733 u76 76),Z328,Z328⟩,⟨Z1329,(R Z5252 u91 91),Z1329,Z1329⟩,⟨(R u109 Z2319 109),(R (R Z7354 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3561⟩,⟨⟨Z551,(R (R Z4842 u91 91) u106 106),Z551,Z551⟩,⟨Z1500,Z5439,Z1500,Z1500⟩,⟨(R u49 Z2532 49),Z7497,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3854⟩,⟨⟨Z932,(R Z4973 u76 76),Z932,Z932⟩,⟨(R u103 Z1798 103),(R (R Z5656 u91 91) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R (R Z2781 u102 102) u126 126),(R Z4102 u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4442 u106 106),Z164,Z164⟩,⟨(R u24 Z1158 24),Z5138,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2217,(R (R Z6939 u16 16) u80 80),Z2217,Z2217⟩,(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128)⟩,⟨⟨Z347,Z4754,Z347,Z347⟩,⟨Z1358,(R Z5294 u106 106),Z1358,Z1358⟩,⟨Z2382,(R (R Z7412 u16 16) u80 80),Z2382,Z2382⟩,Z3632⟩,⟨⟨Z585,(R Z4885 u106 106),Z585,Z585⟩,⟨(R u93 Z1534 93),Z5469,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2587 49),(R (R Z7705 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩,⟨⟨(R u24 Z990 24),(R (R Z4998 u76 76) u91 91),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1839 u40 40),(R Z5694 u91 91),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u24 Z2847 24),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4163 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z995 24),(R Z5007 u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1852,(R (R Z5718 u102 102) u106 106),Z1852,Z1852⟩,(R u128 Z2877 128)⟩,⟨⟨Z180,(R Z4470 u91 91),Z180,Z180⟩,⟨Z1191,(R Z5150 u106 106),Z1191,Z1191⟩,⟨Z2224,(R (R Z7011 u40 40) u104 104),Z2224,Z2224⟩,Z3321⟩,⟨⟨(R u24 Z365 24),(R Z4759 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1376,Z5322,Z1376,Z1376⟩,⟨(R u45 Z2395 45),(R (R Z7418 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3644⟩,⟨⟨Z671,(R Z4907 u76 76),Z671,Z671⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5490 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2602 113),Z7712,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,Z5060,Z1018,Z1018⟩,⟨Z1934,(R Z5839 u106 106),Z1934,Z1934⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z247,Z4530,Z247,Z247⟩,⟨(R u24 Z1211 24),Z5202,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2249,(R (R Z7192 u16 16) u80 80),Z2249,Z2249⟩,Z3427⟩,⟨⟨(R u65 Z452 65),Z4788,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1423 60),Z5363,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7447 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3716⟩,⟨⟨Z767,(R Z4927 u76 76),Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5553 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2660,(R (R Z7770 u40 40) u104 104),Z2660,Z2660⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4290,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R Z5090 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6786 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z296 u102 102),(R (R Z4596 u102 102) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1255 29),Z5230,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7280,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3489⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4816,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2521 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩,⟨⟨Z905,(R (R Z4957 u76 76) u102 102),Z905,Z905⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5610 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2720 113),(R (R Z7809 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4083 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4379,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),(R Z5120 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2161,(R (R Z6848 u40 40) u104 104),Z2161,Z2161⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z333 103),(R Z4738 u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1336,Z5262,Z1336,Z1336⟩,⟨(R u45 Z2331 45),Z7395,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3575⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4850 u102 102),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u29 Z1505 29),(R Z5449 u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),Z7582,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3864⟩,⟨⟨Z959,(R Z4981 u76 76),Z959,Z959⟩,⟨Z1818,(R (R Z5665 u91 91) u106 106),Z1818,Z1818⟩,Z2787,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4175,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R Z5017 u76 76),Z999,Z999⟩,⟨Z1859,(R Z5733 u106 106),Z1859,Z1859⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z189 u76 76),(R (R Z4486 u91 91) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1197 u88 88),(R Z5161 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2237,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z2237,Z2237⟩,Z3331⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4769,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1383,Z5330,Z1383,Z1383⟩,⟨(R u109 Z2412 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3653⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4911 u76 76),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R Z5521 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),Z7721,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4226 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,(R Z5064 u102 102),Z1029,Z1029⟩,⟨(R Z1948 u40 40),(R (R Z6756 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2999⟩,⟨⟨Z263,Z4536,Z263,Z263⟩,⟨(R u24 Z1215 24),(R Z5210 u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u60 Z2254 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3451⟩,⟨⟨Z462,Z4799,Z462,Z462⟩,⟨(R u60 Z1428 60),(R Z5375 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2508 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4932 u76 76),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2667,(R (R Z7774 u40 40) u104 104),Z2667,Z2667⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4322 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R Z5095 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2107,Z6795,Z2107,Z2107⟩,(R u60 Z3061 60)⟩,⟨⟨Z300,(R Z4649 u106 106),Z300,Z300⟩,⟨(R u93 Z1299 93),(R Z5240 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2303 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3498⟩,⟨⟨Z517,(R Z4829 u102 102),Z517,Z517⟩,⟨(R u93 Z1484 93),Z5425,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3793⟩,⟨⟨Z921,(R Z4962 u76 76),Z921,Z921⟩,⟨(R Z1786 u39 39),(R Z5621 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u62 Z2743 62),Z7820,(R u62 Z2743 62),(R u62 Z2743 62)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4402,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,(R Z5127 u91 91),Z1146,Z1146⟩,⟨Z2198,(R (R Z6859 u40 40) u104 104),Z2198,Z2198⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z340,(R (R Z4742 u76 76) u102 102),Z340,Z340⟩,⟨Z1347,Z5272,Z1347,Z1347⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3613⟩,⟨⟨Z569,(R Z4859 u102 102),Z569,Z569⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5457 u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2557 113),(R (R Z7608 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3874⟩,⟨⟨Z981,(R Z4986 u76 76),Z981,Z981⟩,⟨Z1826,(R (R Z5674 u91 91) u102 102),Z1826,Z1826⟩,(R u103 Z2819 103),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4198,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R (R Z5025 u76 76) u102 102),Z1003,Z1003⟩,⟨(R Z1866 u104 104),(R Z5756 u102 102),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z193 u76 76),(R Z4495 u91 91),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1203 24),Z5179,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2241,(R (R Z7080 u16 16) u80 80),Z2241,Z2241⟩,Z3341⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4774,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1414,Z5342,Z1414,Z1414⟩,⟨Z2435,(R (R Z7438 u16 16) u80 80),Z2435,Z2435⟩,Z3677⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4916 u76 76),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R Z5526 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2616 113),Z7739,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4002 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),Z5069,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2019 103),Z6770,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z3008 60)⟩,⟨⟨Z276,(R Z4563 u106 106),Z276,Z276⟩,⟨(R u24 Z1219 24),Z5216,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u60 Z2258 60),Z7245,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3456⟩,⟨⟨Z477,Z4803,Z477,Z477⟩,⟨(R u60 Z1432 60),(R Z5384 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2512 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4941 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R (R Z5589 u91 91) u102 102),Z1712,Z1712⟩,⟨(R Z2676 u124 124),(R (R Z7799 u40 40) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(R Z4065 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4343 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1108 24),Z5102,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2133 u106 106),Z6809,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3068 60)⟩,⟨⟨Z314,(R Z4656 u106 106),Z314,Z314⟩,⟨Z1321,(R Z5248 u91 91),Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z7323,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3545⟩,⟨⟨Z524,(R Z4838 u91 91),Z524,Z524⟩,⟨(R u93 Z1490 93),Z5433,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3820⟩,⟨⟨Z926,(R Z4969 u76 76),Z926,Z926⟩,⟨(R Z1791 u39 39),Z5639,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u62 Z2754 62),Z7840,(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4099 u76 76)⟩⟩,⟨⟨⟨Z158,Z4426,Z158,Z158⟩,⟨(R u24 Z1152 24),(R Z5132 u91 91),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2211,(R (R Z6932 u16 16) u80 80),Z2211,Z2211⟩,(R u128 Z3310 128)⟩,⟨⟨(R u103 Z344 103),(R Z4747 u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1355,(R Z5281 u102 102),Z1355,Z1355⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7406 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3618⟩,⟨⟨Z579,(R Z4871 u102 102),Z579,Z579⟩,⟨(R u93 Z1529 93),(R Z5464 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2578 49),(R (R Z7689 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3878⟩,⟨⟨(R Z986 u91 91),(R (R (R Z4993 u76 76) u91 91) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1833,(R (R Z5688 u91 91) u106 106),Z1833,Z1833⟩,(R Z2835 u127 127),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4207 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1007 24),(R Z5042 u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1871,Z5779,Z1871,Z1871⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R u65 Z227 65),Z4516,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1207 24),(R Z5196 u91 91),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u60 Z2245 60),(R (R Z7173 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3359⟩,⟨⟨(R u65 Z440 65),Z4780,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,(R (R Z5354 u91 91) u102 102),Z1419,Z1419⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7442 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3708⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4923 u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5537,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u60 Z2645 60),(R (R Z7744 u40 40) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4262,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),Z5082,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6782 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨Z287,Z4569,Z287,Z287⟩,⟨(R u24 Z1224 24),Z5224,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u60 Z2262 60),(R (R Z7266 u40 40) u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3463⟩,⟨⟨Z502,Z4809,Z502,Z502⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),(R Z5399 u106 106),(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4952 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5599 u102 102),Z1736,Z1736⟩,⟨(R u49 Z2682 49),(R (R Z7804 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4075 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4370,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,Z5110,Z1131,Z1131⟩,⟨Z2157,Z6815,Z2157,Z2157⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z329,(R Z4734 u76 76),Z329,Z329⟩,⟨Z1330,(R Z5253 u91 91),Z1330,Z1330⟩,⟨(R u109 Z2322 109),(R (R Z7362 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3564⟩,⟨⟨Z556,(R Z4843 u91 91),Z556,Z556⟩,⟨(R u29 Z1501 29),(R Z5443 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),Z7498,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3858⟩,⟨⟨Z933,(R Z4974 u76 76),Z933,Z933⟩,⟨Z1799,(R Z5657 u91 91),Z1799,Z1799⟩,(R Z2782 u126 126),(R Z4103 u76 76)⟩⟩,⟨⟨⟨Z173,(R Z4443 u106 106),Z173,Z173⟩,⟨Z1161,(R Z5139 u102 102),Z1161,Z1161⟩,⟨Z2219,(R (R Z6941 u16 16) u80 80),Z2219,Z2219⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z353,Z4755,Z353,Z353⟩,⟨Z1359,Z5299,Z1359,Z1359⟩,⟨(R u45 Z2383 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3633⟩,⟨⟨(R Z586 u16 16),Z4894,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1553,(R (R Z5474 u102 102) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2588 49),(R (R Z7706 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩,⟨⟨Z991,(R Z5002 u76 76),Z991,Z991⟩,⟨(R Z1840 u40 40),(R Z5698 u91 91),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u24 Z2853 24),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4167,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z996 24),(R (R Z5014 u76 76) u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1853,(R Z5719 u102 102),Z1853,Z1853⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z183,(R Z4471 u91 91),Z183,Z183⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨Z2225,(R (R Z7012 u40 40) u104 104),Z2225,Z2225⟩,Z3323⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4761 u106 106),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1380,Z5323,Z1380,Z1380⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7419 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3649⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4908 u76 76),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5495,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),Z7715,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4218 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5061 u91 91),Z1023,Z1023⟩,⟨Z1943,(R Z5843 u106 106),Z1943,Z1943⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z256,Z4531,Z256,Z256⟩,⟨(R u24 Z1212 24),Z5203,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u60 Z2250 60),(R (R Z7193 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3433⟩,⟨⟨(R Z455 u77 77),Z4789,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1425,(R Z5364 u102 102),Z1425,Z1425⟩,⟨(R u49 Z2505 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3718⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4928 u76 76) u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5555 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2661,(R (R Z7771 u40 40) u104 104),Z2661,Z2661⟩,Z4035⟩⟩,⟨⟨⟨Z87,Z4296,Z87,Z87⟩,⟨(R u93 Z1076 93),Z5091,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2029 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z297 u102 102),(R Z4599 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1278,Z5231,Z1278,Z1278⟩,⟨(R u45 Z2297 45),Z7284,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3491⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4817 u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1473 29),Z5421,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2522,(R (R Z7471 u16 16) u80 80),Z2522,Z2522⟩,Z3765⟩,⟨⟨Z906,(R (R Z4959 u76 76) u106 106),Z906,Z906⟩,⟨(R Z1761 u102 102),Z5612,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2731 u125 125),(R (R Z7812 u40 40) u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4380,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),Z5121,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2162,(R (R Z6856 u40 40) u104 104),Z2162,Z2162⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z334,(R (R Z4739 u76 76) u91 91),Z334,Z334⟩,⟨Z1337,Z5263,Z1337,Z1337⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7398 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3589⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4852 u106 106),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R u29 Z1506 29),(R Z5450 u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2554 113),(R (R Z7589 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3866⟩,⟨⟨Z960,(R (R Z4982 u76 76) u102 102),Z960,Z960⟩,⟨Z1820,(R Z5667 u91 91),Z1820,Z1820⟩,(R u63 Z2796 63),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4176,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1860,Z5739,Z1860,Z1860⟩,(R u113 Z2928 113)⟩,⟨⟨Z190,(R (R Z4487 u91 91) u106 106),Z190,Z190⟩,⟨(R Z1198 u88 88),(R Z5172 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2238,(R (R Z7075 u16 16) u80 80),Z2238,Z2238⟩,Z3333⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4770,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1384,Z5334,Z1384,Z1384⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7435 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3656⟩,⟨⟨Z715,(R (R Z4912 u76 76) u102 102),Z715,Z715⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5522 u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2613 113),Z7724,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4227 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,(R Z5066 u106 106),Z1030,Z1030⟩,⟨Z1949,Z6761,Z1949,Z1949⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z265,Z4538,Z265,Z265⟩,⟨(R u24 Z1216 24),Z5211,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2255,(R (R Z7198 u16 16) u80 80),Z2255,Z2255⟩,Z3452⟩,⟨⟨Z471,Z4800,Z471,Z471⟩,⟨(R u60 Z1429 60),Z5377,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2509 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩,⟨⟨(R Z776 u77 77),(R Z4933 u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,Z7779,Z2670,Z2670⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4326,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨(R u109 Z2121 109),Z6800,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3062 60)⟩,⟨⟨Z302,(R Z4651 u106 106),Z302,Z302⟩,⟨(R Z1304 u91 91),Z5242,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3505⟩,⟨⟨Z518,(R Z4831 u106 106),Z518,Z518⟩,⟨(R u93 Z1485 93),Z5426,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3795⟩,⟨⟨Z922,(R Z4966 u76 76),Z922,Z922⟩,⟨(R Z1787 u39 39),(R Z5632 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u62 Z2748 62),Z7821,(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R (R Z4094 u76 76) u106 106)⟩⟩,⟨⟨⟨Z139,Z4404,Z139,Z139⟩,⟨(R Z1147 u88 88),(R Z5128 u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2204,(R (R Z6860 u40 40) u104 104),Z2204,Z2204⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u103 Z341 103),(R (R Z4744 u76 76) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1348,Z5273,Z1348,Z1348⟩,⟨(R u45 Z2336 45),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3614⟩,⟨⟨Z573,(R Z4861 u106 106),Z573,Z573⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5458,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2558 113),(R (R Z7609 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3875⟩,⟨⟨(R Z983 u91 91),(R Z4987 u76 76),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1827,(R (R Z5675 u91 91) u102 102),Z1827,Z1827⟩,Z2820,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1004,(R (R Z5036 u76 76) u106 106),Z1004,Z1004⟩,⟨(R Z1867 u104 104),(R Z5768 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u1 Z195 1),(R Z4496 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1204 24),Z5193,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2242,(R (R Z7129 u40 40) u104 104),Z2242,Z2242⟩,Z3351⟩,⟨⟨Z406,(R Z4775 u102 102),Z406,Z406⟩,⟨Z1416,(R Z5345 u106 106),Z1416,Z1416⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7439 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3701⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4917 u76 76),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z5527 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),(R (R Z7741 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4003 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),Z5075,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z6771 u40 40) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z281,(R Z4564 u106 106),Z281,Z281⟩,⟨(R u24 Z1220 24),Z5217,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u60 Z2259 60),(R (R Z7249 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3458⟩,⟨⟨Z478,(R Z4804 u102 102),Z478,Z478⟩,⟨(R u60 Z1433 60),(R Z5385 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4942 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R (R Z5591 u91 91) u106 106),Z1723,Z1723⟩,⟨(R Z2678 u124 124),(R (R Z7800 u40 40) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4350,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1111 24),(R Z5103 u91 91),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2150,(R (R Z6810 u40 40) u104 104),Z2150,Z2150⟩,(R u60 Z3072 60)⟩,⟨⟨Z317,(R Z4659 u106 106),Z317,Z317⟩,⟨Z1322,(R (R Z5249 u91 91) u102 102),Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z7330,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3546⟩,⟨⟨Z531,(R Z4839 u91 91),Z531,Z531⟩,⟨(R u93 Z1493 93),(R Z5434 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),Z7490,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3823⟩,⟨⟨Z927,(R (R Z4970 u76 76) u102 102),Z927,Z927⟩,⟨(R u103 Z1796 103),Z5643,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2764,Z7849,Z2764,Z2764⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z159,Z4430,Z159,Z159⟩,⟨(R u24 Z1154 24),(R Z5133 u91 91),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2212,(R (R Z6933 u16 16) u80 80),Z2212,Z2212⟩,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128)⟩,⟨⟨(R u103 Z345 103),Z4751,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1356,(R Z5292 u106 106),Z1356,Z1356⟩,⟨(R u109 Z2359 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3619⟩,⟨⟨Z580,(R Z4872 u102 102),Z580,Z580⟩,⟨(R u93 Z1531 93),(R Z5466 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),(R (R Z7697 u40 40) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3879⟩,⟨⟨(R Z988 u91 91),(R (R Z4996 u76 76) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1834,(R (R Z5689 u91 91) u106 106),Z1834,Z1834⟩,Z2840,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4210,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1008 24),(R Z5043 u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1880 45),(R (R Z5796 u102 102) u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R u65 Z232 65),(R Z4518 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1208 24),Z5197,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2246,(R (R Z7188 u16 16) u80 80),Z2246,Z2246⟩,Z3385⟩,⟨⟨(R u65 Z441 65),Z4784,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1420 60),(R Z5357 u91 91),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7444 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3710⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4924 u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u128 Z1639 128),(R Z5542 u102 102),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u60 Z2646 60),(R (R Z7745 u40 40) u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4266 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5083,Z1042,Z1042⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6783 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨Z290,Z4575,Z290,Z290⟩,⟨(R u24 Z1226 24),Z5225,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2273,(R (R Z7267 u40 40) u104 104),Z2273,Z2273⟩,Z3465⟩,⟨⟨(R Z506 u76 76),Z4813,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),Z5403,(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4954 u76 76) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R Z5601 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R (R Z7805 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4077 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4374 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R Z5115 u91 91),Z1139,Z1139⟩,⟨Z2158,(R (R Z6831 u40 40) u104 104),Z2158,Z2158⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z330 103),(R Z4735 u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1332,(R Z5254 u91 91),Z1332,Z1332⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7370 u40 40) u104 104),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3566⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4844 u91 91),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u29 Z1502 29),(R Z5444 u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2550 113),Z7516,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3859⟩,⟨⟨Z934,(R Z4975 u76 76),Z934,Z934⟩,⟨(R u103 Z1808 103),(R Z5658 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2784 u102 102) u126 126),(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z174,Z4450,Z174,Z174⟩,⟨Z1167,(R Z5141 u106 106),Z1167,Z1167⟩,⟨Z2220,(R (R Z6943 u16 16) u80 80),Z2220,Z2220⟩,Z3318⟩,⟨⟨Z354,(R Z4756 u91 91),Z354,Z354⟩,⟨Z1368,Z5313,Z1368,Z1368⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3639⟩,⟨⟨(R Z588 u16 16),(R Z4904 u76 76),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5475 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2589 49),(R (R Z7707 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3883⟩,⟨⟨Z992,(R (R Z5003 u76 76) u102 102),Z992,Z992⟩,⟨Z1846,(R Z5708 u102 102),Z1846,Z1846⟩,Z2867,(R Z4155 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23955 ok23955)
