import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s34097 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 1071986466035187820) (lf 57349)) (node (lf 11068532865974057410596) (lf 7527091322972686172188) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 40136939708425) (lf 8265042163909842763828) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1130533262130511942) (lf 15638257863) (lf 15638257863))) (node (node (lf 109960357789828) (lf 878296495806578716) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 9297969747952281223198) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 131954818023496) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 8560181037701221892104) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519248530) (lf 1135014320024813612) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105565532897460) (lf 963870381587218472) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 1130485979371716622) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513849524) (lf 8781442893991406600212) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 319523) (lf 1080976073842098252) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7896125292435443646508) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1130538757407031332) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 8560181053094384680996) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3440993) (lf 9076861052532334362712) (lf 1597587)) (node (lf 91276186993368266130636814) (lf 8855355975473992138780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745161) (lf 105565330604086) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404873) (lf 1130537662727225452) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11611119749) (lf 783715955963707422) (lf 11611119749) (lf 11611119749)) (node (lf 134702322573477) (lf 8265042151815214858270) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 9298239989218691383372) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 7305586271203111387150) (lf 1974385) (lf 1974385))) (node (node (lf 819742003734659206) (lf 954862087988478004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548443) (lf 1135017065582231592) (lf 1548443) (lf 1548443)) (node (lf 123159866671304) (lf 1071941932995690510) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805928259766) (lf 8781388851895389683734) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 810742502000967812) (lf 16912449603) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953526449) (lf 7896017207143898185774) (lf 12953526449) (lf 12953526449)) (node (lf 1925349) (lf 101166881308699) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 891813892429758502) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651726) (lf 864777994169024542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044953874296242312) (lf 138550679928886) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 8559964864919107715080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206178758790) (lf 1080953531370700830) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 9298113863140357341214) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 9298167937122211463254) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177961) (lf 7305703364793423233038) (lf 16175177961) (lf 16175177961))) (node (node (lf 1286299) (lf 918839882200670272) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 1080981565829988392) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 1130537656821645332) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 8560181045397803286550) (lf 2072701) (lf 2072701))) (node (node (lf 1035923583015338118) (lf 7895918118056491204636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 7896107279136445759534) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 1130538758212337712) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 1071957878195994672) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 7583703085) (lf 9297933719155262193694) (lf 7583703085) (lf 7583703085)) (node (lf 15906611405) (lf 123158187999296) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873069) (lf 7231916385199915925512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161436819) (lf 131954482479144) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 900815587817930792) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1130511267736879112) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566579) (lf 6051207677487115059220) (lf 8389566579) (lf 8389566579))) (node (node (lf 14966579351) (lf 13423108168) (lf 14966579351) (lf 14966579351)) (node (lf 16980091037) (lf 9297969755648862617644) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1130500274499485732) (lf 8389369885) (lf 8389369885)) (node (lf 16913400032) (lf 7969786163542802956324) (lf 16913400032) (lf 16913400032))) (node (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 9298122879135705120814) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 9076870037741356564528) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 7969885260326791331908) (lf 1138821)) (node (lf 11879686309) (lf 9297978754052024352796) (lf 11879686309) (lf 11879686309)) (node (lf 57730333745223) (lf 8855355988668131672116) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1130538759688732742) (lf 16040911015) (lf 16040911015))) (node (node (lf 13422895236) (lf 864780749122306076) (lf 13422895236) (lf 13422895236)) (node (lf 16308953267) (lf 7896026205547059920926) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 8265105225299742343240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584210991) (lf 9003056017858387312648) (lf 7584210991) (lf 7584210991))) (node (node (lf 2080563219) (lf 11678277678) (lf 2080563219) (lf 2080563219)) (node (lf 12886417588) (lf 918839882200645672) (lf 12886417588) (lf 12886417588)) (node (lf 6510288981) (lf 1130494775464869902) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 1062950677062189076) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 14227767363) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 117659287601196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967038111) (lf 138001058676774) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 8560262117887677497380) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 9076870070726705397868) (lf 2483101701)) (node (lf 97318524510351) (lf 123155772080156) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906183) (lf 109963377180726) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 1130538762775740532) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 94568470102148) (lf 864780749256523806) (lf 94568470102148) (lf 94568470102148)) (node (lf 134702859493557) (lf 7896125284738862252062) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771141) (lf 138552693194836) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211049) (lf 6493992582353198022670) (lf 7584211049) (lf 7584211049))) (node (node (lf 963870386419851398) (lf 1080962877555081268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564827) (lf 1008918473160097832) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 1130538755930636302) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 7969741119849947774998) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368103) (lf 1135023665269669972) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 7896026214343152943150) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1130511270421233712) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 7969885243834116915238) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365801) (lf 963857187447570462) (lf 26941189365801) (lf 26941189365801)) (node (lf 15772246155) (lf 8855446061760190873654) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 828752500516749320) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95668115988614) (lf 94568939094056) (lf 95668115988614) (lf 95668115988614)) (node (lf 65425170161703) (lf 9298239963929923944478) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 698139315229851656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587504) (lf 882806691564388366) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 1135039055815114792) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 1130500273559961622) (lf 2056395) (lf 2056395)) (node (lf 1711436585126035516) (lf 9076861016248450646038) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 22542605918217) (lf 783712100156768284) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 8265060175009817395246) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 118759605100632) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 8560172052492199690288) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 95668115193886) (lf 7583834161) (lf 7583834161)) (node (lf 794701) (lf 9298113881832055013440) (lf 794701) (lf 794701)) (node (lf 139104396091621) (lf 882806691161735176) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5704491029) (lf 810742495423397932) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418983) (lf 1080959575597105192) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1130522262853320712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 6125057704176870785044) (lf 8389566517) (lf 8389566517))) (node (node (lf 12953313437) (lf 963880277192015939) (lf 12953313437) (lf 12953313437)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 1130511269615927332) (lf 15101304989) (lf 15101304989)) (node (lf 16107962560) (lf 882806693040783396) (lf 16107962560) (lf 16107962560))) (node (node (lf 11611234443) (lf 95667980976156) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 100067638165556) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1130522266879852612) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 1107993272821661764) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 8560262136579375169606) (lf 1138823)) (node (lf 15906218149) (lf 8265006121918684200988) (lf 15906218149) (lf 15906218149)) (node (lf 7047028805) (lf 123157382692916) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 1130534362850115672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 10469531676) (lf 1400971) (lf 1400971)) (node (lf 64324987297813) (lf 7527136360068471586846) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 123158993305676) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192090799) (lf 6493920524759159963662) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447049751) (lf 1008901984982138926) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 1080969471201902632) (lf 516147) (lf 516147)) (node (lf 729161) (lf 882790748645785614) (lf 729161) (lf 729161)) (node (lf 974903) (lf 9076861015148939018260) (lf 974903) (lf 974903))) (node (node (lf 29140078370853) (lf 14362894422) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028272) (lf 8265096202707324796972) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 1130522264866586662) (lf 15101321433) (lf 15101321433)) (node (lf 3391773) (lf 9003056033251550101540) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 8855392004271011168284) (lf 131404458762415) (lf 131404458762415)) (node (lf 119310502109321) (lf 7896125297933001785398) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960523) (lf 6493893499862860808200) (lf 7449960523) (lf 7449960523))) (node (node (lf 918828892453683332) (lf 918821190502998046) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 103915996881045) (lf 116558836432926) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 131956428636256) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 7969732108252646506510) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5972860937) (lf 918834390481076278) (lf 5972860937) (lf 5972860937)) (node (lf 2056371) (lf 14362001448) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1130500273425743892) (lf 1827037) (lf 1827037)) (node (lf 7852597337) (lf 9076590800270807924758) (lf 7852597337) (lf 7852597337))) (node (node (lf 88859811120682653817520134) (lf 1135030262339436640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 105564793733166) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1044931880975925296) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 9076770953051996094502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (node (lf 3288719401) (lf 6420241643651337650206) (lf 3288719401) (lf 3288719401)) (node (lf 7315497035) (lf 8265042170506912530496) (lf 7315497035) (lf 7315497035)) (node (lf 62129722466349) (lf 9002749773083725561864) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 401417) (lf 109964249595944) (lf 401417) (lf 401417)) (node (lf 11437512780695877238806) (lf 900814488306286632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215052822) (lf 1130493675550572552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 1071957875914293262) (lf 16577896691) (lf 16577896691))) (node (node (lf 1279072875734867994) (lf 1008913531800387648) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 12953559213) (lf 8264925065921484406828) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1130531059885998102) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652382) (lf 7305658340891777351716) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 57727112241161) (lf 10469310492) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 117659421818926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 129754721378412) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 8781623053369664536624) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132504104607917) (lf 6715425577628246376478) (lf 132504104607917) (lf 132504104607917)) (node (lf 925793) (lf 112163608428616) (lf 925793) (lf 925793)) (node (lf 139104396091565) (lf 1062950676256882696) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670547) (lf 918828892922937388) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 918833285130780712) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1130533257969762312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 7305649324896429572116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12886196380) (lf 13690830915) (lf 12886196380) (lf 12886196380)) (node (lf 516151) (lf 9298023798844391161900) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 1130522264732368932) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 1062950678135930916) (lf 3219847) (lf 3219847))) (node (node (lf 15771984011) (lf 9297942725255005323292) (lf 15771984011) (lf 15771984011)) (node (lf 963880284776317062) (lf 105565196386356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1071964473856475204) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 1044953873154637912) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 8781695132953935151192) (lf 1204363)) (node (lf 61026184060967) (lf 112160655638556) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 8265105214304626065460) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 1130534363923857512) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624500363) (lf 963856087936163868) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 7527172388865490616350) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 9298113888429124780108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796782) (lf 6051207674188580175886) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488007) (lf 1135002774548742190) (lf 100615985488007) (lf 100615985488007)) (node (lf 11584834534455200006170) (lf 954873077803057192) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709622493385) (lf 1044920335231418382) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986667575) (lf 7231862349700968775702) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274414891845003001860) (lf 16107462768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575601) (lf 8855446056262632734764) (lf 12953575601) (lf 12953575601)) (node (lf 1843417) (lf 1071947981182058534) (lf 1843417) (lf 1843417)) (node (lf 3522845) (lf 7969786164642314584102) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 9298167905236374257692) (lf 131403384938639) (lf 131403384938639)) (node (lf 972888033719779464) (lf 116560447045686) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726059) (lf 828743704423596040) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 963857187447791646) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759972) (lf 138549069316126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 8855401042256591503444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194349) (lf 6494001589552452780046) (lf 16175194349) (lf 16175194349))) (node (node (lf 153937533632520) (lf 1008906383028650038) (lf 153937533632520) (lf 153937533632520)) (node (lf 9224227824150015983770) (lf 1008922871206674472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1130512368053829652) (lf 1810587) (lf 1810587)) (node (lf 206715971502168) (lf 1044936278686892054) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 127005338427527) (lf 6641539521041959993372) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115943860034904130) (lf 9298023799943902789678) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 1071953478740197424) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 891813893100847152) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 3288703017) (lf 94568603549726) (lf 3288703017) (lf 3288703017)) (node (lf 15906480331) (lf 8855355995265201438784) (lf 15906480331) (lf 15906480331)) (node (lf 110016824881924623630630988) (lf 7969741112153366380552) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013707411) (lf 1335336) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 1008900880973791272) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 1130500272620437512) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 9076689875064563744782) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 918844280247222307) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 98967589650476) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1130538756467507222) (lf 8389369941) (lf 8389369941)) (node (lf 16980517089) (lf 9076545771971115532324) (lf 16980517089) (lf 16980517089))) (node (node (lf 57727649128457) (lf 1080949679992406044) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 8265096203806836424750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 135252279214107) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 9003056039848619868208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335881) (lf 112161125400643) (lf 335881) (lf 335881)) (node (lf 131954281685164) (lf 98966650126366) (lf 131954281685164) (lf 131954281685164)) (node (lf 5704933395) (lf 9298077857433082495048) (lf 5704933395) (lf 5704933395)) (node (lf 130307497500845) (lf 7305793433487435923464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136348821) (lf 954870334929666092) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 1008905279020367912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 1130537656016338952) (lf 5973401685) (lf 5973401685)) (node (lf 139104664330421) (lf 9076536755975767752724) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15033958558) (lf 963882476215304259) (lf 15033958558) (lf 15033958558)) (node (lf 12953575607) (lf 8265042159511796252716) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 1071946881670430756) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 7305793448880598712356) (lf 3449251) (lf 3449251))) (node (node (lf 59926672416805) (lf 98966515908636) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 972886381565771846) (lf 7986798663) (lf 7986798663)) (node (lf 3293511) (lf 1062977067757174888) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548871) (lf 3391829) (lf 1108015263054217324) (lf 548871)) (node (lf 97318390292645) (lf 100066027552796) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286983) (lf 9298059832039456702516) (lf 5973286983) (lf 5973286983)) (node (lf 15638257831) (lf 1071965573368102982) (lf 15638257831) (lf 15638257831))) (node (node (lf 109960357789828) (lf 783715955829489692) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 138551887888456) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 8560262102494514708488) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 810743601377476654) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 1008906378532012072) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 738675560569667598) (lf 5973401673) (lf 5973401673)) (node (lf 1103514964915290292) (lf 891813891221798932) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 352291) (lf 1135019267223158860) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 8855355984270085161004) (lf 12819226783) (lf 12819226783)) (node (lf 778271) (lf 792724804284579878) (lf 778271) (lf 778271)) (node (lf 3457297) (lf 8707755005684329529380) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 9076870059731589120088) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 9298077833243826683932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502125765) (lf 7896071254737473241142) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388489) (lf 1108015261108060268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758603397) (lf 810737553727979550) (lf 13758603397) (lf 13758603397)) (node (lf 134702322573461) (lf 9298059819944828796958) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 117661971955796) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946281) (lf 7969669057857863204878) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963857191810515078) (lf 963869287243235380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056381) (lf 13690830888) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130534357884059662) (lf 778333) (lf 778333)) (node (lf 135805928128694) (lf 9002749780780306956310) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1026919682631049378) (lf 16913031292) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581241) (lf 8264952088618760306734) (lf 1581241) (lf 1581241)) (node (lf 1990885) (lf 101166882185264) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 972878685722574886) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 900806791724859422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12175328511995280900106) (lf 8265105215404137693238) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 9076473698983914684424) (lf 1941613) (lf 1941613))) (node (node (lf 86871016292486) (lf 1080950779504255006) (lf 86871016292486) (lf 86871016292486)) (node (lf 1499191) (lf 8855401012569777553438) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 137997836312584) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 7969786151448175050766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302683) (lf 12885426211) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1135024762163740712) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1130538756333289492) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037532) (lf 8560262110191096102934) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1035927981061849222) (lf 8264852999531353325596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 8265042160611307880494) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 138001864130628) (lf 7047258181) (lf 7047258181)) (node (lf 3195187) (lf 1098979475960266800) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 4362477609) (lf 6715398556030482104350) (lf 4362477609) (lf 4362477609)) (node (lf 1062970472097464516) (lf 131954281152576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127639757) (lf 7969786148149640167432) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 138549404860456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 11677319208) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 891797947497889800) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679221) (lf 6493929535256949604372) (lf 7852679221) (lf 7852679221))) (node (node (lf 12819095695) (lf 13422362691) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 101166076878884) (lf 15101305045) (lf 15101305045)) (node (lf 16913400000) (lf 8560081973902582349860) (lf 16913400000) (lf 16913400000))) (node (node (lf 3154485291) (lf 6715398554930970476572) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 891820490707484740) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 8560181070686570725444) (lf 1204357)) (node (lf 130304007577765) (lf 7527136358968959959068) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964745) (lf 9298077846437966217268) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1044953871208480856) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033287691) (lf 900805692213452828) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 8264961087021922041886) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 9298167929425630068808) (lf 1744981) (lf 1744981)) (node (lf 7449960495) (lf 9076842994153359736840) (lf 7449960495) (lf 7449960495))) (node (node (lf 3691241495) (lf 13087653934) (lf 3691241495) (lf 3691241495)) (node (lf 516157) (lf 12885426216) (lf 516157) (lf 516157)) (node (lf 729173) (lf 792718756098211854) (lf 729173) (lf 729173)) (node (lf 974963) (lf 1071957876316946452) (lf 974963) (lf 974963))) (node (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 123156845821996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 882796796832153638) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 8707836070477622345764) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 9076897092324469669996) (lf 4630585349)) (node (lf 105015240155303) (lf 131951865233436) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502125705) (lf 7896107283534492270646) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582792) (lf 5460875831733246869512) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112160656146564) (lf 864777994370547742) (lf 112160656146564) (lf 112160656146564)) (node (lf 101716973625493) (lf 8265060166213724373022) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 123159664394326) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 828752500919402510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675913) (lf 1135006073083625524) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 1080976068271767592) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 738675560972320788) (lf 778267) (lf 778267)) (node (lf 7986913385) (lf 828759098526138390) (lf 7986913385) (lf 7986913385))) (node (node (lf 30239724216359) (lf 1008923977362178134) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 891809493645049904) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 8560262118987189125158) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 1008893184392364062) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053954476615417994) (lf 9298167919530025418806) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722662957) (lf 7231862342004387381256) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 783713206178758790) (lf 98966985670696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 783720896249823272) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 698140414741495816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 891813890819145742) (lf 7986913395) (lf 7986913395))) (node (node (lf 1279055281468424212) (lf 954868679756505152) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8389107757) (lf 7084333445201925619756) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 101165472858134) (lf 1663131) (lf 1663131)) (node (lf 16980549869) (lf 6494001601647080685604) (lf 16980549869) (lf 16980549869))) (node (node (lf 57727112241189) (lf 810733698323644444) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 8855355985369596788782) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 138003206307928) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 7969885249331675054128) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 106114751783085) (lf 7895990176750040891422) (lf 106114751783085) (lf 106114751783085)) (node (lf 925773) (lf 8855401031261475225664) (lf 925773) (lf 925773)) (node (lf 132507057823949) (lf 891813890416492552) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5704687637) (lf 878300894926897196) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418967) (lf 1135002771930857512) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1044920334828765192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852433461) (lf 6493992585651732906004) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100797085) (lf 1080973869248479299) (lf 15100797085) (lf 15100797085)) (node (lf 532543) (lf 105564659515436) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 891802896575283236) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 891813892295540772) (lf 3162371) (lf 3162371))) (node (node (lf 15772000427) (lf 7822203199355556839452) (lf 15772000427) (lf 15772000427)) (node (lf 127007083520135) (lf 8264961099116549947444) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449944167) (lf 1044942876092203076) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 972886383511928902) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 9076843028238220197958) (lf 1204359)) (node (lf 8707709976289488486564) (lf 8855301932278463594524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899512329) (lf 131953475846196) (lf 4899512329) (lf 4899512329)) (node (lf 1908841) (lf 1130537661385048152) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 13087506460) (lf 1663115) (lf 1663115)) (node (lf 11363716799950764785700) (lf 105563719991326) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327403610133) (lf 131955086458956) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192058031) (lf 828743704826249230) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615985488019) (lf 1008901980485607470) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 1135012667535654952) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 1130511268139532302) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986667575) (lf 6125057705276382412822) (lf 7986667575) (lf 7986667575))) (node (node (lf 29140078338053) (lf 15033720928) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223011888) (lf 8855392013067104190508) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843423) (lf 1044926383417786406) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 9076861023945032040484) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122437) (lf 3342691) (lf 1122437) (lf 1122437)) (node (lf 131403519221903) (lf 9298113862040845713436) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 8265060179407863906358) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 828740405888663560) (lf 7449960491) (lf 7449960491))) (node (node (lf 112161730035844) (lf 10940039198) (lf 112161730035844) (lf 112161730035844)) (node (lf 134702859460757) (lf 117658348077086) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 138553498501216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194609) (lf 8560027918612425900046) (lf 7584194609) (lf 7584194609))) (node (node (lf 153933104447496) (lf 918834384642531382) (lf 153933104447496) (lf 153933104447496)) (node (lf 1400987) (lf 15033172008) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 101165472841748) (lf 1810643) (lf 1810643)) (node (lf 206716105818216) (lf 882806692101259286) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 88859811120685952352403462) (lf 1135039058432458864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 7822284274044454305838) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1130531061630828592) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 9003056034351061729318) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 4362477615) (lf 6641602572536254922782) (lf 4362477615) (lf 4362477615)) (node (lf 7315497029) (lf 112163071557696) (lf 7315497029) (lf 7315497029)) (node (lf 68726792429645) (lf 6494001586253917896712) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 149536802717704) (lf 112155286634531) (lf 149536802717704) (lf 149536802717704)) (node (lf 11437512784544503480342) (lf 11543085096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441748167) (lf 747682759421771784) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 1107986672933322766) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286293) (lf 1080969474624847936) (lf 1286293) (lf 1286293)) (node (lf 12953559197) (lf 9297942734051098345516) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 1071941933532561430) (lf 8389402717) (lf 8389402717)) (node (lf 210014640652350) (lf 7969741127546529169444) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 26940786647049) (lf 954848888546983964) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 123156980039726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 138004548485228) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 9076770958549554233392) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 105564995961004) (lf 7084360459103108497438) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513271053890715720) (lf 7822338331533634011208) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 132507057627309) (lf 1071957875511640072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283283) (lf 11544059948) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 12080021544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1071941932593037320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 7969732111551181389844) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15033680028) (lf 13691805772) (lf 15033680028) (lf 15033680028)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1044925283906158628) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 1071957877390688292) (lf 3293443) (lf 3293443))) (node (node (lf 8633859947400709554314) (lf 6715425576528734748700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 7822284277342989189172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 1130534361507938372) (lf 7986864231) (lf 7986864231)) (node (lf 3162439) (lf 1071975470918910040) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 9003056061838852423768) (lf 1335435)) (node (lf 61026184060943) (lf 7822338307344378200092) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047159881) (lf 9298167918430513791028) (lf 7047159881) (lf 7047159881)) (node (lf 62129453998121) (lf 1130537662458789992) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11611119755) (lf 1008892084880957468) (lf 11611119755) (lf 11611119755)) (node (lf 101716973740181) (lf 109961766567966) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 8855401037858544992332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957436268718) (lf 6124994650483552600078) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118208171532423) (lf 864790095440904244) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 963880277192015912) (lf 1564861) (lf 1564861)) (node (lf 123159866687700) (lf 1130531059349127182) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805995245751) (lf 7305649325995941199894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 16107044931) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 9298167914032467279916) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 1130534359494672422) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 8560081975002093977638) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1220741) (lf 3195245) (lf 1220741) (lf 1220741)) (node (lf 7010555477762724118670) (lf 774706000279437342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044945627757707400) (lf 117659958689846) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 6493929528659879837704) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154370575) (lf 1008895937332641822) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759956) (lf 7896161313535881281566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 9298122900026426048596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 828753600431046670) (lf 16175194345) (lf 16175194345))) (node (node (lf 237595) (lf 1008913531129298998) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 1080980466318344232) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 1062950677196406806) (lf 2072827) (lf 2072827))) (node (node (lf 127005875298439) (lf 6715326497336932417564) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926090784102505085681668) (lf 7527172397661583638574) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 1130534360165761072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 972878686393663536) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 62125695672361) (lf 7822194193255813709854) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306960629957) (lf 9298077853035035983936) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 8560036922513145774088) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 1597480) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 1080958476085461032) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 101165472743432) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 9002983963562884136974) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777399830) (lf 918844286085726280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 7822230229749414133804) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 747687708499165220) (lf 6241820701) (lf 6241820701)) (node (lf 16980517057) (lf 828759099465662500) (lf 16980517057) (lf 16980517057))) (node (node (lf 10920688686960707141640) (lf 1134992876326158364) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 135252279517302) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 8781713125362212110384) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598025) (lf 734173611149213724) (lf 598025) (lf 598025)) (node (lf 1466419) (lf 7822230222052832739358) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 116561655005256) (lf 7718232147) (lf 7718232147)) (node (lf 139104127393965) (lf 7969876220142187741192) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 963864889196724268) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 1135006070465789992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 1107970729612066824) (lf 5973401685) (lf 5973401685)) (node (lf 134705544077493) (lf 828753600833699860) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15033958556) (lf 1008918477656555596) (lf 15033958556) (lf 15033958556)) (node (lf 12953575599) (lf 9298059827641410191404) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 1130534359360454692) (lf 794719) (lf 794719)) (node (lf 3514795) (lf 7969876235535350530084) (lf 3514795) (lf 3514795))) (node (node (lf 11068316686594672508964) (lf 8264952078723155656732) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 4899528773) (lf 109963242962996) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 1130522267014070342) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 1071984267011932264) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 1108016362565845102) (lf 77978150488493595035746308)) (node (lf 11879686315) (lf 7896026204447548293148) (lf 11879686315) (lf 11879686315)) (node (lf 7047028807) (lf 112162266251316) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 1130534361642156102) (lf 16577847527) (lf 16577847527))) (node (node (lf 109960357789828) (lf 810737553593761820) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 7527091324072197799966) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 8265096218100487585864) (lf 14430134419) (lf 14430134419)) (node (lf 7584211051) (lf 9002983960264349253640) (lf 7584211051) (lf 7584211051))) (node (node (lf 954862087519248516) (lf 864786796906020910) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416630964) (lf 1080963973643681832) (lf 12416630964) (lf 12416630964)) (node (lf 729175) (lf 1130493675953225742) (lf 729175) (lf 729175)) (node (lf 9298262528114529304756) (lf 972878684514615316) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 417827) (lf 1135019264605519939) (lf 417827) (lf 417827)) (node (lf 864796144030826654) (lf 9298077842039919706156) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321431) (lf 1130500274633703462) (lf 15101321431) (lf 15101321431)) (node (lf 3375385) (lf 9002902910864219226148) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8781713156148537688168) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 116558702215196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147973) (lf 8265006136212335362102) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 1130538762238869612) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758734469) (lf 810734798842003486) (lf 13758734469) (lf 13758734469)) (node (lf 103916265447589) (lf 112160789856286) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 123159530176596) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211053) (lf 9076473702282449567758) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870386419851410) (lf 1008905283517022260) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564851) (lf 954875276826345512) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 1130537656418992142) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 9076536757075279380502) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1026915284114751620) (lf 963886874261880899) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581233) (lf 100067235512366) (lf 1581233) (lf 1581233)) (node (lf 1876163) (lf 138001058758704) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 1044936279760633894) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 10603528222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 8855401025763917086774) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 6125057697579801018376) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95667109314694) (lf 1134996726899245086) (lf 95667109314694) (lf 95667109314694)) (node (lf 30239992635415) (lf 9298122870339612098590) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 698136016694919176) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175177905) (lf 8560081961807954444302) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269907) (lf 12886237248) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 1080987063388209192) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 747682760361295894) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037500) (lf 9076770944255903072278) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8486322024707295297670) (lf 8855148809891132719132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 112161863598126) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 108864000450630) (lf 7047258149) (lf 7047258149)) (node (lf 3277107) (lf 1107986675215024176) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446953) (lf 7084333437505344225310) (lf 62126769446953) (lf 62126769446953)) (node (lf 630857) (lf 138551351017536) (lf 630857) (lf 630857)) (node (lf 139104127639725) (lf 8560081958509419560968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 138551552344104) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 954858784151683112) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1130512367248523272) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566565) (lf 828744804740546580) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966579343) (lf 13423370312) (lf 14966579343) (lf 14966579343)) (node (lf 4362592311) (lf 100067101294636) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 138001058660388) (lf 15101305037) (lf 15101305037)) (node (lf 16913268928) (lf 9002803831672416895012) (lf 16913268928) (lf 16913268928))) (node (node (lf 3020251147) (lf 7084333436405832597532) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504384708614) (lf 9298239972726016966702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 972885277557686299) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 972885284000301124) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 8560262135479863541828) (lf 1335429)) (node (lf 12685025453) (lf 105563585773596) (lf 12685025453) (lf 12685025453)) (node (lf 57729259986953) (lf 116560312827956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1130531064315183192) (lf 16577781927) (lf 16577781927))) (node (node (lf 9814001136677396004875) (lf 10469269532) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 8929043885775664726162) (lf 8855256897381701435422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076821) (lf 116561923440716) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449927727) (lf 9076861008551869251592) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838725143) (lf 963865983540641827) (lf 5838725143) (lf 5838725143)) (node (lf 499755) (lf 954868679756480552) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 1130500273023090702) (lf 6510288969) (lf 6510288969)) (node (lf 974951) (lf 1098979474081218580) (lf 974951) (lf 974951))) (node (node (lf 1466531) (lf 14362632278) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 131952938975276) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338137) (lf 1130511269750145062) (lf 6510338137) (lf 6510338137)) (node (lf 3522841) (lf 8781623046772594769956) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (node (lf 97318524477583) (lf 138548935098396) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 8265042165009354391606) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033566408) (lf 6051171642093026263048) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 112161729888388) (lf 900806791725080606) (lf 112161729888388) (lf 112161729888388)) (node (lf 134702591025317) (lf 8855355976573503766558) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 131955757547606) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584210993) (lf 7231862345302922264590) (lf 7584210993) (lf 7584210993))) (node (node (lf 5972877333) (lf 864791194952532022) (lf 5972877333) (lf 5972877333)) (node (lf 1466539) (lf 1135019264605519912) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1130493676355878932) (lf 680011) (lf 680011)) (node (lf 7986913369) (lf 7969786155846221561878) (lf 7986913369) (lf 7986913369))) (node (node (lf 88859811120685952419553314) (lf 1080981565829988419) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 8855256906177794457646) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130512369932877872) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 8707836071577133973542) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 3288719405) (lf 1080950779504033822) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 9298239977124063477814) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 7969732104954111623176) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 122889) (lf 100066497314856) (lf 122889) (lf 122889)) (node (lf 11437512784544503578662) (lf 810742494416699432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 1130485978969063432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679251) (lf 972878684111962126) (lf 7852679251) (lf 7852679251))) (node (node (lf 1279072873654468628) (lf 963875879145463872) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8389107741) (lf 95669054717996) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 891797948437413910) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 828753601907441700) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786663433) (lf 864776894657396764) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 9298077843139431333934) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 127555698122856) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 8560262124484747264048) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849709) (lf 8264925058224903012382) (lf 132503030849709) (lf 132503030849709)) (node (lf 794697) (lf 8855446067257749012544) (lf 794697) (lf 794697)) (node (lf 132507057823917) (lf 972878683709308936) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 878301994438541356) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 864790088797028392) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 1130531058946473992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 828752501322055700) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075615) (lf 1135017065582231619) (lf 15101075615) (lf 15101075615)) (node (lf 4228309039) (lf 8265006130714777223212) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 1130512369127571492) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 972878685588357156) (lf 3187075) (lf 3187075))) (node (node (lf 11745452171) (lf 8264925057125391384604) (lf 11745452171) (lf 11745452171)) (node (lf 127008023044231) (lf 9297978767246163886132) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 1130531062973005892) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 1044943977549987910) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 9076861042636729712710) (lf 1335431)) (node (lf 1433647) (lf 109961632350236) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 138550545711156) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258153) (lf 1130538760896692312) (lf 7047258153) (lf 7047258153))) (node (node (lf 11476787339) (lf 954852741669879836) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950764785684) (lf 8265006123018195828766) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327135043605) (lf 138552156323916) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268774) (lf 7969660050658608447502) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118208171532435) (lf 1008913530592428078) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 918844280247222312) (lf 516123) (lf 516123)) (node (lf 119311441764553) (lf 891797947900542990) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986896983) (lf 6493992586751244533782) (lf 7986896983) (lf 7986896983))) (node (node (lf 55528894341157) (lf 15033172035) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575609) (lf 8855401020266358947884) (lf 12953575609) (lf 12953575609)) (node (lf 15101305049) (lf 1130531060959739942) (lf 15101305049) (lf 15101305049)) (node (lf 3473693) (lf 9003083054849314373668) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 8265105201110486532124) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 8855355989767643299894) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 7969633025762309292040) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 138554572243056) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161841) (lf 8707601871202370748430) (lf 7584161841) (lf 7584161841))) (node (node (lf 153937533648916) (lf 12215148598) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056363) (lf 16107044904) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 138001058529300) (lf 1810635) (lf 1810635)) (node (lf 206716105818200) (lf 891813891356016662) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 100617059360903) (lf 1135039055815114819) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1062946279485440048) (lf 1925283) (lf 1925283)) (node (lf 3408169) (lf 9076861025044543668262) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 7583703087) (lf 7084324430306089467934) (lf 7583703087) (lf 7583703087)) (node (lf 130305886871749) (lf 7822338327135587500096) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 828753600028393480) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 112161125400616) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 954857684640038952) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1130494775062216712) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 7969876223440722624526) (lf 16443662515) (lf 16443662515))) (node (node (lf 1548445) (lf 1135012670153392192) (lf 1548445) (lf 1548445)) (node (lf 16980123837) (lf 7379508371979579588652) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 1130534358420930582) (lf 6510321693) (lf 6510321693)) (node (lf 210014640521278) (lf 8560036937906308562980) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 57727649128485) (lf 963856087935942684) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 131953073193006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 138004682702958) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 8707908134668730171440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 1080969475564880044) (lf 7379508364282998194206) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728595) (lf 8265060189303468556360) (lf 1728595) (lf 1728595)) (node (lf 139104127590605) (lf 1098979473275912200) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 954862082686615592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1130534357481406472) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 8560027921910960783380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123158188507292) (lf 954875276826345539) (lf 123158188507292) (lf 123158188507292)) (node (lf 516143) (lf 109962706092076) (lf 516143) (lf 516143)) (node (lf 16980353181) (lf 1130531060825522212) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 1098979475154960420) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 7084360458003596869660) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 8265006135112823734324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1130537660042870852) (lf 7449927751) (lf 7449927751)) (node (lf 3211591) (lf 1098997068683182168) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 9076843038133824847960) (lf 1597579)) (node (lf 61026049810471) (lf 7896125283639350624284) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973286921) (lf 7379562420672666271798) (lf 5973286921) (lf 5973286921)) (node (lf 7047028777) (lf 1130538761970434152) (lf 7047028777) (lf 7047028777))) (node (node (lf 13758603403) (lf 1080953531236483100) (lf 13758603403) (lf 13758603403)) (node (lf 134702591025331) (lf 7822320294045380313118) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974708232082422267924) (lf 9298122895628379537484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 131957436235950) (lf 6493929531958414721038) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118209782210711) (lf 900818886352863267) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 1008916274136809512) (lf 1548467) (lf 1548467)) (node (lf 119311374647496) (lf 1062934733740933134) (lf 119311374647496) (lf 119311374647496)) (node (lf 135805189939383) (lf 8560027923010472411158) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229502117) (lf 16107724912) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581245) (lf 7527082325669036064814) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 1130537658029604902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 9002803832771928522790) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1351813) (lf 3244397) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651750) (lf 810734797835272222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262138234951729288) (lf 123157516910646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 828744803935240200) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 1008893184392585246) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 8265096195010743402526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 8855446078252865290324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192074417) (lf 7969741115451901263886) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 253979) (lf 1135007172595253302) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 1135023662652096552) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1098979474215436310) (lf 2056435) (lf 2056435))) (node (node (lf 819750800901554310) (lf 7526983236581629083676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 109962840309806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1130537658700693552) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1044936280431722544) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 4362477613) (lf 7895981169550786134046) (lf 4362477613) (lf 4362477613)) (node (lf 14832738501) (lf 116561118134336) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091627) (lf 9002758780282980319240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 116561319460904) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 1135001672419213352) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 138001058430984) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 9076770939857856561166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399822) (lf 918844280247222339) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 7896017206044386557996) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1130494776941264932) (lf 8389369933) (lf 8389369933)) (node (lf 16980385985) (lf 7231916400593078714404) (lf 16980385985) (lf 16980385985))) (node (node (lf 10920940892388331929636) (lf 6420241642551826022428) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12027736550504451858498) (lf 8265105211006091182126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 138005219573878) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 9076861030542101807152) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899282953) (lf 711654507528044572) (lf 4899282953) (lf 4899282953)) (node (lf 3691421747) (lf 7896017198347805163550) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 117661166649416) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167116) (lf 8560172030501967134728) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 810733704834072708) (lf 1080958479508570156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 900819985864507432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 1130538755527983112) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980628) (lf 828759098391920660) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1335331) (lf 1008918479804039244) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 112161729380396) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 1098968479434702884) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567))) (node (node (lf 11068532859376786292772) (lf 8855247889082935050268) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933166964805) (lf 7822320306140008218676) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 1044943975603830854) (lf 16040927463) (lf 16040927463)) (node (lf 3293515) (lf 1099005864776204392) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1108019661100728436) (lf 1106053)) (node (lf 11611234469) (lf 8264961085922410414108) (lf 11611234469) (lf 11611234469)) (node (lf 4899528713) (lf 7896125296833490157620) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047))) (node (node (lf 13422895238) (lf 819740898585133084) (lf 13422895238) (lf 13422895238)) (node (lf 12282388627) (lf 100066161770526) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 9298113886230101524552) (lf 16309182611) (lf 16309182611)) (node (lf 7584211047) (lf 9076770936559321677832) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 918829992434565166) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 900825483422728232) (lf 12886417590) (lf 12886417590)) (node (lf 6510288981) (lf 747682759824424974) (lf 6510288981) (lf 6510288981)) (node (lf 1135041811574325428) (lf 1044936278552674324) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1351843) (lf 14228414548) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 101166211096614) (lf 15101321375) (lf 15101321375)) (node (lf 3408153) (lf 9076689887159191650340) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 9076861061328427384936) (lf 1409359877)) (node (lf 97318524510375) (lf 117658213859356) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 9298023804341949300790) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033582820) (lf 1130538762373087342) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13758734493) (lf 819744752982736926) (lf 13758734493) (lf 13758734493)) (node (lf 103916265447573) (lf 7822338308443889827870) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 131955623329876) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946225) (lf 6125057700878335901710) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870385950048390) (lf 1008913530995081268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 963882476215304232) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 1107970730014720014) (lf 761883) (lf 761883)) (node (lf 135805122822326) (lf 828753600967917590) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1026919682161262724) (lf 1008922877850550356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 7822239238048180518958) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 882802294390292528) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 1107986674543935526) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 954849988058611742) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 9298122883533751631926) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 6493992579054663139336) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95668115988618) (lf 1134993975838007326) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424633258007) (lf 8855446048566051340318) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 1130481580922486792) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175145137) (lf 9076590795872761413646) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269899) (lf 12885450816) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 1135030259721961512) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 792718756635082774) (lf 1728667) (lf 1728667)) (node (lf 1711436585662906428) (lf 9076843001849941131286) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 26940786663461) (lf 9297870667660967264284) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 7896125293534955274286) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 138001998348358) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 7969876242132420296752) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 7527055295275178770462) (lf 7583703081) (lf 7583703081)) (node (lf 7584096333) (lf 8855392024062220468288) (lf 7584096333) (lf 7584096333)) (node (lf 130307900154029) (lf 9002803816279254106120) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3557007381) (lf 810742501865848876) (lf 3557007381) (lf 3557007381)) (node (lf 100617327796375) (lf 1008901980485435432) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 972862740790706184) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 7969669061156398088212) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140077751713934) (lf 954873077803057219) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 7896026213243641315372) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 882795697320525860) (lf 16980386013) (lf 16980386013)) (node (lf 138554573062336) (lf 9076590807967389319204) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 11745468587) (lf 7527055294175667142684) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 7527091336166825705524) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 972885282054144068) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 1044942878038360132) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 9076861041537218084932) (lf 1597573)) (node (lf 15906250925) (lf 7822284264148849655836) (lf 15906250925) (lf 15906250925)) (node (lf 5973286981) (lf 117659824472116) (lf 5973286981) (lf 5973286981)) (node (lf 15503777959) (lf 1130533263338471512) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171595) (lf 10940022812) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 9297978755151535980574) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 117661435084876) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503521126143666995246) (lf 6051198666989325418510) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5838921751) (lf 1008901980485435427) (lf 5838921751) (lf 5838921751)) (node (lf 499739) (lf 1008911876090232872) (lf 499739) (lf 499739)) (node (lf 794713) (lf 138001058480142) (lf 794713) (lf 794713)) (node (lf 974935) (lf 9002983966861419020308) (lf 974935) (lf 974935))) (node (node (lf 1351717) (lf 14362001475) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 138550008840236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 1130512369261789222) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 8707908128071660404772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 8265096193911231774748) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906181) (lf 112162400469046) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 6124958618387998687240) (lf 7449976939) (lf 7449976939))) (node (node (lf 112161730035850) (lf 918823944785068062) (lf 112161730035850) (lf 112161730035850)) (node (lf 134702591025301) (lf 9298077834343338311710) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 138552827412566) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584194665) (lf 7305649321597894688782) (lf 7584194665) (lf 7584194665))) (node (node (lf 5972877321) (lf 900819985864613942) (lf 5972877321) (lf 5972877321)) (node (lf 1466523) (lf 14227767336) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 1130494775867523092) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7986815065) (lf 8781442895090918227990) (lf 7986815065) (lf 7986815065))) (node (node (lf 88859811084653856798556166) (lf 1135024764781297750) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 7527136368864564609070) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1130522265537675312) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 8781623047872106397734) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622121) (lf 1134993975837786142) (lf 35737416622121) (lf 35737416622121)) (node (lf 5167996997) (lf 109964048269376) (lf 5167996997) (lf 5167996997)) (node (lf 68727060930605) (lf 8560027915313891016712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 401423) (lf 105564055535656) (lf 401423) (lf 401423)) (node (lf 11437512784544503578646) (lf 864785690750451752) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 738675560167014408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986896947) (lf 1044936278150021134) (lf 7986896947) (lf 7986896947))) (node (node (lf 10478164998020038606868) (lf 1008911876090257472) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 7895990184446622285868) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 972862741730230294) (lf 6510321749) (lf 6510321749)) (node (lf 7986864191) (lf 7231871364596804927524) (lf 7986864191) (lf 7986864191))) (node (node (lf 57727649128487) (lf 900805692213231644) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289221) (lf 116559910174766) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 138004280049768) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 8707836077074692112432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607919) (lf 8855220868584682405918) (lf 132504104607919) (lf 132504104607919)) (node (lf 925769) (lf 9298239982621621616704) (lf 925769) (lf 925769)) (node (lf 139104396091597) (lf 1044936277747367944) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339626131) (lf 864785697394393132) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 900818886352863272) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1062934733338279944) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576213) (lf 7231862348601457147924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15101075613) (lf 13690830883) (lf 15101075613) (lf 15101075613)) (node (lf 4228309023) (lf 8855301941074556616748) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 972867689868099620) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 1044936279626416164) (lf 3195139) (lf 3195139))) (node (node (lf 15772016811) (lf 8855220867485170778140) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 7527136372163099492404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1130533261996294212) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 1107994372333289542) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 8707908156658962727000) (lf 1597575)) (node (lf 26941189316623) (lf 9298059818845317169180) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166948361) (lf 8265096207105371308084) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 1130533264412213352) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 954848888547205148) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950764670996) (lf 8855301933377975222302) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102762974726248130400632900) (lf 8855392030659290234956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796782) (lf 9002677718788222386190) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145171) (lf 1080959579020197934) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 13422362664) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 1130512367651176462) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986896951) (lf 828752501456273430) (lf 7986896951) (lf 7986896951))) (node (node (lf 88255274378863047984037892) (lf 15033983072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 9298122878036193493036) (lf 12953575609) (lf 12953575609)) (node (lf 1843421) (lf 1130533259983028262) (lf 1843421) (lf 1843421)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 8855446047466539712540) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258756) (lf 9298077847537477845046) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726091) (lf 6493920521460625080328) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080497675) (lf 954849988058832926) (lf 2080497675) (lf 2080497675)) (node (lf 6936804533563976614036) (lf 131951999451166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 8265105231896812109908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 9076536752677232869390) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 153937533648904) (lf 963870381587218467) (lf 153937533648904) (lf 153937533648904)) (node (lf 2056347) (lf 16912449576) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1130511268542185492) (lf 2056413) (lf 2056413)) (node (lf 206716105719896) (lf 972878684648833046) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 127005875364007) (lf 711654505716105244) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1130533260654116912) (lf 1990851) (lf 1990851)) (node (lf 3457321) (lf 882806693846089776) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605737) (lf 7527046288075924013086) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758980293) (lf 7896125303430559924288) (lf 13758980293) (lf 13758980293)) (node (lf 68726792233005) (lf 7231871349203642138632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 112163272884264) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 963864884028997672) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 792718755695558664) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 7969885230639977381902) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832345237) (lf 1135012667535679552) (lf 14832345237) (lf 14832345237)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1107970730551590934) (lf 6241820749) (lf 6241820749)) (node (lf 210014103650366) (lf 9002758795676143108132) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 57727112224777) (lf 1008892084880736284) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 138550143057966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 138005085356148) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 8781695110963702595632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73733) (lf 13086556195) (lf 73733) (lf 73733)) (node (lf 131954281685166) (lf 7527082316872943042590) (lf 131954281685166) (lf 131954281685166)) (node (lf 5839167571) (lf 8855355999663247949896) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590573) (lf 1107986672530669576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670533) (lf 954857689941966892) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 963869282075574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1098963530357309448) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461493) (lf 8781388850795878055956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123158188507292) (lf 954875284275494988) (lf 123158188507292) (lf 123158188507292)) (node (lf 516127) (lf 7822320301741961707564) (lf 516127) (lf 516127)) (node (lf 1826911) (lf 1130533259848810532) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 1107986674409717796) (lf 3416479) (lf 3416479))) (node (node (lf 59926672416811) (lf 7527082315773431414812) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1130538759554515012) (lf 7449927719) (lf 7449927719)) (node (lf 3227975) (lf 1108004267937939544) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 8781713147352444665944) (lf 1335443)) (node (lf 61026049777679) (lf 8265060165114212745244) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028745) (lf 7527136373262611120182) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 1130534364192292972) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758734475) (lf 1080949679992627228) (lf 13758734475) (lf 13758734475)) (node (lf 99517816152213) (lf 7896107270340352737310) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 8855446073854818779212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407344877742) (lf 828744804337893390) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 918833285130903604) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 1080973869248479272) (lf 1548459) (lf 1548459)) (node (lf 123159866687688) (lf 1130533258372415502) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805928259798) (lf 8707601875600417259542) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 125906229436549) (lf 16912769148) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526449) (lf 98967723868206) (lf 12953526449) (lf 12953526449)) (node (lf 1892581) (lf 1130538757541249062) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 9076590809066900946982) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1613957) (lf 3162479) (lf 1613957) (lf 1613957)) (node (lf 8781442908838841073806) (lf 819741997224230942) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044953874296258696) (lf 131953610063926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15772246187) (lf 7969669054559328321544) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 1008913529518686238) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 8855392005370522796062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 9298167936022699835476) (lf 1761367) (lf 1761367)) (node (lf 16175194289) (lf 828759097989267470) (lf 16175194289) (lf 16175194289))) (node (node (lf 221195) (lf 900825483422752832) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 1008923970718318632) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 1130534358286712852) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1107986673470193686) (lf 2056427) (lf 2056427))) (node (node (lf 1035927981531652258) (lf 86871887822876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 7822320302841473335342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1107982275759226928) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 1062950678941237296) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446957) (lf 8264916051025648255006) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480325) (lf 117660629778496) (lf 15906480325) (lf 15906480325)) (node (lf 132507057873101) (lf 828759097586614280) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161207443) (lf 123158389325864) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 864786790262095912) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 882790748243132424) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 9076861011850404134926) (lf 2007157) (lf 2007157))) (node (node (lf 10671546511) (lf 13422362659) (lf 10671546511) (lf 10671546511)) (node (lf 16980091053) (lf 8264952087519248678956) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 792723704772952100) (lf 6241755165) (lf 6241755165)) (node (lf 16175079617) (lf 7305703376888051138596) (lf 16175079617) (lf 16175079617))) (node (node (lf 10920940892388331929608) (lf 7527046286976412385308) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12027664485213765386246) (lf 8855401021365870575662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 891820483057057819) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 9003083061446384140336) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9195012228) (lf 89620666974236) (lf 9195012228) (lf 9195012228)) (node (lf 92487031301390908245950482) (lf 8264952079822667284510) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 123158724870216) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368016167084) (lf 7969885227341442498568) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954848892909928580) (lf 1135001675037114412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719541) (lf 12214255656) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 698140415144149006) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980596) (lf 7969786154746709934100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 1080976071694614604) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7822338316140471222316) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 1130537657895387172) (lf 778327) (lf 778327)) (node (lf 3358987) (lf 7969885242734605287460) (lf 3358987) (lf 3358987))) (node (node (lf 11068532865974057410602) (lf 9297969746852769595420) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 57729259987013) (lf 7896107282434980642868) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375)) (node (lf 3178833) (lf 1108013064030961768) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p34097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189a8d8c859105616728cbc5d3232d46be0c481c2a35b180421285d70c5146ae3fc868f1036211a8d4c6c70c55469e25882af0e05081601d81530122081405451a582a603fa8d1c3a502f1468610c868ea33f1094312519d85c6070a8cdc3a700560efa8c7c3af231d46662e98603232f1b04313519583de0ce28c7c043231d464e0c085fb0361464630184aea31f10bc1eb518d8ff245e40d7518b87f2021a8c4c2c3060d461e2188086a30b0b941835183874646062cc8764a2ff054c0038013095603fa106c20d040a0ce28bec7eb0fe945ee1cf8306a2f3206c3d851778a7a118a867c381219d45d6302907722e716c434b44d989b213542a651718fe620d28b7c219035d45b633f85b10df9443e1d385cd091e0efa278c3b1084e443a277c4ef0a7613c2853c06f214d45ae23e84eca2d31b442f085ba90530ebc41451678076054c89c5165859645628b1c39f02e10bee2fc84c707c50be617c832505f54586019913ea2bf17543145159830245628aec00b000e04828adc007024545662f8805703610fbe1d883eea2af10d404342c180d20fca15ec2c1063a0af2847c06f211d45561a0833b067a2d82094c03300fe004405641258252004c0925153830e00f40d0470781ae03f2380c7070b461c02431c55d21e2195c0ff88630f7b21243de51518dd21bac634514f811e02a28a6c6d10dfd452e36885e10dfd45261bf82f2a28f16e4011487188e211ac648422590e208928a2c6d120ed450e07c82baa283023c060513f811e02b2393c73b0ec91c8e39185ab0e4d071630681c4a1d70dec875513d811e03123ebc87506321f9c3eb4853859e21bc3e7c8530f9d44ee390871f05e213aa89cc08f015544de0a38141015544d623f86dca267023c06150e3a1c63ef2898c18b03d2008a897c0150b7544b62fd912b87520f82803d0070e623fda894c3a900b60f8a893c281067144963968ff0a247010c07f5121831218242dd511f8c3e06bc88ec69d10691ffe3f987fea1b3004c86c511b883e1014672511983ce08ea88bc6e71a81445624b911390c220164298804a2230ebc218910f80720f5a886c5bb0e7a1b5c2a6510b8bfa189a884c3190fb621ac3e8485d86ce0e2a3bbc85d0eee441e40f858ea20b2184428c7350ef31de4428510386821d12880c5530e850ef61d383bc87bb0ea41ee47f390ae1fca0cbc17f032d43fe02f8080a1fb08ec34c50fb8bfa189287bc73d21ed43e61d385c308220ef287bc6d30a9902ce06b80fe815f02bc00480b2a1df43bc2c750f5827a0dbc085815aa1a70d9c86950f38dea1bbc2dd47518e1e1d42878c34b0cae1d22877c38f21db208c41287e2a1d7079c13582408ee31334082c80f0f3d0406080800b020902260c380370bc60ab40d340878112001c043476f800a1dc43b750e98c76112a873c75721cb21a440e478990a61e22871cfbb0e5e3f12870c5c5032d12be0c482e10385129625284af0a99437e0c486030381437604a82350181436e2ea8626a1b3006406150d785120ce286ac28105e943460af90d10181434e1a0838ea1a3006409150cf8b3205e2866c0d7024d432e1d78187008a008a864c47d0a9920fe42b883e9a43348c690854ca18f1ea441b50c58bca01141ea47ef90361fba861c15f2183048400c80c08f5321643d450bf82be031a85ec28f060542ee30090b4a15f036419c47ad82be42ba3bac7750f5942e61158227067142de04b80c287e30ec41f850b587620fca859c6070c1e08f2853c3b1214d1e6e8438d0a81ef03dc3cd50b18d060902857c0c3215b006409050ab8c6a1a52854c3a31e55429e30783f2a14b037409050a381ae048207bc86b103903c607b80f1004542860f38240a13f15ac25a509d8c160fde1d883f6a1370ec430783f6a133062430781c4a12f05ac556509588fa12ea41ec84b1079424e0b68aaca1231b4437e47eb90b21faa847c60f0385202e435880aa11b1e4440f47bb90be1eea845d041103d20464128810901f1de440747ab8fde206c3d547cb8f96214c3c950898fd6216441b50878286051c06150378b3a40dc41c50858dd20d1c3a3508380f2391a840c6050d2941fe0f3823c8c5b167c390462b8c56167c316507d8b5616c434a507b8b3e168434a50798ef6219283bc6050e4141d607d83cf0979414e1a49052a0e721a442d5065868a4192838c2fd065a0912837c18b031a0ce2836c38d20661d5a835c4470a9941a639d835f0cf61d32833c065018541962b086e90e8d41261b29048a0c7412c1c650618fba1e4642f8790a0bf412c1c54b7b86820cf45bd505d852a416e3ee87c990be1f2282cc3b3076a153282bc4f908ee126a82ac269071d414e2b0864f0e914146140904e942f0d0419f8a16a09f079c1ab8338a09b04ec2b0814ea09741043ee504984fa0b3a823c5610e8d20a62f083d68f5f1e9c34ec8570f5d1a6e819839081931a6c2d4869c818f031c00880c88fcb0e2c3bec77d0fc91db63b688290b3921c63ab88710f8321243e047bf90d61efa822c0d70045410e23e84b6a083217c42e503f8fb640f6435879aa07721cc3d1c8250f4521a64358868a0730d5c109503790ae20a281ac38f206721a443587da8f030c4c0ff477b8ef61e5a1c9c79110be1e021c8c39306160e42818c13d0afa0da40ad502f888a118a816c3650721) (ReplayFast.packedGroup 6 0x3e0c1028ef09f0717c41d38053030203540178f8321f21fa434e8005017206ca7c3d2771efd3e167c292771f013e1604392310e621cbc27a916924ee3c6c21b8f851f0d49de03191c6a2d348e43988f6b22d23dd293ac45321f13de693a842b1ef149d67bf84271ef549ce3f487f3225949c66ad8d5d1ea648c4789812d1e9a08147744f1f82a603fc054848b041e0ee42e48f8a9dc33b840178491077611342298129041e3c7a937c7d5060d49b622985c907720ef4245802f234a3bd2935c58b02e549a61d282789f0711342298129041e3e0a791c3a10d7e09da790cf21224a3c8a933c60707ed499616b8126a3ff083c7b84eef825a3bba868c05321a13de62188f789ebf0fe47af4f859f0a469c8fdc12d1de145a630591d69ebf3d7c17d916923f647fa931c3a302f549860678f4aa3ff014c7c390d11ecd44768ff86b52239497e0a98100a4bb1594231525b889a114c056820f1f15496607980e2a4af17341df4c2b95062a7c0858c2a9507043c0868a82a4ab043c1f152539ec204b477552518bfe18a2927c7f9021a0f92926c0630101492e78980531e363c7478a81cf21a1492614180e2a48f018404152458bfe475a921c28701c549067b78f4d039e3d6a91fc7fd0fd948f62588828a477018c1f852399eee1cbc7b752379ad635b42a6507186fe41c291ac0cf1ebd447688e91b2a46746cc2e1802f106e1fac1df52298bde44aa8ffc053042e17c40d751b38b86187a8b9c60707e945a6896913ba2f2464a892c6d1241d41d683a912ca23f17741ea50e18d7618aa868d12d0bf6085c83a50c3a0fa483a83ac7fb0f6606ba435c22f10c718240e0485f8c1e0fd242cd05923fd215e306913a909700ec91448498be2447a422c60522e50bc62fa82f0906317d4347482f8696218a416c0652185209603290d08f5b01943d6482380ba01fa40dc5d3236520661d7916885f7016c17d48178e56449240ac17f21c11d462bf87508fcf15ac83a414f8276053a0aec13d02b906660bf819882a304ec0a8414b8276052a0a6c13b02990ee61d383b887770e9c1dd43c1874e0f020adc13d02b506ce0c081b287c70ea41f141af830206ba0d6c18103590f7e1d483de87cb0ea41f247a58fce1e923ccc7e70f311e363f3878c900f20944114801904a201a3c5c8250f15110e40d84428ee7206c3b947f990361fe23dbc8490f6d1e0e42487828eff217c3bf431990be0c623e1c86b0f850236435808c8f9b21ac3e6476b908a1daa3fec84b100109fe42c827e800b215c002459d906216723e9c82f0b391f16416859c8a5f206429747c3902a14ba3bfc8170a5d110e3fe844286331f4c18c427f8f8609fa3b5c7c504fd02363bf808c800b1dac00247738ee600128b6c74b0bb645b28eac05523a948c602f91c6a327016c8c942c187620b0289ac73d226944b602d912ca1d30ecc87444af80d612ba86ec06721b9038e0a280e28dbb1cf436e41f3831607ca0e0c189038106fe0c481be88970ecc22541a7830e069a0d1c187034506960c381a4837b06240de43d3875e0f4a1ecc3af07b1190639f864087eb0ec41fa428d831a0a32244c3b5091106860c381a082cf050c0b3474d8e761d32823c34d208d0f561d783d487a30ebc1e851e58c1647928c8c06b232142660379098a18b0ebc86250698ae241a2917c05500b63a9a916c47d09d148ae1518338a453054c913c0fd003202a288fc1cf223d489630390b4a2fb45f4895522380c201fa8dcc5dd2371488602f807ea43f09dc13c87d586fe41423cbc797063220943ea521d807201fa90dc15f01811f66030919c8f671f643d9521987420c2290bc38302f1485616a8338a4270e8c0bc521180fe0024062520f8c0a1c7a88fc18104321aac88f520da23a187a905c127001601fa1f0c3a90f661f643fd83e0a2e345c430f5209888242d2903c18905c618340df5205812a03120e1c1890386070416a90b8a33b06248ce5203903e200e42f8802a40341841c451f5875247d28ffd0f70a9a037c24451fd82a60e940bd5173a2e61c7a1dfc3a7077d47ee1618722836306040d851f986b60ce28c6c2e1060d0bc60c091d5043e46320e2c06b03120bc40e251f78da21c82847c189211d47d626183e2a2df06048b751f3a14e0be28f8c2af23df0e8c184508f85c2423a8f6c06907ed47ae2e185eb0d56187a8f4c3a32309469e36885e1234d4676306919ca3cf0f0c28d509b80de426a419c7b30b3a1f6441951e5876201b427383f490571a3c2ce884110b220aa8f1c56b096d47861c381709077216441d48439096210a860c181232606bc16182152181463e2eb918ea3bf00e4040518f8956463a3e8c86b0fa20c628eec39f04f1467e300919ea3b70b0c1d18306a3b30d5c15f51d78da21c7a8eac5f52255474e01a808087e70ec4300842d07e547460c4908e897b12b429044b9897214cc25e43d7875e0f5a8e7c03500fd47362ea91cb8bfe189a8e4c32d0475471e019807ea38b00cc04051b9875e00fc8dc4205873e08140a9817106120c1c1c0829b854e0a6c19c51c38c5e196a8e0c153015546fe0a98170a37b16b42d7802285f70ea416582fb232645e68bc87f8a377057c89951b988be0f528dbc45d08ae15328cfc5d7233d46d610a80c4a2f7054c01d80aa85df0b0c8bd42e985d20bbc19c51b38d86)) (q (ReplayFast.packedGroup 6 0x44fa8edc043247945be2fb916ea383054c8a751b58bb2469e15581a6a34b01b485d51898ba20ef28c2c4450c8145c614082f6a2d3019490d4205840a400a892c15f1e913e3e0af82d780ca44ca102c39f00a23a347c78e251c46033476f808f040a3d240af8065060e0c2406082dd05ae413a88ec06f0385433e0958f48a13b014403c8e8ca0eb0144746812b20060aac7884f958c1e0702102c0511d1a3894711812b040a3c427c7c6c704f13e3635a84050c3d3e2e1fd90d09f0f45c48954f85877a422430f4f1b80ba023c78d4f83886a00dc87f4f818bc6069a7bfc5d903493df63d488370c3d3dee3f88775033101467ac8edf00a2033c7ee4f798986100c1f14f75806e02027b4c6030bb23d7e8d781c1034e1f540d24f238bca069a028c0511dc23ed2041c5e5034901467919021231601447888f5f204e3da402f8083201e00bc2488087085a405489687f50fd60efc2de85d11f2600dc7b9c20903493da67b48f4887e7018c1f94f6980a23c44791812d20413d7e791902100a23c447af81cb1f2600dc910812d1e913d7e8018f591dbe0144788918b1e463d7c7c9902101121cc48154f5f8be2014c01685c51ebe205480181f51ed220d434e81af042a3dc61cf82729ed3187c35091dc9ebf17c43d387a90d3a20dc0d7861f042a1a8413b83a120053c8e8c580511e22021c218842b086a403c80a9027005e44b43fa87eb0f5243e4226812903ea08247c981cb10293bc601b81a085e3018c85d405185e240540318051204210ac8e942f1806a488c7da808700a2408421a90271eb23b7c1fc803520060bc40e58f9304120aac0d042f180aa17bc89587fb0f6606bc17882151e4640a2028c03500a248847a4405180a249dc80a4051806a488c7da85fb2006021c1fc8ef10ff61ecc1cf8f591dbe01448c481b3042a087c13b86bf2051020e01c843301053d7601885c50c3e20dc3f587a9077a065c22681f522c13d6601988229ea33f74119913c9e9f17c488e4f25806e01fa78fc5f103a206ba78ec5fb00b6086483a4f1b8bf6016c34e91b5035d3c6633986c890c708e44314f138046044c0604ef987020bda77bc5ef106a3bce3f9912a82ef0e940bb4ef180b247d2777c4c31e2d02e605c8ee180c2471a75bc63901a93ad62c7877f103d3ace14082b69d6310dc757c03924453ab630681c09d57054c15e4e99851244d26bcc1ef0b751dbe10d868e8c7b16a433e42ef8c7a035604881f28173021c1fc82ef01723a9c75492771d5e48bc2fd92311d320354758843508623acc75681cf0d6a46cc41a869d0fe649548ac40d581720bbc75492311d323a9c04392771d5e17ec91783f909860f8c3fd87b31d56035412891db036503560d882c30216143c1838a4902da2cfa05cc2ef24c2033c04380b9086610d41fc8d79225a1fd43f582ef24623d847ae8f15025a00cc8e38eeb1eb600440098153238203f407f844d055e122c7b285cd077102e6067808707f235e489687fb0f661fd43f585fb030201541ed83a905de3d8c918924b1eb600cc8e380111d6a3d847af84311eba170c30c8f25089a47040558eeb005e03541df876f091602e428d81b302de462275acf6307b613d421b872f0e623d9c7b291a724a53a3e2c581789af30bbc93b92349ad741ec88546c38bfa0eee2e986b70c4d0bbe04383f907763a9c6b58eaf245e17ec6bc8eb1086a10c47598ead0d860bba6bccd051a063aac9188e99025a08147474d6b885610b40318eb11d661cbc84e8eb685df3aac2e1912d0ff63c943d982ee8d8711342298129041e3ad2177c61905de06c21ddc087077610d49388087077610cc216843507f235ac7bf8f7b225a1fd43f58033238e0044009925b0d863c7c77946c38fd600bc1de85c91f161b0c10791dd1ed935ae043843307f235ac6bc8ee1006a01fc0088013225a1fd43f58153238202a407f844d041e122c2b583b908c617242a58549040a3dc2770c6c7225a1fd43f592311dc204b47768d2d1a560e7c774c307243e0c226bccd691ace48c478c8f69040a3bba6b5c087085a3dac6b68d6b246208148fd8f1a8777021c1fc8ef100aa0eec7aa85ef22561fd43f58d791ea610c47a785c30b3247f428d8ee91deb122c01783be9af33d541ed84f50e5e1cc47a684371eb23d5c1cf91a7230a3ba40968f128777021c1fc912d0fea1fdc3f587fd1dee35e47c484311efa00cc8e38011002649b47c7820f025202a422681531dea00bc1dd848b0a36162c0b784730d4209e26bcc3f9225a1fec3d985fb00aa0f6c77c839f060e0c2416182810366085410f82731e3a10dc7918d789e4b1fdc3fe87f50fd60ee4239848b0b16146a6bccd791af6433c1064f21870205e278ec2c3036608542188f231f193be61fc912d0fea1fac7b684311ed200cc8e385c300263be487c83b9005e122c8d28eec9df3113422991ff02513bde04383f9225a1fec3d987f710860f6c27a84370072488477b8d751ae63c747b7812d040a3bd277bc5fb00aa1cbc3988f51073e0c1c18482c3050206cc10a821f04e60d5c790812d1dee0abc7918f949def3bdc15f91251df13c867908f249ea31cc491c8f171eea130c8928f73043e1aa44188cad0c5e1b147b84ef19de249dc7a84ef1810e3e149188ef11f0210ac7c44ef19ef23e1c2158d6b1ada3c6c7b5839f2312) (ReplayFast.packedGroup 6 0x34527cac06f1f294cb60a0814302e14cae3cc88670e91382e2c19287207643d26fcc217159537ae0a081432655379e6f38e0b07fe10546fc4de79bc237ac2048de69c1737f41fe8e0aa6570e8c0b8532586660ca499250fb8ba61adc87d53298c06189a0bac141028605d2993d1bd0c494c9611e80caa64717fc97853218282050c0b9531f8bfa1a5298ecce307fe337a98dc41f0822337a1f1c04f07c54c6631a9120a62f170c2e28da7008a357a8a3c145028e16dc8a3531580fe10ea8dec145028e46f2989c21f17890f963d887f907c94c46203841d1bf14c3e3fc8846a61b154c100c57d0401032e0a3814301954c2e1b4838ca60f4c1c2199309a612071c0e98cd2a613356c0e68ccea60f4c1c0ea81cf1ab54c1e6b981c71b254c160e388c89efb07547be8814a43f183c037921ea607197c33585baa6030ed41d884eaa5ff17742ed84b2a5fb418c3a452fb8f9e1f7a31dc73f0c76153297cc18b031208ea97bc55523694bd608a811b00454bce337857108fa14541e192dd096640bc87952f189de13cc23e8520a5df11f428a84b4a5db07b412052eb875e0ecc231465d8cd219742dd52e98de21bdc2dd52e78af64054872858ea5cb16ac2cf8702a5c7110421c860107ed4b862aa92d6a02b0dc480a52df8aaa4b5c846858ea5bb188496dc3e7086d4b662f080a307ad0c362a1853d09d908060ae80f781ee163a0fec201061a07f296bc34902a14b561be8768a5a70fec2098e6aa5a30cf412592d0848701a4279423f84860c9c11f52d183c607fa967c66f08c54b3638482f4a4e31d548229270a597155c3bf52c990de1d52963c38b258b40cc3aa500f8fa20b340f0900ea5871ba43758c86a5831a0c0d4837b047906fe30681bea57f154c84252bd83c6093441752bb890a038a94fc0670379218694f8860a5730ddc2c18756852f0d0c0c88296a56f177c0d2526d81ca49b295ac55d0e911f5e388827d0fae1d52959c1b5060944163879105208d4ac639a90450ea942c605a90b0a55f0c5c14952ad8d121d4a955c1a30bc6177c3a650158af64052954c6191f994a9e3878851104143c62ae90f0a54b0c4414a44cd88ee13e426652a38a52126a950c6430e994a7e402849aa53b06d48a446618cda19842dd529b86d649ee2bf927aa5330dac3aa529790ce427294ac3470dda1d1a949c81109994a463018624a51f1a243ab528d85020aea945c6191f794a262278496a0bf417c3a352878b064082801c5590e6a400c3a3528587164a0e8258748a50306a4166527f850e12040714f9b83923e6a404c799101149f63be8854a4f71c3c3aa527988fa13aa938c6eb0e6949b636f82baa4c3039415e525b80ce008a92bc06d214549561bb8755249740ec0ae51fb8c160fba8fcc8690ea946d6073814ea2b3410484250cf865a084a860c5590dce1d1a84ec6e7208d41d639a90458ef221ba815c37b0481128e251854ca04f1c643aa502186e240563888754a01f06a411e50038ef22182408c81110e53f7643087790e713ed6225854c80a3010402841a1808206827c9c1071ea31c2417b4f498bb2068a788c06d07e13a362ea8e229c4b019482242058bf606ba0abc7030dfa0a048fc405181b603f2024c15723f601a402480511d1a03447a8415780a23a340ab8f93005201248fd909d1c4a08143d3819703ea03447ee82331ee2400a102c205202a01248fd88631f6a1fcc2fd80511d1a013484e869d035e08548c983e3217e043c7a44e2582ae3e4c2e29027009216f4711c5fd0d76189a1f0c0692449055e02480511d1a49540ab83f9244a101c80a4157a4aa01248fd88631f6a42741f090150c0e48941fb90211e2247fc81590c1204e1704867842309ba14548078f4902ae1fa434e91590586400c83a830482af0144746802b0092389471183bd089a43a426b900302ae0aac08050cfa0423c448ff902b2182492c8135021a4aa0f8480a80490c0e0fdc0288e8d0262408426e90cea24b125492b50c1808246d480143e1a00601248fd88631f6a17ec92a80511d1a013484e91ef20ea0aac7a48f11224a43040288e8d009247ec4318fb50bf601341f05255a3f601947a4900320ea47ba431c06710c5494e3e887b903fd492e3989020a47b00f40d252398bb2442a85ed0bd033140a62f29028a46b01048da522f8daa0a3290fc5e5008a3d7a90dc1c10faa46ba8ffc0410bc60ad40d351fd8bca01141ec50e9812643a28fac5b10b421c0a8ddc2ad034d40a602283d6840b08148138051083e3a3226bc4d709a61532024c205204e0144746841f00913b7e116913c809340a40288e8d008e012c0248f4923763b7a814c205204e47fc7c985c5243647d480a90290bd642740288e8d0d52033430f8edf106e20d403487a90d3a20540cc81f5051e212c788812b224a3d248019141211e47f28ffc0511d1a47fc0668edea3ff47fc78891f5202a01a4899912580a23a340959124a3ff00f48ff4f1f843e3c7a90dc0511d1a009401480271f263c448ffc0511d1a03340688edf1fba054c104914ea3eb47d401f900f20524274102902700a23a3402785c31f0d47f610a8f1f1f6947ee76f8051019a3a328fac0511d1a013c8148205204e42747c385bd0b8a03447c98f731fb93e1e2f586a91f0d08160288e8d040a03447ee51dd8ba20ef40cb844d03ea))) (q (q (ReplayFast.packedGroup 6 0x32e2118cdf085233ac66b86b507f2334c2f88f4f2366331441a80690d3a1ec430380cb07ee085426e81af00ae332a3d8c06926490ca6194802719de46e434c87b1263633aa3d8c5d30c0235bc3cdd3490c490ca601386990f3633ac8be8d6f198a335c1d8833306523744669823b042e2ef23cdc02719de46e466f8cd70d32206c35a8cff0b86001c683883723d6187c67985ed22e6136c67d46998f62009c34c879b19de46e498e8cdf0b86338c2f78cd710361ad47c6883719fe341e3d487eb0b86009401d803d077e33249a08cce99ff206c6779349163d1ec634c91c50f361a6402e87b119fe033c68a4cff90361a643cd87b106520184199805d047615042a5805f19de14e42a38d0b1a0e33fc2028f1d05f6349c6904d0b8d321e6c06787b186520184199805d0476050c6d58d0b080a2ef405d8a9a8f371e6c6fe802719d636c434c881b238a01746af80cf265d1a663cd881b07f21ec46b3843100661a646d88dfd1abe421c0678d189abf018402e8d9321a2346234cc699225e33ba34cc3f9103633bc19981410a820ca42a38147015202ac0fa844d0cce0eec6af804700c2017402f8d9904761a6427980b90b8a1eac688cde11b1643446884d5f8282051c055844d015207d46af85c30f56421c6814d5fa10e361a3d5c0310f550eee6af8da700620eea6b3c79b19de359c21d4d83a24a0a447bd47b18f621e6c677843b007e4d223d8ccef00664d223cdccef0d82009c3cd8435085e335c67785d310361ec4885934a8f6333bc2e993288f3733bc2e9934d252233bc87d87b1000e05040a3879b03ea02a23cdccef0f62001c40d80270ba64d343cd80471b0646e402e8d99903636646778141028e02a41088db89b33152c2a085390a8e36646f88e031f1634826dccd031b0e351c3d3869d22de033c6834d87819e3442681c0cf1a05360e013881b19de46e49a54d47806217440cb47b19036009c67785d3269a1e6c8dc87b100664d2a3d8ccef269a174c993479b86660ca411e8cd71b56360c3cd87b100664c9a3d8cdab00b636e40a1805d00be342c6c38d47043e1ec49278a68a69b1b04677534b99c633cc66f8cd307f63c729a4c141028e02a498bc673015545f60349086a1fb0ccc19490fca25f05040a393489b7f019c899402781a2009a695c017225d1e6e2fa85fb1b310eee40d8cef0282051c05580a9089a07d41088d5f0ba21eaa013cd2b22fa36ac203802710360eec2ff8dbf23790eee01383330652050c3cd80cd1a16019c1dd93168f570ef43d581969b7f36fc0668d0b00ce01946c182fb1a8d4c5e11e80c6a2fb1e6c03480cd1a150eee1dd8cee9de719f4052867e9adf001c85d402780e633bc01383f923724c6c6b74d7d830e00f40114027804e35be0688db09acf00fc22f9136804f009c695c00701a21e6e066879a804f009c89b8cef0282051c06880a922fa1eac98b40279de633bc0a08147004a00ac01480271ace177422f91b907b202c421182111ade34ac25887311af9359e6a58d669de703447795349842202a29a0c0eb03313bce7798daaa62f113422f90f91b4d45f640d8cef03ea084440a8d5e9de7013c6778141028e4d0440d8cef0282051c77980ab0152113422f81f50422369c87c8d5f0fe21dd440a4ef38bde206c0a0803d1abe45f405781f5102a3bcc3d3517d807e369c98b85ef089a45f41de5341804a00ac0148da71abe117c10880b0a613001c8434d279a4e37363028dcca56f170c1de5199842a373631a86b90d2d361e2fb916f035e087c685481b99de206c6b9cd871b9a352c6b98db103ae357a6b9c1d903a635ca6e6cd871a66335c6758d4b03aa333a6d1cdcd03b2368a6c3cd871a9700f46a54d879a6646649848d831abe072466b4d638e96356e1d087629aaf010495b481b903633ba6a9cd5719b5206e40d803d256d353e6a78cda9037458c6998cdb1a66458c6a9881b1aad354e6ad8cda9a9b354c6a68cea9ab7361c0e48d629aaf37340eb8d629aa7354c6c981c91ae5354e0e881d71ab5353e6e681d11b0d353666981cb199d352e2ef8211034934ce9188deb1a6600d46a68d331a9e3b848ab80870282051401a80ff1bd614e42a38433085a12cc9a086c30a820ccc194823d0a8e13ac0a180c71a9602e26a7c14102860e940b84d339a9e455c6994d4b9b46071c6c34d339bd6352c699812d1b91206e301881a9a9f00cc6f58d4d9b9a37ac6a68ee11b46073c6c34d4d9bd64d246b181cb2446361a6a2c54106660ca4122854709d6353c67f8d451a9a354c6ab84c1043e2f429a4c037256d4d1e21a84e8a2c705040a19162a68b1504083854709e60ca4199823b1a1636ac6c18db91b7e087c2638bd08d33181434c52b784164ada9a1c03501fd4d060a28141056a03f28ddc5e323751ebe3d78196a67f0ccc1908141028e02ac057803d042537460a28147031201bc0114cef99de0ccc1908db50282050c8b18dd09b6b084c68ec54b028214e40a380af015200fc2314cef8a96051429c8147007a4cfc6778d1d2682033c6da5341807a05040a3934099df00f40a0814719de36d49a0c209015133be02e80d119dd4cfe8658463226d4cf68dd81a7055612da99dc58302b9032e03480caa67316fc0e8861ea66f017484353358ac20d343a4533382221c646ab5331a07e0e32997cd19080a) (ReplayFast.packedGroup 6 0x6dc11e53bd8502397c6d293bd05e60bdc0308eaca77b0a040a1811902264ef29e0c241047618249dfc061235d3f3e75186910d263f3c71653bda39e4db27e7c73d26491a8e7e88fcd0d463f3a9ddc01101554ee63449199207740ec95c53b7870e1d929dac07916654ece2bf8db8a763457491053af8706413a751c66d1d453e4e7c98136a75b01ec2888138a757187428893a99d061b1c73153a78b0643d29d2c36507194e8e8269047258b039496253a1806a0ada9cfc28301ae0ada9cec3410e8d4e6e2958754a7331c445d5539783520be277bc1411dee0ce29caca5f19f62af29c9cf970e2206fc7e252a1836e4522065c5392542032a956c71125590c5e18b8752a6c74d8c0fd536f8c0a1ca2968d2d1067a1eec9b75201a40233da65ecb9919f632f29c8c74b05794e3e19f8cf6a71b06ac0ef538b9fea21d29c4c3e909dd4e1e81d815aa70b34647c9815aa7071e4412e936ea703063c15e537f831a4c9a858d2b921624cea9bec74926f741e440d53798f22206a9bbc67322cd4dd639f81eb06714dce8b9933aa333160c8cc53718d061b229a6d34d17c54dbe3ee838ea6db0d5c19c82b7033644c218bc317043a0b320aec37302b94dae8208748a6d30514141904ea6cf15841a69361029d4ce605f9338a0071b9c2859002a6cb48c40b35363831e0ada9b0d079208d4d7e3de8794a6bb066c89c535b8dbe1d1a9acc3c325dd3bde1ab82071ded4d5e37e82baa6ab03bc07a8022a1cb15ac872535386d24cc4671514386b2450a9a8d03f02b94d3e24a9232a69b02ec5634bc981f205ea594cc3317924d14594534b821e04d29a4c1e106714d160d58f96a6830cb418f83331af14ce605e8022a65f0a1436e532b85720aec02081a48f171e2c3f14a1f8aba158450f53278506008a992c357209e41bc14285baa63b15ac1e18f8709654c6e1a5856126563d3a96ccd4b057d4b1636f82bea56b1e2409b52af84c6097456c5295847a493c1205291888a111c0f9528f83da0912936c03f088135e68378d7906714996129825d16a1496e01e914ea4ab06a40ef524f80ce46ba906d06107211f9612e87e4a36b0a1419c5199817605728c4c5a30b3e1c928bec33920de07ac2dd50cd86ae43328b9cbd301762ad28b7d059226144de81f8388a25f00fc1ec51258032049a88ec26304a62b9a36bc6d70b7543f6220843700c60fda87dc061037943e6053817aa1cb0f0c2314095812a07ca866c21305330a6419c508784a6434a813c505026d11fe23f84b2a00f07ac8c24ff58efa0e323f2c34121e220bc43383130fc93e361c083389f17041c09b4f73807a3dca7c3c54308c53dee32692b49ef3098c1c84f4f8ac24b5a78fd0530ac241e496b4ef9831e07f277bc153056d3b7e1408ef89d470d5c136819d1c5f079c1094e2d8d221a4c2dd4e0387f63bda0d1c4050345358e3628d629bfb17c499c4df18c1e44726f3c4051f0d37862f78f8c9ba310447a74cff8bc233fa6dcc375251d36c62c192549b570d148da4da7809a3c7a09fc0dd24c9023609f808c8ed706143b5427f830a09fa221c3ab088536661a48cf69a33160c68c4d0b86e2342a40dc34d1035364e0338ede9b1700c48c44d878ab24a526c1c02f224935f62ec81a69adf1a9c2fa821b0c5e1a3a6b3d0070e561cbc7fa4d5f87623742041c0450105217e037885e9aaf1cec0a083610e9a19d4331854d090616ea6a2c377207a21a42c18d1902b61c2408384ec9a4f4abc0fd4d218aaa0d14287858f211a4bda68cc3770ea934561a685610f2241040a7926d208d34462ac80e9069a053a685c57f204d341e2bf836b0e1e4b141c84d03867a09741c44cffa5b20f4267dc55b25ad33de2af815099e715ec2c74cef8af215542c747718ee2056a671c581021a056a66fc58f21ca1d5266bc5250a460dac3878cd3a5261d52667c23d0482023c92d4cc986ae433c15c4cc58682430240dc56102a11ec62608ea28f570d941c4431188aa116c2a642d38bb64c62168c2d306220b423cdc05f21991a6671781c71c5910567548eb9039238c21ddc5110a1e14146444329828a051c6be420b89b61c8a0d7c6070d29068e02d8f86819733bc012820b0bbe0c841978d570576068a013d20d035d009601380cb19ae00940678cc4840b170c20a8848804b009c065908700d2338c0128ce700ca332c0338cd30bf6011c66b881b19de100c78e8f7905f633cc3fd8cfb0f6618148cc820481970ca40a19133006633bc89780cb07f244dc22f83bb028e050405481f5089a206c6c386991a050ca606583f90066009467785410a8e018c030805d00be13ac89b912f08be0ca405c40cb8066009467781410a82151c0a380a9225e46e40fa80cb237a011c031806100ba017c27580b90652379c2fe85ff1b324d146a24329828e050405481f5226e1134677912f10360eec34c8d10819733bc01991b901960ca404046998ba21eaa194c033226e33bc0a381410152199c0fa912f26920094023806300c201746f390fd1b320eea065c033226e33bc0a38141015219e43cd4025804a1a64031842b2389009634c83b1004e206c677814119ae0ca41fc8429084633ac66f86b50b86032c6e88025007600f46648ccf1b0633dc2ed87b1106e47ac30f8cf30bda18d489086d119f51ec63f587a921f2351c22681f5015d)) (q (ReplayFast.packedGroup 6 0x114c5944e5383a23ef2612d11d161e09445da41ab961e30945da81ab272516ce1d185b29a9f0db495648df9c8e072c729484597b227b45ee80e920ad16ce0df873b06ae21141bd81e704d61d6c990904f20de1f5414285b3168a2c0c38893e122ea353c83b8fff0d6a3f122d9c1bf06ae21141bd826b0eb6079c39d88df031a0a142d9913102d245d411c8609235e005c03593fb02ce4c6429890dd042545d61ab837b04d61cec9b481e721d64a542d69336a26321141bd826b037e0d5c3ad85b322621cec46f828503ce05cc2ba91750c1246bc00b90dd042619dc98c50dd850a0d5c0ce82a126321d322d9c1bf0e76237c0c6936903ce0d5c83f823b21ba16cc99bd3390336084c0529167272116ce2d685b30d2945d613593e721d602d46d88711187944c60f386031a9e4a5286ec1e720fe353c9e293e69a9f0d5c88586c3033a084a46fc1e706ae0ce40128643267e084c052819d11be353c9ee93ea9a9f41fc8858d4e91bf237c03091bd235d237e0f3933704750086007802101fd21160df884515ce0dd43ad8b452772292c1be83a515ce0dd45a293b91496050c34493ef11be06fc39d835721ba0a049ba9131122a3f02898c35702860a0419c93f7022604649b6803b226143765738b450d122c0c3888fc522ea3f02422c3a51089080e1ab833904060ada624d1cf006a004c07f4845837e43741be875b27f2211477093ec922b182434b4845a7f2312448a828105ea4fdc0af811d1d7e211487dcf97043e3f0248ac915277931269fc934d18924d1487d93e298934fe49a68c490d124dde0648fc0a69b2eac38880791f8a397c39191c71eb24a2e2c4811b02cd43760df873b06ae0e6c3ad817327f205049bb828106724e8486e93dd1d7e4a2c9a653a185024fdc9d093eca6ef4fe49eb937727b23e5c87d93dea7bb180c9ee53cf8bfe4f3c39053f984a2099c5f153f58ab21d0a9f9c34d19ed4f1e0ec81cd1f494e1e34192b8a56b4ad43cf504d869a41320dfc1bf0ec94dde7058a6c837f0e6c0df87649f9f1c640878e42943f14fc0b3493b86ee160c9c392b8837f0e8c0df48bf9276382c45f41bf943e06fc13593f5031205cc77081411f9e06d40db87d50ec23a8c9bb93c69f9f06fc50f817304d64fd47e78609037244cc8754c438e1e310a7e7c1410312079c8d79295002e3f3c3b053c7a78e1cf439f85baa7d7368c66d53e7a7e62b1a50fc1bf02860d5c9fa81891dc21d847518a1f050206dc3ea93750e7a16ec9bbc8df00f2337250fc1bf04d64fd43b08ee102d2050c0f38cb3143e4f9c1204a1f96664744770818900ce493c2d6860d0c06057c0b280bd03ce0d5c03c8cdd26d24ce40cd821326ee190c339803f27d6287c21d86df25e21d0c42d886510d21dec40d8a071a1628d29fac3a3037e09ac9fa93f8a7f7001c0088357033a084c33c80aaa7f3079c11d907f278a1d8445d88bf14961aec7e793371a9d4f161bb93c4a7eb0e8c0df81e704d608ec0af93f527ef0a0417953f5837e09ac0f3823b017e471c0a193e720fd4fce133928aa7cf079c1ab87610d72084c0c38fcf0b6e24ec46f90770e2201e473b53e19496382c58153b780f6144409b41bf837e1d929d1c34d274506fe1d181bea6fb0d342b0937ca6ef4ddc109511390d2342a0dfc1bf0ec920b68898742837f0d5c0df93b7105a05cc77093df05024f849f38ae6a7c305cc1ab8ee127be0a040a08b3304a2369419c90dd27c14f7e0de806b27be2b9c5d58a6d00f2042c71e53dd8c4e0d5c9ee53e1a2e63afa0dfcbd3276e20b41ab8cb3037e0a040b493f305ee18340e0801700ce059c2c493e104a24ef603c93bca7e74edc4168cb306ae06fc1408169028601ac089811d038216ac2d6859f27c209446d2936d067244c40cd80fb27e31bf415c53ef84aa09445a241bf837e43ec0de929f00d6059c2c493df15ce2eac5ee80790e3239da9efd3df27c74fb4599502780be0482416c357196620b414082f327424f8c573902702e64f9e03c8cdd1ded409e083828106ae05a408e89ed17ba01e468a8787204d4f8e416828106ae4edc65993e302e62ccc1288da51ded4f8e14082f3028605a408e93a127c6094414083571cbe36947cb81c90672081c7ad53e386ae0a049f0c9d7167e345443693d0905b4edc9f193e1105a4f7c5d58a6d0e22033c6d8482da7e24fbc9f093e7268a292c0858ebf105a3caa9f0c35702864f849ef8ae7175601e472a8cdd039e071c7378e490e2239dc2ff8721040e46d29f0d3e127e34fb457353ef96064fb603c8e5ea7d70d5c15e82bb03364c9a9f1d3b719664f8c8e3805f00ba4fac5d58a6d02163a7c0678f2aa7d74f7c9f38ebea7d31c446d853e7966602ec9a28a8aa7c705a48e3805f00ba059c2c493e317562f744f68d0b27cb4de443653e3a7be4f8661e934516654f7e1288b32a7bb06742ea82b8a7b717fc3905297869a41343cc9296a7af4f5c5d5439390360e4c06953d983564f5a088c58106ee342c0889386a7af312454593d586e64ee29e9c80920ad4f461ba927aa79f168c31353cd853e0ce29dbc3a5276d4e861ab805f00fe066c9d053cb86ae066c07a82b6a76f4edc630521180ba48429e4c7cf05a14f1e3ea9369028e00940118643014a4cfa9e2c1e7047641fc05a868320764cea664c19d1991482e02f920aa787) (q (ReplayFast.packedGroup 6 0x44c01153d7a42601ac11d53b59ace3ff2163c3710b063464163815aa7432b1c12c8b32a47f4e5491f51b58e7a46d29cac03b007a0af2932d26524de1c4462552658e22281a5eecbdd168d498e9318ad904c22d12931c25904ce2e62909d213048148fe8a780a9002207b49769213847618248d750c98ad6432275bd23f08e53aae03c8b0e85df471c0198011015106ee03c8ad8800b484c0bc8eb71d5615d40a081ab06b61cec002828107020ce40dd8005242606ac75b8eab0e760a041ad814102f20e0419c876904e61dc436f86f90e960bbc63093b507221f843c1838101a602d49a686c90c260e443ef87791a0e1ce465bc50b196d0016002830724270e8c0024f518dc21db275bceab22e6484c0024eaba4c600125eed26f13ad07f6368862d0df906ee75b874c800b00140dd93a103561dc456381e318c20d9c19e93cb0fba09cc0fe4811902213225ecc4850a9914b6072813883fb1eec6d0831904f649920ddc0050a5a4e840d58771272a2d445da836b2796341c3ee87df17ba1eec3bc81fd0dbe1be45ec81bb0a160a041c0811d1ea21cd20fec57506b21d343218eab03f94e869d0852ca7970cf41c753bd8afe1c6468584fb08ee043c94953bb828241642b9897ca74305a40025399a70248f415b53958a5a00148b9c1690ec914b60bc852d22e6031c1d28ebea70b160c1bb9384a7271c448018abca70b40f44349384a7030adc2f182baa6e7119463f485982c22162755c18f1d554d8e0368126a4cb0d640a993629f1b0a047c64771a4ca1dc45da535f8b7e068a99bc2b90bbe4caa951c34b218130ce03c8b4692274a4419c490f9866382c5554005800a28a2325c5710c951dc6129824d16d90016002817a8c9719bc3a640058276244c1ad800503564a8c5e99337158e0d240f1864b121e1dc29a4d3490ee14b3643987a319c54a8e3ad8912a42f4d7c0ff4913922628a2790c38702f53bde1b5838e9227244c0bd4b9b80ca0482489cbd3069e04ec00281ab12262e6c1a4824d03c61dc413d864b26e62e6c0f1836d0fa1192e1a4878f0f72052c32581fa8ee30d2415c82bb031e03943b8491397a60d3c09d8005069a2b1c12681e31e9e1e3c3ca87bd03f6063c15c890f84f60dd43e8484580f204e218bc36d10d21f3418b87d08ee3485c0a5464b81ca4e02296c1ab1ded11e601f914e844716240b34005800a05ea046d04b208d001651492cd0df21b7c046800482af114c6c5408d83562e2c3ad8cb1194a1a241ba8f210ab603a467d878f0f2621a440292a30ead0016966822306fa050c37b86f10df21cec36f81ab051e243c4898b5117b2156c0748cfb0a161e3c3c988690f122014422849b0b1214a43b88167016a1d6c5f18261000a0784189815727321d5203ac56b08c500161a4855b01d233ec28587950f261e0c3de880501a607fc0fd849b005201e403a864b033214b423c87a7011a00129b9c28118954a5e0749296a59b4b345144f4b9e96281a9a6c589023a059a966cac70dbe49bc6594f4b8e223f1465ec60b0e412b1e0d58b8a84474e4c9b981e3049a1be40d583750eb63d2c1408379197a270c9ca8ac70f1e1a2443487bf04461d4c0d492cc9e970dd465e89c3272a2b1c545878f10d2353a65ed34d1e961e3c9ea8cbca6e74e4c37c8bd913da33ec3c7903d14da0ddc9b953938356297c5a8875b27aa2e629b6c60d0e414d860d48220a69b4f5451b533784aa09345cc526fa6c23d3a90bd35f03f545d604a8338a1bb151429b84b49f371e3c1ba8f4ba07a466277bcef7049a094456c4ef795ce09645a84771820e04d22d9d06107190a762c08770841b156c77b41bfa38e00cc9dd41ab835616cc0df873b264249bc0df85b302f615d40bc932103561cec1ab8f4b04ee19c43a68307053a0e041064f4b837e16cc7a58f638ce21da246fc8df1ec63e6c7324f4b8b6630940df90dd02f615d40bc932103561cec1ab874d014e1b7c37c86f7055a0a740508307042645bc59983910fbe1de43f087b707020f6490b86130c3a3d2c7ca920722ea4cdc21d8520a66f13bc21e8d0719113d2e30982fd0e121cd427a92d511bf237c0e881d71e954b5604391c7255b018c21b52178e661c2417e81a900f2077a8b7c1610232044c8b75175a442471c03082fca2631884364511d8e66124c39b50dd8b66318282bc55b067e3bde074814e83773bdc5d541ab835616cc0dd826d0ed1080e2c489aa83d306e412241bb837e1cec1ab932121ba41bc2d9817b0aea05e40d582770ce21d3437c86f10dee415c140815704064dd49e581e901de06ec00b85ad20b207040b093f683774ba401181bb02324fda82bc1bf06ae16cc0bd8575035609dc338874d0df2091c6308c3d07221f7c3bc9056a1bb16cc0bc8381187a06fc2d9817b0aea0d5c0d58179070609dc338824718c20e443ef87790e9a1be482bc6df1f7f1c4439a8f218a16329277bcbd90a162ca20edc05d00c208ea0d5c5b3037e1cec0ed81ab0b66485a0d5c1ab0b6606fc39d81db82f6076c3a583571dee124619682a10425076e2ba83570e9a084475541ab8b663c8419385b302f24b542d981bf02f615d461283570ce206ac10980a70e9a063c0ce81530dbe1be41c88fbf1dfa44bc3ef8fb70ef2076c5818b3909222ca6388873483b70e443f087b7165206a403c81da9653) (ReplayFast.packedGroup 6 0x509e19d941aa83b09f4a0e5201867e48026bcc27d1af128be0758a2ea84b16cc6d5542387463f023e5c0ed0f954dde12a9376a8432f4c3448cb0a6e3184c9b84853821e214aa0fc28705ed50763888316a80f501c3ed541b86d60e32a0cc7db282f21a493d47d78e221f5a940d03d10d24cec95c80b50d0609123ebc37104fa04f42c18d191b621f5c43780b503c21f3c940823aa82b18042dd42938dbe0a4aa09c00701894d361c0934ca7fb1b449728720a44f00ec91353f9a7fa4fe2429c3710e32214c6855411836a08eaa07c2e7047550360f3940b8426502601e8d7ca80f40f499d540583ae3ef2a01d03d10d24e1419690b0a803079c9bc886d0f3a42c242ac78d10aa1cda149c18f05254ffe2ea86270b561bfa9fec79910ce41929fdc84b1df94bee97d90489d573aac77e53f98ac236aa9f7c603249d4bee97d8388a7cf0d142ad80ed029d4f8e23e93e2a1630ddc85853e38e1213b2167c27d10da21bc3e487cf0ef20a54167812d0e694eae9f990791ef53efe2cf86fe9e4701147914eaba39e00d400980fc9af30e2482d82929887175437f47cb8f960a5259fc00b002601fa563c21312a300f47c0485183aa074c73742a1876a0ebc2594203807a00ec15b40218e22310a002c021000a1da20d5c63501eb182434a4005a7ce03d41ad85751f7e0a04002874d02a64b62002c0f5000a00840bc838327ce05041ad873b1f7e0a0419c820304524d3401081ab158e31841c8836b0fb621a493d8caa84074f9c42881ab01ea0d6c7df828127c20ab437b86f100422b1c39d800502f215d40a082a112a24164683820285430a040a0838320de35e471681b7047e057c05f82a105fa471c92288df161e341c59f485181ea1bdc37886f90dbe0014010817907064f9c0a0835b0e763efc140833903da2f740d58ac720de15d4056844b02524eec007800b007e35e471681b727564d3411f851b0d8e4b8c64283f11d5618441c8870910a21f7a9d5c16502be153417e871d09113efe07a802127ce15d41ad830727c606ac07a8021158e1b7c37c8c6107221f7c3bc8fbf18793aae7558b0f275631429f3c17b00430e8c0105349a26601a402e843aa4c7001c07f4021a4c60a0407a81ab000a4d24010835b27c14f7e1ad93370e9900861d28020a54302cc8ca4021850205cc1ad837b26422f7439d906f254200841ad800f25d24f7615d804105714a8614081b727ee0bd40af8605047d00861ad8281232a008499b874d0ae24f72010c28106b61cec37c86f10dee008405992a11af1498e07a835b27be15d493193e38e9a054c6a582bca4c706ac07a9349074a4f7c0b49263000a0dec1ad93e1065a36fc8a28c3d0e223f129f0c15327314f7e1d281ab2692498c17793e2a7bb21c465853bb8022001c05653a18b060ddc0ad539386b61be42b6874ca70f00cc923533b86ee4cea9a4c75b01e94be61e780fb213d3216288850b19093f3e30c8fcf21814a762d58626a51f0e34932d03f274d287e0a1837f05c2287a930c5ad0c0a4a3c0114a1f845a287c85c4fcf8a161b9c7ee40f581ea1d927c9c3e7087d2e4636f926081eb0e9407a876485430e0c2c48167017e02f405182a1004603bc95d4ac7a55e08de11b8b6c81eb0e8c07a490f8d0602d411f47258b6216a439248bf8a2a11f4417c3c3213d16de08c929c85430a0c198818d089a028c9dd9338846f0964587419f833e0af207ac0f50ec906ee03c8fce81eb2b1c15080f506b20a040a982ba81eb0014563814106b20dec15080f5046e0a040d581bb05020d640a99380846f0a043688237236903d6002837b0d220a8456381ab0b6e03d2348c18b031208f22dbc2810b6e16940ddc2c70df903d65638169000a0dec1ac82a10dbe06ec1408691035620bc07a803d056d20be1ac8141232a03bc01181ed06722ccc12c8da483770a040d58a5f270a1e1442681bb058e2e442858f930e691a460da929d00ca08fa150ccb305421d82163c35901f24e62150cac702d206ac5c582a1117e1aec163828520ee4f8412c8690858f05a41ac800506f606ac5c582c7121e028c41748bf82d206ac5c5800506f622fc1969264858f0d2c878885b187a0b1c55a5265847a4f8494a82590c06183434848bf82d20d6415d80f5105f0ae40d58b8b26564f847bf85a30b3e096439086919f863f143958fbc85432b1c0b488bf03562e2c1a5800506f60a843498691187a20bc37d86f31c5a34ac89992f8a4974ae41bb8583249520be705939285432b1c0b481ab171600141bd882f065a0a849324dbf848236fc11e5265848208f403393e1252a09643018f5b1f7a471c91fc1d71cbd20be56381ab02d20d645c5800506f605049f082591b4a0ce40f0882f121e028c0a99195856e4e040d2503b80ba44ca619d03b274d2b1e0bd8ac703564e846194bdd8e7e465211bc23705e92b1e0b9814317ba0a04563800506f60d3c9d0923f145236949a4523f8dbe49bc5145003846a4522619cc3305de397a5eeccb3000a0dec56393a117ba00140d5923f0dbe45149328fc497bb2b1c002837b02e64e840d58bdd247d3d2e23e85150ad60f0c2594bdd86961b7c932926f17ba01e48018e5f1f8a28bc04387230da21c8423e85150b123d2c30684eb02be08fa163c869270e0dbc09e903d10d24cec16380b50fa2078412053d98232))))) (q (q (q (ReplayFast.packedGroup 6 0x37d43988de8aa3b1cf439d82ad1835546e1d18726a1a336546d9873f066a0cac11d8d1b0d3e4344a8cc6071bfd545e0688db2aa2b1cf438f8721097e0b0c89d551382da049289dd13b2251505639f873d07625052a88c03d041244faa87c5990e4d54366c881311a5d542e25486fcaa131cec2cc8760880354246748dfb080237a2a84d50919c2102c6f1550987fa105c67253db8e7a4f6aa83c41b082237a2a82c4eb0e45540e25686fcaa0310142088de2a9ff1cfc303869ea9fb1cbc6e554fb8d5236eaa7cc73f0e7a061c1d785e50b7506be39f8d891b8617c48f591b31baa1a840d74ddd8e5e3772a7bc5c30b8237d275bc15708a63adaa7ac1cf00b6009aa79c1f9032d085e02981cf042e009aa78c5e1208553be1fd84530b9244ac00083bc804f17c4013540f865a503a941c36b0aa64a0aa76c5070a9e33caa75c2ad12a153a61048082a25317ec89454e780c2474aa72c48f1ce9538e0c88f5aa9c3161493c54df8ad612caa6ec0610381498e009926286df042c1b780f6a087158c2899042a9b709f44295407a80e0e42941c34119e63fd67fa882684bf0d0412f864f25064f2aa6cc38728d9521ea43941aa30b198c8c254d78cea1bd43a654d586ee49eaa69c33b071953462bc84fd0b1d21866c386ed10c1533e03390dea99b0dd466f537388d24dcaa65c55f029937460e78dd0a94f0cfca5352f7868a4bdaa19c28b2865355e2ba8d56a3bb00c48ee4ccf8d22333a693c3431a4d3c4e0328f12a4e30dac93854c187964964011547d867e5302a18c14528613936726947c9993175466450e78af6439c2c754c99cf6104474154c78572476c15b4a09a5ce2822a62c34b0e8d530e00c80fea94f0d24a53536b86824daaa60c5b302a101d62558074a97f1e4468854bd8bc20f62a32c0bb28c952ee0358610a97341e487854b786d2338a0aec0bb02b952d60088007015152ce30785ba8bbb117c2ee41f183e2190271ac0cf01a238d21ffce6907fe39aaa4fcfe708023fb2a48d4911f75522ea4e8e7b293e3a0a72cd48b1d06073c72c54b186b61d32a57c57b253152b600c800b015952ae06d80fea943061ca50535d86ae4d7410954a98aea1d3214cc8df053236cc66c81d11b094f1e9e38da4a53f019c94f5295865a0a0494a54a7869a2dc2867c00b050603cc8ca419b8156066c8678202a4b3120492c5135850a44d27c6c1431f1952963389392a78f33740ec8dce9ca74f1c72954a3867e0542a4ed49d201a100480854a18316084aa4fc3ff1cfd527620684192011526e2a8854f18a9519ea33946b84c651aa77bc3411ded52662ef8680a92f041c27754958c860092a49d1b321124ada94fd29f1d5a45c2a31c46d28c5524673681d91fe1523e2ea85d9057152362a792e6a91707340ec8faaa913175c1eb5487a0664a62a42c36b20bd520e8458746900320043f154818aaa15442a78a1a940b1c44502449186ae1242464c8c904ba233aa3fc35b25d21d3266fc57b19bd51f67b08f990392398a9e3d3c728fa073c72a547da78e39baa3dc57108c53936a3d8e59038e3932a3dc1d3039a3d4aa3cc57308c551de0a087650e4e15d42a65259850649628bec5530aaa154451151358de644d2253c0fb00fd128e25384a2a25f0d5c8be4a338aa615542a78a32849f093c46f45dd8bba44baa3ac035057d3dd60318f7481ef15f407b815aa6a30da49a84299854a0a62a39c15f01c551c6a3894730396075c72a54739c9207447a654719ede3e940e48e6e94ab2954a3881cb03ae3962a38ce4d03a23d4a52acf891d0607247d54a5194a22952a37c32d063e0afa729cf971ca6397aa36c58b02f54fde032806727ed51ae12e8a3aa8bf0cf41a088fe9697517c5a5532786b20504532d06f264e0ce252aca55049a29925a5cb4b04a209345674b4b9696096456f54698b56167c37e53f1830e06349f8505f8682417a9f8c5b90b4e4fc2831ccc50682418a528c25d04a62942a33ca4104b22952a32c3730401518e2348b149933154c2a8854f19314d5e15d86d127024d5aa30cf2d1cc604ac77f545f84ba094c1318acaa8a73eec72f81311df944960089124a06b0dac81a927a8f971bac3e5544d8abe36aaa24c47d1a89504e36f9448997f09f4a264c1b8bc61bfa36cc6d9197e306a36cc6e928a50bae17586d8a5f70d9497d4f078012504a77dc009000e030a36bd0590dae1532776cefb1e0e072c77646d981ba1b64146545d83222c3aa2dc13b027a270a822d0450e6d51661a287d6a8af01ac852519986ea4662517c0e7145d51562c4916aa8070dfca0154538dce305a0ffc33b052907960f281fea7370e1c0bc4b5f86760cf45af4833830220cc0d6431790d24e6c18b545186821d22a0ec869283a14ac810544f89061532886c60b221951360f183430631512e2ae9084a893039414a52cd86ee4b3493d5447a41a36aaa22c35f0671510e2f08702a883177c33e47cb868a1f2c9f340c180360054060543f812e112aa1ec56b0a9a115c25d4cbf8dd632fa9a5c505269550ee36a86fea7570d349d554398256397aa1bc03b01f91b6e36d8485051950d61af867b158e41a2a00c26b06f65002947c377251d41b61b5906ca867121c36e54318e7a0a2c19c542f8b5e16d434a542d8032002c055542b803202aa858d03d10d242c2a14c00b2271) (ReplayFast.packedGroup 6 0x17e66498c7112e618842dd43df90ee37b42ec8dfb1a260f7c3fb88d31ee636a21efc0550e7a44ac1ef85e90bf212fc38f8df691a71cfc4218d6f1be623462fe86bb0d2921de0d088771b5254f46fb8dc311a2556c67081d11b192346044951f0742543a43bc1d9039e370c6708d8d00c2467446b4645806e208a0d0d54b1bf6068443b8d3723fe19146f685ef29ee352c6f786af0c3e20d43f9871722ce344a38bc055245119160d0954b1bf61cfc39d81870bb21c5c58b8def0c8a19f243bc1a110ee352c6f7487781ca0684aa58dfb0e7e1cf439d81870c861c5c6f685ef0b7e1abc30f883510ee23445908b15163e195c56882090d92236caae91211bee234c6c648db9bf614dc39d85450bc6067425d95591be921de0d087171bda17bc6fd83db087621dc2cf85e311b637dc46e95151b19237607287d9269d236e0d087172aa521de38b81a11bda21dc46bd53d1bed234e3f9869d23261c64894487783421c5c6f685bf0e7e1cf40c388770b7618343028d8d034637ca43bc3db0e2e10dc0d08ded0b7e17bc6fd86af0c3e20d4321954b07521cf439d88e510ee235c47086470eda3dcc364920f0a2a1b8437e8df48e2f0684aa58dfb0e7e1cf439d81870bb22c5c32287171bee17fc2dd88e511ae19344704717830e37ec0d085d90c8a4ca4388870f22763632322c73f0e7a188446d85ba8343552c1d48dfb0e7e1cf439d8187034200bc46e85c90e2e17642298b15165a235c46983bd0b761fa42f485fd0bfe188459586a50c8a389c385876c8e2f23740d0802f01ca552c6fd85370a8a1c5c2f184bb150649d48448b1a9507386c229849516491c5e46e85c9034200bcaa583a91bf61cfc39e873b030e2a0c5788453165a235c46983bd165619142dd87e90d4a17a434e8e190eda44843028d951c3a1c5c8c94af195062374aa584530d5e2caa541c8dd0b9206840178dfb0d422a0c2f7861f106e1fac93a4a838d4223742e481a1005e552c1ed8dfb0e7e1cf42298b1511ae0ef421d87e90fda00dc41e81a503ea470c70c86bf2242434478d8d9491bb2a0c7ba81a101ca2a0c86e83db1bf62bf424a8b19087210dc6a588dc95072a0c5788d591a96385c46e95649ab30684aa58a8315e217bc6fd8afd092a2c94235923295e31cf439d85e30df92a0e0d080e52a9637ec29b85450976178c5418af10a2a2c5a578caf1164f1c3c5984af19a96385c92280489507122c39f873b0bde48cc35086b50cfa36dc2e6c3a50ec5068657891ff0a8a14dc88b84b30916552c1ed8dfb0e7a1cec54185cd0342190c2298b15077210ec28a85190fd62c9c41b870f163638740948761241e1b2258dc5ef0d5e46ca0d0d1ff150617342458dfb2aae469c15585df0342385c1048db71bc220dc41a87eb0fe60efc000922895fb352c71045cd8b86173470d4a8387b655a4ab292350bb237ec29f832b0662151421a8f8323a64944279805d05ee2c6c0b38afd15061c646ac55698bb237ec39f873d0e76061c2298b1511ae14642dd86210ec14e062ec873f0e76559a094c2090251445e57891ff2a961cfc39d911708a64e042ec956511ba559e360867c91bb17646fd873f0e7a061c7108f731b6e23742dd86030bfa365c78e8e1e91bb234446e8435091e383aab2c5d91a963dcc67880d11b6d4e0622993812aaf352c6e95381a3fe0f6c6fd873b234e0aac2ef8e212702556288bcaf12a960f6c6fd8b15164a445c91a9381aaae10ea88bd54b0e762cb43738af123fe375a578d54b1a824e045788b250e762cb4a8e9116a70314dc2a284bb2a3a34d26a0c4531a9634f2578d54b15e21cf439d86fd06460cc415d803d034d2bc619185370e760cc42a285df0bc64e0469e8d410976114c5928b2d0dda2bc2ab1ccf103b236daab0c4c11b3d557e0308f24aabb1fcc39f873d11a216ec306912d1b193dd62f18f74aab71cf430682e30e4155665908b190dda2bbaaabc03705562cfc08155558e2e46c2aa9d53d1bd9245639f822f1229469e02091a6aaa334c48ff8dbcaa9f3884707872d00913dd639e873b23fe3dd2aa6c21915c1551e3968cfc9eeb437437e4dfb87f2462c6fd90c51eea460e20383fb19c13dd68c583f91bf643147ba8ce50826378a6fdc3f91bf640a4aa54dfb8a9214dc6fd8d4b08c537ee8c1954723163dd48c7954d19ca10746fd5183aa8e0c8c29b873b06621514a04954b2a9e12dc8c182baaa9f462c7ba82ad0952371caa6c407080633a2aa5cd4b0a9214dc2315547aa8e462c7ba954999da101c6ff55479eea462c88d554584362f52aa1cdff07f637b2a9dc41b080637faa9bd537081e0fec6fd55379bc6100c6f44f7587f254dc7ba953aaa8308645745537aa6e54d420f8ded29d254fea9a9516aa431cf46f4953d2a4237daa9ec72b1b8654746fa553baa6e338429f83b1030e14dc39f8549066e17948868cfd07f240a4a9a8ced083633a425495398e5633e2a9bc4112a6d1ece3d981b2aa6f54d42098ced07f23dd2a9ac1870bb25052a99cdd70e62372a9a7cdcf1b86375c69a86af269d54c60159274a9671cfc39e83b1296554be35a94faaa5b1cf4a95c60d0e3d549ea938d912a3a3674a94872b1b3d54a639e9520aa4f0ec439f8549066e14fc29b81870e5e367c88685e30e623672a92c73d1979548e20d8ce8aa43182c26d871eaa3f)) (q (ReplayFast.packedGroup 6 0x2c5439584412a523702119c50f250506be6e1804f0342474417188d683430f740279535025237ec0d095170d5e16fc0d78da91b1a01344688849042a53fc6f941af87ba37ec094804f2a6a0684a8b86af2a621fac41b8dfd1b0a0764a9381ae83430f740279535025201ccaa58dfb030e0f7c6f68d95005617242298181077a1fa46e7951d1c36068470c83e30bee08ca0d0c3b10e7e1cf430381a10b750f8e68d8d95066a0cac46e8e18846737b42e483a700d208cc70c862f0eda1b2c70e860b2a524822119c23329fd0f7e1ee81292a9637ec39f86af0b7e0f7c6c68dfd11a220d410a869d1ee654442cf8d131b4e1a7c6f943df87ba1abc02781291bf654c43f588371bfa549c6c443dd8252552c6a580d11b6e54440668d1e809f013c1ee8d4b1c010f760278de307ba37fc2e1812900e610ec1d3954b1bf61cfc39d84532a6231e44ac8b150fd207640e88dad1b8e363ca8e83e31c0e381431785eb1ea10f76094804f1bc600acaa58dfb030e17641ef8e010b92114c1de87ed107a0f740fa859b1c0a11ec350910a8b371a948e143dd809e378c1ef8e0108a604a40158dfb0b920ef43f485d9074e1cfc39e81871e923dfc00785bb11a6381c1568dc68253552c0278dfb0e7e1cf40c381290bb254d46f183dd07be380422985f888f71cfc39e85fd0b761aec4c043dfaa964e021eec04f025254d41ee8dad2a961a84359847b1c010f762cd8129809e0f746728129009e378c6ff80371b5a557c6c78dd11046345a1eec3df12160f746a58cf08253552c09443dd91ca0ec4aa5873d030e3dd42ef87310e5e3884714847b07ba182c33045df87621cfc2a483370a7e14dc0c38e0f1c26177c395910d1c292396031803711c9242e38a83df91b60f7a472c42b01090f7e1ef83b10e7e1cf40c38ced19ea181c2dd85e311c333e441fc72b0e6233f4a948ce887bf236c67683df19b2338422986832a960cd41958f732a22167c2f18cc719f21cc4674883f07ee01bc66a88dd848a4c4a41fc4db0e5633f21efc8db19c2114c67686a50d06190caa583350656091c41f86c917962cac1ef823d278e01a48ce951d2a7233f21efcb2b048e1a0c19a832b04823e545e5821b07bd236e0318f2491a717a42fe85ff0c0638147048d8f0c5e1b2c0c0876c91a30744026802690ef1cc46eb483f842a08647ca8cd48ff31cb470743dd8e7e1ceca4c41a18d7e41ea027c73f07ba234402787f908a6068438acd4b1c2d06861ee804f0ff2114c38a86b9107e013c3fc8453034236dcab181cf1ba6365c3ec808900921cac710483f87ba013c3fc84530d7e1c56aa5847b1c2e21dc38a47f987ba552c1ed8dfb0ff211ec41f8e1710ee20ec6d986b318ee191421d4877a0f63dca41fc3db1bf61fe4aa5887718ee10ec01b83dd107e1cec064907b034a09ac3b148778ff220fcaa5847b0e761abc6ad8dd2907f1fe41ee87158e2a20ee39f833506561a54064860904751fe61ee81a10d7e1fe46d980cf1a36218c6ca81cd0c8a33b23fcc3dd0d7e013c0d0954b1bf61cec2e187150ff21c5c64a87f50fd64adc1dc802f019e1b9caa847f987be34340ec8cc71a1e1f640448d290e56349238ac1a110c61c546c281d90c8a335238ac1a103a2073c3228cd88cb7054c62443e3845e182434f43df9a3634340e78d0887bb0f741ef8d4b1c3d0f7e1ef83dd009e06846fd85c908a6196c67a802b077a1fa43f983e30d8e36ec0e68dd51b3648d48c88d3f025635521f1ccf51c3217bc0e883e31baa366c387955b1c4d196e02784530c860f7caa5865b02521b2232dc6a11bf61cfc39e81870bb217e21efc3dd07b6013c0d0954b1bf61cfc39e853f0a8a061c23d8e1f08a60f7c70c85d90b3636ec359898118ee16ec2ff86031c4e366c0e6870f19ea4d1c64d459b8bb23dca1efc04f07ba552c23d8e1f08a61abc64943ddaa96013c1ed83df07ba37ec43b847b1c2e1aa4640843b02523b843fc447b8e7e1ceca2043dd9a96552c02783df0d921a84027954b07b637ec2cd85c908a618bc638896f086e10ec27a83dd0fea20ec32d81f527763c921eec62f0b9217d41d494ef22560f743f480590afe20fc3b6868f0e2a11ec1ba8cd28b37385c7b985e31c4208242cd8f711ba5166e13787310e4e166470743df8bea37ec39f873d030e17641ef85bb1a5625cc22988d30d421b0436388db038208542cd83dd097e1c3ca9680488b37114c00781a71bf61cf439d87f50fee1fac421868f0b36237471091ff0dfa3bd46a048dd88a61cec4d18dfb1b061b9c6a0919b1316129c67848db9b6e0cd41958d97047a086448548d38e7e1cec33e899d0d5a3dcc6db43df8bb21cfc39d860307be19f443b8f730ff30cd4195823d0ff121de22986a519251fe66cb8db70d5a08645ea43df8c0617646fd873f066a1cf419581870d4218842fc84530d82365c7b98db7047a08645de404faa961cfc39d88771bda176402795671bdd013e43b8ded0e7e013c35086a5263e37ca027c3df1be617d46fd88d3108e1fe48958047009e236a1efc3df10ee37b42ec873d0e7e17f44318d8d1a5606847b98da9039a236e7928ce091a721dc6f685d92a9637ec39f873d030e17e47b98da911a617a42fe86031be6363431791a091a71cfc39e873b0b7634ac4d1899d0c8e1aec6f985f50d1e085410c90df1b19) (q (ReplayFast.packedGroup 6 0x17140ea8de0834300c41df41298c162062044c045009e357c90f404f809e04a48c38089009e53e40de860d0c1604a402281a085570f9c2744299a9fa377470a41bd837a02246ee8dcb01130a640de8613009e020c2f283af0e7e1cf48fe94e901124484a978f19166a06f402785e5025213c488891fd29d253e4044860d0e7e0ebc39e91210a7e1514274952f0106184c78c8cad0222329c15581b7187e1c6427c8e14855709445ea41119b5a37042608dae8113013c8fe94e90bca04a488881bd0c26020c088952f1e322cd41558daf1b4a329c04491a71b7a124c69842ab809e020c0de861323fa53a40888f192a5e17940949111039e11ec6c88089234e36741f18d2e8223013c8fe94e90bca04a488884f1037a0444a7c80830a7e151430284e90556383c6d78d911c2a19cc35a81cf0e1e2d02155c53f009e179409484f122221514a7c860509d247f4a7481bd0222020c15582f5055a47fc8d38876855714fc02785e5025213c4888854529f2181427491fd29d206f408880830e7a1cec37e82aa85eb14fc02785e5025213c4888854509d247f4a7481bd0222020c1958331091a124c1ee808905ea369425586731ba512ae39d86b508f62d045828b491a1641cc3a1447b839e3622156cd391a6234f46a182ad1a5d0f767038e211b7a38a46ce82ad8ce61ad426081cf16810aae3988e211b7a19cc35a8b3b1972073cab08d8e837b04a4088804f037a10cc38a41bd810e04a602794e9037a013c79182ab055a04a46728cf92a6a20fc67642ab8222555a094c2ab037a0f6c39f804f075e1cf42f28129224253e430181111e46020c6fd83230e760cc46788ced2a5e0f7433990c523fa10fc28c84a909561d941d182ba87bb2cd464093c7087e0cde2cc951a8253013ca7c8129037a336435a86ad19da17f467a42178b161d82094c04f29f237ec09481bd066a0cac66c8cd519da17f411e8cf504322ef43108bd4825337ec09481bd19b2335467a81cf1e3904a609481bd822203446a58db68253013ca7c86051e4633f466e82ad2a71044602794f90bca061c321812905560f740888ced0d5e085c0de8ce4842f33646768335065652cc3038cd50d9233d411e81cf2a8106f60278643055637ec1d785e529f204a41ee811119da1abc2df81bd011e33642f483db042e335419b81cf29ea181410a8cfd05f645a4666421787ba04a40888ced0d5e013c32182ab29f217941d7873f0e7a448430686c919fa2cd49e394eb2a7106f666c8ced0e7e0cd439e832b198e085c66a91210d9233d4120954482230f7402782ab29f237ec46d81bd0c12191441d86a10222345c6ff8dad1b1e16fc10b4111809e53e40de86050c120aac46d80451bf61914910832b066a08ec29f83310a8a059c27982fd022210c423d84db019e342468082cb1a51136e5d2825115fd11ee195833105fa36bc6c28dc11a9213041658c3a837b190c19a82ab07ba14fc19581bd0d9219141208bd5166a094468680bb26ca2ada1f1c493194d0f7602782ab025253e42f48dfb0c2654d42fe860307ba0cdc1efc433010d044663e8c2902222a6a19bcce519b233d466a862f043246ac89642aba9d2013a0d0c53f06560cc42a2922105e65412094c643009e04a415594e9009e53e40d095350c0e1b220d0c04f29f237ec29f8545034217fc31084e918fa1c3c0688dc08343013c03994f91e4637ec21f86c90c12545c0d08b16855704a4039804f29f20cdc1de953f07ba0f7c21f82aa87bf14fc2a285ff09d203446d78dad1b82130465643dd8d661a946d985fd1b750ef639d85cc866f04a4039804f1e46179439d81870c261abc155843f2966173430981a116690aae02785e51bf61514862902929d22c7c9e394eb234e478a14cc04f0bca011429b8545267906860398335066e0cac9e381d9053104a62cc804f034204a48f3804f1e460c8c19891fd095212aca8d82ba837b1abc3528e18835f1cec3b041a18b32147c094c643009e53e40418045075e152429f81870252027c05381a1205201d42549043035e0aac30281bc8557013c09480830a92190c04f81a1205206bc19184a91e460cc403a82bb2086029ca74807329f20cd419b832b077a17fcaad82aa877b013c02283af0a7e061c0dec1bd25e106be02794f91e460fb426e92592195068602780830252029c04f94e929f23c8c2f28045075e1cf429f873b0a8a061c217842307861bf40d081af077a183403384f325ea030a1dec073066a0cdc191832b066208f4062801301fe0aec155c0d11b6636b46c28dbb05324d7a0d7c60509e64bd416b41a1809e04a428b8423085e020c053809f29d253e402283af0a7e15140c381a1035e181427981bda5ea05ca0d7c53f0656184426f816702e5068602794f90bca0ebc39f83350e7a14fc19585452242183412084f300d6432c08b81bc8253431428a91fc809f37ec0c3954b025201cc027953507ba0684307806f296616f42f181af10d6429c1fb844109b613d4155952108a601e459142ab9bda386c70c8e1d074e00ac22983bd0c5e17cc36587ef12de16720d7c04f03424744037860f2a6a04a4039832b066206bc85383f70882137426d85151aa20bdc0958d3b0556497a0d7c187009e0684a5985e323a20f74a9a812900e6552c6fd81af08a603446de83df278e0b8c3958dc087bf) (ReplayFast.packedGroup 6 0x429c39e873f031216ec2eb915f2ab60cdca9b8e35162e0bc40e9954719f10bc6a9b85450a6e12cc6948c7a85cb0b9487086010a9214dc2a28337235a18ac8cb915f0966118c36382f11b5e36dc6d48dbd08a6103c2478c7285e346b417888eb866a0cac11e804f0646084c69f88eb177e103c2098ce8977f2f045df81f91a7a55346cb4bbf8a8a14dc259804f1aba34a410c8bbe9783151429b84b315a22ddc69e8d2891d7013c19a8323042635ec4758cf51c222f0420e8ad09a7f034467042e5866e0b9217acd851b6e0bd46d44d3d838e074c66a4acb809e36146b081c919b10b961728249159534ee5e88689195909262a2853f09d2013c19a8323065618ac35d86c10d8e08f41098c79049236446cf8403098231f263cc5450a7e13a46d78111080631f2124cc7904922f0410c8ae29783013c6bd81f91c3d092602781c7049235c46c084c108062f0263cc04f15a6071c6b88d7b1b02130410c8b4e9597013c19a8323065635b46c7862b0d761b04363823d1c0a084c7008dad043207e40e38aca85cb14fc2a293db18f20b9419b84ea9a6f0fec6d44c798e7a17fc38f46ed80621fac3d481a10dda0662592c06323891696027873d06461cec19885d50b4a310a541c47d0a2612ca4e9c4b5096e00fc2f0845707a90536074814c9347421c81f9198933b003c1bf81e705021f549b481470406008c9fb9410932f0cb418f82b6891b39ac2028e6e88f7123423d49738bba510c3a6425784ae09945c14329801e0ca24b2c00b22b509fe13f87d092931c3c94c400f964a143c00747ed8b161d92007c00f0fda2522480c58b0ed11fb694189a313a61fb44b948f986d615ec2a98a8291eb155467990ed11db0cfca0d48eb9b76074c67a44f186f213c2449c2ff21a922062bd8db8801f003c69d45ad86f609ac83f45739d8e3e7c10f8fe0801f1d6c44985ad132e003c053897289e30bfc8b8441786ee338a1d9c55329890ebe1d2808587463ef200ed24118f207540e38fa4802f02ec986400f92ca005c47a800f12ca16b44cb83b3075e1d6c48085530af6021444094790c8613c427a858f25ce207c4769041210a440447586df0dce0a0417f914311f1003e4b28d3d133a13c42d6899711ea1d6c1d983af001e007405494790c86105c2b9857709ea34dc4d14d3d8d4234ee00b896592ca16b423689969a7315ec96f48f58b5a25cc4cb441791ea105a694c04f1ae235a42478d7e91eb1cec29b83af076634a4231864309ea16b44cb89a311ea15ec69bc553069634be3bb87489a53003c00e80ac8ff70cd43fd4d1f880a107c73c4d1383a6071c0ea8e5a99a73d347ad81cd1c9131e67cb81cb1f792cb61b5947c964b265c2d6c599082d1696a8182b68763170c01881d51f09005e2d685a50762005c00783af16491fee02782128f671ecc3fd4b258c4e4c5258dc0e929952c660278335064609ac1094afd84d6177a578c369067e4152541c34121dd274e238899c9357162c9cd49a789fe043407b45cd8b9a0d047fa4893912602144d14991a2b2207a4c5d08d25ed15ce0a0857320b125ce23489729303013c7af497d8d8a1d323f6c5710fd920269f38809093525de09c87890fbe0e321ffc3ff293e39ba4acc6711c5d249e825930a91cb49f439c485586d6239220cc34126a510361a7885487ff0ffc20684191fc5242e373905e91cb0cec46ed4192835235e7b28f57039a3942469c56d096921ae830814e90ab0a0417f82ba90930d049d2483f85020bfc1bc82f290630dd4873480586d6337a20bc4f1082d1fb61d983af259d1fa62828f448ef70cf49a94417882e2592399c1d5038e3eaa249c4931f951c562c284ea8bbf0dec88c44998b9653ca20bc5df0e29102e9018498881352742058421082e402a1fec3fd081239f238ac71507620ebc3998e7b07f639fa399c3b1075e101c20990088e2b10741d883af0ef50a861618720810b0a841fc8017001e021415087150e651dee20784031cf11cce1fc85ad0b4a0ec439983fb082218a4740473387f216b42d283b1075e39e420286291cf91c5615083f90b5a16941d883af0826101c20f86292015166e2cd904c8bbf0fe42ef469fa9723662322c2690721177e00b800f010116360c18185063113c61d88017001e0ebc03f843889bb0a0417f8d14876b52fc40f42a192ca0a841da929709e10ed62c682a1252e1372150c58d252e0a841da89a685430a842c6834d0a32177c432877b19ed177e2b090850bbd17de3c9880509311636150856126f2207c94b84f50b1a14544c544f185421464278897689bb269c4be856b09b916362fb858e85430a841dac00f0292007427880aa85430ebc1d884370b1a4de442787870c2610e40399297134e0ed4072904d026604e43cc81070a0a219c4d5904726021b7c29882a0876b0ec41d783b5097212d436f85310e661ce4384850509d226aa2efc005124d16362c685df0bf34de440f458d875e0ec421b861308720ed42bb858d0bee4c0427481070e1201cc42a81368bef15e44c845df8ac21736287858e8b3741e499a44f18aca137226fc6df01ca4d9a26ed2eb09b7190c9be43c1892a0f02255c03324d9124e7e984c71e590b6e16d9214891b03ac07389d288f72bd407489ca87c7171430f43dd8696193c2a9874885eb0fec9398156855b1a943178830837b)))) (q (q (ReplayFast.packedGroup 6 0x54948a08cfd22ca057c66643b1843e014c01342fb85ca0bec0438cec85f70b940188db301ea013c6ba8d9503920a8406683a10e4e1cec5838b211dee501c3ee8a430f2205ac40d89ce85430b9415083371c1a0ec4a9d42a185f6021c2de82a1083e104467045bda236107c47042fb810e0bea150c73d0e761784a8541118b7a36cc088841b0b8104462de8db3009e35846c281cb0e7a0a846d685c9227612fc9078337022117262de8db30e7a0b0c83b8dc10e5e170619b8dae8543013c6b08d85039617c439f83350e7a0cac1f086070476343434b80530d420cdc1f18daf106a1cbc34e8dc1054206c22dec73b07421afc3b1448f809e17142e08d7e87630ec4706840f083a37b40d08cec8763541c0d082fb883e548a0d0c063243903d601882e501ea068435f8914834336cc19b8daf0e5e556c6e040f580620b9407a81a105e353ec6d941a181ea1a8439d8d5a81eb0b9401881a101ea4e1c6768d93019a346a07ac2e50062068485380f5009e4e1c17883a90bde364c4af8c81162e1b1417d83b119a233c466385c50c5e1c5c3fa87f72362210c15682150e16481c67e43b1809e075c0668d0485f7013c6bd81d719e90bc602785490a7e14dc2a28ce5246e075c58b41a181ea013c6d98d61034236b458b81d719b21f6419b8c78834301bc42f853f0a8a423c8ce83b081eb03d48538197aa02550a07ad0a71d5e446caa44031806246e4018819723be0bc41728031032e068412380f5066a14fc195806100c6017c02e816704760ee424780cf1a2e34041d182fb1b622942247c0cf1a110ee60ea81c71b290bc617281970772018c02e80cf05e2346a1dcc03123be065a178c4051a2d068601c85450a92013c29f85371aea068492692368343013c0d081cf248e35720d0c04f080a35dc2df8de1106a1fcc38b8d0500ba47120cbc247006203d4172804f05e20ee40cb8d75034233420cbc1972236075456843b9a3720ee2178c03105ca46e417883b981a2013c66881f919e10ec619b84ec85e3065c027824701ea46e40d08cd103aa1ad417883e10d922b6a178c197009e091c07a81a119a207548538cc7048e0cd4195823b1bf233520d0c41f03b22b4207ac32323721fea018c2e501ea37b40d08031032f03446764031809e07d46ba85d100624e1c6ca81c7032e1e9c1788b251bfd0bc63f983fb2259068617280f51bda16f417280f50342013c6ba81d319da071c9c38d9483430b9407a8ded009e35d42e8803105e21cfc39e85370e76151419b8e0d03421a042268d8b0fe21dd40cc828f0dfe386c259848f051e1cf439d8705190e1ba470d41a185ca38340278d750ba200c429b873b0a8a176c97f8e1b221e1fc43ba92c3033103d61788247077203d40d086b9238a017441d41a1834200cc92380811b3601746e88d228343013c0d083b1039e35743ec8d810e5e0cdc6b843b18bd6104435a804f076235fc19b87311ae10ec6027873d0e76176c37e86ff09160abc9198d2c834317ac20885c30d6a1cfc39d81d507620f8c22688370f52351c0fa86810bb63d740d080cf1a49068639d86ed190503d617883b908221ad439f85c901a2068467a86b901e906860278cd103aa00c42e1873f0e7617ac8f583b1106e11343f587a90342351c0cc81f50d02176c3758cf88b9317240688cd48b93104435a8247066a0cac0e78b1f0d7208f4570821901a233d21dccd3f009e35a42e281d50d6a00cc1dc8df3270e36340d1924d1bc50ee601986b90192491c6c6804f1ad2171412383350656085411d83e11bc65404a7a42f1848e0b9402783350646084c1788d691bda37bc0fc81d515a237b419b950685e314dc2a4846305ca013c17883b90bce172400785ed0d62091c027873f0e7a114c2088c770782256c3648d7f0b7618143958d808bdb003c0278335048e0c8c109873f0e7a35d40fc84530d662dcc5c188f107f61b24a8c85ba8b93003c29b854908c6013c19a82470646084c39f873d0bd216ec2e48d7503f2114c47845c98822114c4ad43b985ca0bc429b854908c6013c19a82470646084c2e483b90bda17c4208845316e607e46c0955b1ab917260278335048e0c8c10982e51aea07e42298b730b7b103c19b8e0c877314dc2a48463009e0cd412383230426104435885c90782114c5b98259009e1cec30f8f85106e00bc3f58d2d07720abc245870087831ac42e4803103f23df2178c04f0e7635dc70b86b5006217440ea841105e20f048d988370fd61ea40d0819909160a3c38043c18bda17c4024955b1b2d0bc60078e17009e1cfc39e85e71c420bc42f485f10b7606246cb42f1809e35dc2e88031236620dc3f587a903421bac0cc42e5801e013c39f83350a921cf4191853705ca0624301955b0b7618ac8cb915f0b7a175c35d86c70426118c17883c10fde2efc5e08e2100920cdc3fc4bc1809e2f046bf8d81066e1cb46b84bc183f2114c5b94bbf9bee37d419b872d1bd11fbe29b854908c61fbc8b09183214e378a3f7c5370a92118c209840f22c20cdc67443c1809e35846dd8db71b5236f46e0817f006218bc22983a70be61b2c2ce87ef02ae0f042098d3129ce3362178c00f05ca180c8cb862b0a6e152439e873f031216ec2eb84630d8e429c1788dad1a6e36dc6d4845318e10bc600782e50c0618ac36383350d760cac12090df00c2) (ReplayFast.packedGroup 6 0xa7c19c83290196066e034806f0475032e0f3885120720d3c1bd82d3053e0ce419485390336152c231917f03b60ad406594a1133a067401d8153087e0f5c43b931119ce106c675487786f6079c0ed8541028610247298da300d6332c93c8c2a83370dec0f3885120720d3c169829f0672051c0a9819a881321ec52143fd8812522c20783fd1cf1214643b837b03ce00ec169936907ea1ae483d43af90a20ebc91f8f5a90a321447b781d91c9121ee5909401139d21de1bd82d30c8600940f3834f236a41bc01d936907ea084431a8421054217f42ef801d091e1a061bd93c514890b4e1a783310e761cf402782b905a61fec2ed86fd069e0cc402782b706f60cd4169815304060ae43fd85db01ca1b7c000873f0e7a1cec25684b101e60fd443582a10ec205b4340887726ce4f144624877a78a21ea340c1970d0217f421b42d3869e0cc402782b705721cfc19a85490e7a14dc1bd8153040a02bc120823b05420b4c2f084628d230904348848e90d70cd43fd86b907e9218600880070155217e998815a90bb157ca3e48578ab21dfa41dc36904a644dc0ae483583de461240ac24b10b9155e2ab92890f8520262bc86608fff121408a84ec8ff313fc67747f5a1da163a3f9c36b0fe349ec81988ec8fdf15f40ae47d9a42e4b823d7c34125091e9e19f938325ad126e901849a8eeb0cfc43588ec8e9f097477b472f86761584a1241b1867e16cc106404d8ab603b440440298052072402687af03611c5e20284730ffe48a2007c08f0076003a382c25d241a4b5a376c0e7241a052a34ec06907e11a0631a8607032d19862a7858e8cbb16149164633807e17741ec85e10e9917b631b80930895003e0078e248bd7003ca6045e7801e44ba2e8c00f28fd1726007937e8b83003c53245bd801e4c9a2ddc00f26a9169600793d8891f003c99c4421801e4c92200c00f26810fd60078cce87c7003c98c42d3801e0b4a1e0c00f0cc10ef60078d568743003c7164337801e4bd217dc00f0cb90bd600792f285cb003c98142c9801e4ba2078c00f01e10a8600791208523003c8794197801e16ea011c00f004500c685a85a9089500060cb80010062021c20f8cdc84eb154c2bd8cdf0b1e0c2ca4142498aa615ec6974205807647020cbc0010062065c0888b16832f081401886130002021c9e38197162d08161248204832f00c40cb8031214e446a0cbc061214e184c8ef8196849316641d28726843b15644304205840a00c4000821d0e7a14fc2a288570531087685382058062000404382051b96108466e4205843a00c4000804f010e044439d8b2106460cc414c94fd2a661b7c12482050ec61d840b7816d139e290c82390731a3109268ed82b7229508163508299009e372c6b28da519ba36246e185c511a217c40268205078208546ea8dcd1ba508760188001009e021c088821d077a1a8436286bf1ba6372c6b28cdd1b1221dc1248dfd23b6343c41b8dc30fd61ea401d91dc843b00c4000804f02220c8c19882b715de08740d142498b8a0ec46ea4111809e04446b2421d8e7a14dc39d85450dfe1c042f084b48223072c6c440318062044436383bc822300c4000804f066a152439e83230a6e1cec043824918860444a8486c1042636940d68cdd043a068c8c7846304ea0a442098dc285231cec5908ad10dd207e47104275809e35a46bb841308a62c5210ec04f066a0c8c1098aef159a104c203821d03f235a48d68d6c843b37bc8d68e00835b337402781d31ac90446000873b0e7a0924621821d0bae174c31586bb1b4a044485388ea8223013c19a832304261cf429f85450802044442b81ad0a8a14dc259804f2a9e359439d81f916aa4b0c6eb4111809e23ac0888d60843b003c39f873d04390926007804f0e7e1cf419183310572523c2d2821d843a50542dd86030bfe09246e3421d8b5e18a20d6cc791b59068e0278d651bae0a4469a41578ba6015a088c2f51b5903d630193be80af1b0433f40318002373a001c04f03aa073c6ae4001809e00c417d80010b8a16fc2478d611ac635da000c001006203d4172811105420bec013800300ae0b0c0278157034620dc41a87a90fe60e8c10e81ad1b01087602795250e4612fc8948d6d035b00a485e41a38be21cec30f86a10ec60e84a7d4181a2120e2a0abc0f505f6000401387110005015e01380571b35009e02781d103ae3572001c00105f60a84172803101ea0444027873b000636ec6bd8d9b074217c402681b10d3a1d8c41a86a107c5000e00082fb054200c4027873b0bd6009c02681b100061a746b0883507421aa46fe87630d8a35da013c2fb0bd6000415080f5009e35742e280290d520f8c41b87a90332205414781f501ea009c0004057809e357401485eb0d520f8c41b87a9102a07d42e28199051e009e19b884b2a19000e2f581b10d3a20d435483e28003003c04382fb05420b9401880f50222013c66c8cd519ea334466183a1030217c435485c503960f8c0d18837106a33943f587a90d3a0ec46638069011e009c001800100ae066440a8ccd068607d48f28cfd059206b410e85bd042a450413a811d0d8a0fd467885af02ae3c4c01f8ce08b7b30743a7868b071646c43ed86cf0fa10b261a1800303020b2413e95550c6618bc9294027809e33440e585f107c601a441a869d0b8a009c0d882150586)) (q (ReplayFast.packedGroup 6 0xcfc37648f7920a254c9dc88a891e702ec14f47f18aa61eba169c2d312350ee60c6818706ae0ada169c2a7124a08cc49542a78b32223c153899f122a061c47d42a78fe2223c2d3800d003e16e416991e1111e1fc4479836b11da06c43ee8791054e1c241dc89a905530474a2a42a792463d3c1ab82a70552410c47b46578dbe195a494c3870ec523ce447891511e60aa4491899e91e71fc444788f3208603941b588ed0eea1f6c29191f891e72454447800d003e03fc49389290fb621a41b592990a461e9c47949158fe2223c2d3800d003e16e4169c6ff01fa410c48a82d3135225662ad8774925323b44474915922a0b4c9b34927831a061c8ec48fb86d60cfc2b088fa92470dac19f818d030e158404692c50ee923ee0468b910ee91fc6447836b11f61fc44d748fb86d60cfc0c681870ac21fcc04687750dbe1ba40728923057e0d5c38288fa92431f6c81e886910a1243e0e58cd491c741049ad48d18682249c84248cda1165342465c57d21e9228e2a9939c90ff51243ed408d811a0e32429c50f25cd1c4e28287130e69214699d890f25711a062be850f0cff154c2c7465781ca410a328c57b0ead14fe28486608a6f1cd493e839088cf154c82f42d388ce214c490429986ce43ba0fcd0332835068e428895304c223ba02bc39b00ad02c625091b680af003400d80a90cae00040fc80b100ae14fc39d854502d2068c49488950aa61ba4451850f0af64b342c78923103a14546a241a380ae169c2dc86570e761bfc0c481871afe36746de81c70746054c0d188ca83f3195c39d899e816302c402b85a70b72195c39d86ff0a9214dc2da875f000219fc14c865103f226cc23183c30d6624a46de42998b4e16e439d86ff0a6e151471089290a321a0425b41f98b4e16e439d86ff030e193c4688d7f03f236f2058c18700ae169c2dc86570e761bfc1698d7f1b7a06249828d9c80af0a6432b8549064614dc39d85b50b4e007c0c6818700360e8c15b93f100ae03e405843b98e2224f214cc65706461cec00183b905fe0a621dcc8e3031a061c15c82b727e21b7c07280f926ce21fa14cc3230e7616bc2dc818d030e1c8446687110746387415c82b727e212b414c40038312061c0018db31ac2072c6c240038312061c00183b91ae9239e35287568caf0e7447346518cae26cc32889828caf195c327897e91cf062c0c688e7067124a648a892b0dd626a248ac6e90dce248246bc1cf1c9d21ee46b887b1f3a072473348ff9ea6073c7c448fd88223e12478ccd311d7397c0e48f9691cf003400d8141015123860c5818d06a25284a4a833891a324a437489b2912b249437489b0910b19ec1af94a090f7074c0e38e5c90ef0d44006801b04e24c5ca50485381ce2252428c25d04d223f23fac1890316005400d942f018609141bf89348d03003400f816f01f918d605d89168c3705640b844b182a620ba204c36b0812361a233c0e901d62212210c34528491026433877d29a50fd6136895887c7050439d836120dd0d4e3fa8390865f160c41d42d391ce1ba447f42118282084215dc8cb0dd2238a14fd351072108461bc835320dd06761bf81e702820d7419c828701360284011419b8c0247b2065c471171902c601d80b101fe118c2588083057101f603e82d306f64da40f3834f065e080c1fa80cb05760adc746832903b6066c0c3899d228a376c9f59145028606743888a3e833b1a0c2a085471276041c2798b3126662bfa03ec2d306f64da40f3834f20de46d482787d504f601f410890390922067401e83f507420a7c053809f20d217040f3837b07c6123c11d806b02ce16242388c3f10a632b21f1c47114562adca008cb4853f0b4c1bd834f20de079c1089039033a46d49b4803d07ea0e84341807d0faa0a7c1f18467185e30cc55243e3987e30cc55b429f86f605a414f421180fa162c1bd82d303ce0d3c8da906f01964da410882bd0bb60a841f185ad07ea0294019803f08121b041e083af0c1e10eca3144098196084415e874b042e01f21f1c211057a176c3a5906f26d218d435c8ef30cfa123c15ac0a702e50a8612083e3047501f6065807d054208449c842a186f60d3c03e82d30faa413c0f3903909221d3401e90690aea0a7a03ec61b03ce102481c819d056a102403e800503ce40e401e837b05a61f541a7816f0b320a7c04f85c103b6066c21f429fa2722184909407d83ce102481c82d306f64da401e83f5069e186c3ea91b5053e431481480a7013e17040ed800502da166483b807d03762b24527826721c506ee7058c4080fb0b4c3ea837b03ce0d3c8da9369207200f41fa9077209e1244065904304f605b403e86811c16280a03ec125280201f45468ac30376293214fc37b069e079c8da82d30faa102481c819d26d200f41fa800503ce0dec0b7816d0b2e0a7c11d9213054240bc430429f810e08e414f440986f6079c1a791b505a641bc065936904220af42ed8851014e027c052845f0cce17041fa842103b6066c1f185fd0876177c00e848f000a10242cc83fc90a3032c10882bd0bb6186c1bd82d3209e19f42d4863525291a064e088531375186e3af80048a7319ec3b0407d9536291403e861b04ce39921ebc471156d0ad6994910b0b590a7e729868081970b4c1bd936903ce00ec1fa885120720674711837b03ce214481c834f05a6) (q (ReplayFast.packedGroup 6 0x7c0c4817511be465c0c58003061240e45658895003605ac2de837f065d22861cb88d90006007c0c48175001a005403f8309159622540c5817902f60d647c64895872e000c1834397801a005446c817500fe235202bc00d003602a2001c8d902ea16bc02b8351072e52848cb8002872f05d41cb88c090f343942a1882e8d331a640e681d31d4d14760968f2a894304b40988e3a873316141fb422586ea089215dd0f5207e40b2138c4a10a3905f62ae87ae82eb26341388175048e05f44c389930a1e23e20bec271131a0d040be82470312062c1b5838f0fb622cc940837f12fe24d2153c655105509c60ba899e831b039425b417d874a05d43b1839902fa09c44a2417d82ea267c0ba839904e2091c006801502fa261c15380a700fe06342ae94850dbe054c49382bb061222820c6c8af1346241a0bec39904e205ec1cc836b014e091c77b87dd20821f6c434834107321a840fa817d031a241c4bd88790aa652bc451892b0f5e17cc36585c70d1640dc8e1418d86ba091c0ba818d030e1574a4286df02a60afc2348894914306240c386c728e10e661d2896102ea091c197c32f120a22842c18399053d0cbe4cc8955118a517c1974999928a268c459496192c226361d2894492c325840ba8993130f05ac1534961848e05d4006801b015a267c1b5855320be1b7c47c846d0a1213fc4b089871e9626324c1c57d10752606374905e92ff4a3c459497d8fbe0e424afc47d0a2613b24adc58527c523ae1c185de91ab06240c38cd311aa23aa4a9c5710e992526387927b0a0a411249ec061006e178c4c042ed85da0b9c19c493b850e4aea49cc5e5234d24c61b094a8925b002c003812685ab0b8416a80e2925715ec8364925867e1f6c3ee903d0f2240c4096814e92433c140958e6c92370dfc1968289054124660ac89aa8cfb0cec33e45b5849616d246ac24711a9245e19d9352829b156c0a649158af62522488c143275d2426192940e9207013c7b4465d8a2619723ffc5890ffd224e1bc889291ef158c54148cf8ae2535a45dc5d522990ee619383b88bdb11642f647fb86461fea453c189296522763339006911f013c6ae4889809e3342441c04f1ae921de0278d609093183493046dd866645ba33ec3651af116e61ac93e08b6b0d9c96845a786764bea2b9c2d5143d10062e98cc887730cd4200438585121b72169c471166908461b48d028347154c59b40c1890212d2055cff50b1d007e1c2818b031a091c05581a306a252843218025003e0e6c2ef401f85a6029c1dc801f120e05bc2da401f803e08442d385b902de05a406086ff0ae622ec44a80bb1a4915ce1288572803f005400f816f02d20484060867d109224c42348938909321244578469117521260858189017624ec10c8e9a8cfb241c2dac46912210ee616980a7003645ec1d183b885a70b4c48c887704aa26ca169c24706a25284321937d110621dc12a889c834702ac1c2818b030e091c0d194a120720d7c1ae82d30b6a25549fc88888b6b0b4c129888f27f224621f1c81b0f32219c84241a381560e140d185b504a60f8c48b45df8e7651122dac6430ce219cc2da8253120d16d61b5825312320fd61a0855d25f9068e055890504a2233a055c3f5070a062c0c382470b6a052405581a312aa206c3cc8867266a190c81c93f91235068e0c485ad10ee50ba055c73b034602aa2dac175070a16d42d78189002a091c33e85ad0bbe1a54899816910ed19f61fa83850b6a169c0c4818b002a006c123888906ba5284053867d0d7208fc11e838301850fd61fa83848157061c05543f5870e061c4248149114e02ae1af83f50155229e4248149070e0a9c0bd48498b6a169c0c4818b048e05d4447835d2942029c33e88490d7208f2424c24702ea223c1ae94a1014e190c1bf8383109223dc1a08e0b1279212646288af114e21242ae936b0fb923de0c488ee870b091c02b838491df2484985421ba676086c95c43178e220c5a470c5af0b4e189a46ac189030e232666981c703a63952460c8e100ad22a613e81fe8feb0d7c1fa4399921202ec45941a386f609ac470417583461cec1cc835f0fea41bc0ba83a511c11fd61cd87f5070222a40d18768915323041cc835f0ce2528412388a910ea1df41c889449183068c4c943e384d209544824399801a006c05483e307320e140d188c1070225141c887db10d222a44c948c1801a006c05483e307321fd2454d01512690e661cc805681db156c07687748feb068c0bc469786c215d44be463586d621722b9c46911a90e16464826304b223ba0d1c759122a0f8c0d183830fea382c45941f984a60a7a0d1c91511520e1c2d781f906c2169c0c48015030e09dc8e386270e9652840d188df11b107e6454838704ee16d42d789150d2e22a41b083e3031206340c38385070203042b9870905be0ae431a88a11206346419d81f88c6b094c87d8ebe8ae724541f183850702030445485b50b5e1a5c0c485991212094c2b988f7118218d4a0348f78d123f7c3968fd0870b2454454838707c605ac1c248a98eba1d6448a83e302d60d8c4548e0b11ee0dfc496488586b63e32055c00d0036091c0d188850155248e1bf82fc922b1d743ac873b001a062c0c6801b02e2050c05480ab06be221419c824706c60e0c1c0888f133225144848935067e0e3c8198d4e91f7) (ReplayFast.packedGroup 6 0x1c2427983ed001a038c143846d125d19861b5838d29a60cf4474440b874e0eb42a7840b0cc112ee23e856f11321be49c980f9237212ea44fc5dd1261226e0828994893b0cec375849d071922662ba847d0df203e4443c515096d20061d683ab027a15f475a47a5890a045407792488f1b1f8c4038cf28997153c2a889748993224426484cb110e251a32bc553119a421218ac58f104e1df41d683ab1d6a0c54187838c899704340b488b48993132444887a507520eb42bc84cb101e20842c785530f1a195c4008169128d21f63878734902711c44cd480191561d6c23888c28f1b13242bc83a9075a132c409878d0efa04dc06883908f4b0ea41d685790996204c3d293a08993041444d857f020a0eb41d4870f110e13244a7881302d21e9420b88bc8c670d842ba86328eff0cec46c4657918e05a44ab45d1903e200c24b452f81d6195a24bc3a7075a125a082c105128e17443af875d136a05b40b788c3113e160c2b0834d0a5d1276400849c8caf1bac24e4105820a17462e889448b0341043c8904d0cae411a082c5990ba204144b581050ba20dac44c89690b0a1d644b6834120c60e344b387db08fa02346a28580820b041445a816b1122144443e898908de266c3ac89a106d61dfc046898e820b16642888105131e1614237899b0eb2268446288e710fe26224afc58512bd25e637c906892c300fc414494d800215324a2c46f12c502362b0808c8eff14043bf49358c160b02459c6e90aba417a445c07b12ed160644588ac820b16044598105296d1e2e1c8878b276d222e0b5888a91b303ac4bb48d581ca24d244cc505110d169e08785a68ba3235445a85d112c120461e592ee8ba320444a285d10ace1d6444c88d9067e253428288ed12f226b24a6c269129925e63ee879111b9253619f836b071e1f743c888dd0a0a263a46ed35901ca052a44cc50b131117462e889a0910f0dac3bf4811928a0dac3bf898f128a0dac42e85d11022221c2b1833f02920e1c0b88899130a4d6407285b29133050c23e85850ac61cec2a68971074e0ea41e18f4b088a40241f3801a910f251443e89889023251427a85170a3220441b5877f10fa2692026c6eb009921f61d383ad0ab603a42fb9056902325141b5851709ea23543bf88b902d622623bfc3ad075215fc387881124f5174643e84f50a3217444a288c511aa221a2e8c5190a2e13d44a2877f129a269226dc5d10dbe136c98e477f8ac20dac09d83ad075615fc3bf886d24f521f643e8945114b0dac1a088dc90fb251446a887d117205ac44c88978ac22cb243ec94506d621f444b92971311225e4a288d520c6221e44b816b116d21f62c2894506d60d0445285230ac215741c687db10d2408494c870922d621f40b5888690fb11f446a887d096222c2452c94506d60d0446a808d071a1f7482087470dbe410c842896110fa03e4452496182d62242046c36b06821dd432b808c92b7415c3cc88671989255636f87490c864c724a2c94702da25124a6c561074e0eb484e86e72229251646a88b4910f047444349358df2410a495d02f0029241e0ac88e1829205c246ac8e10eb2266c3ae894704d223542c183770b32164c4838891259a0e444c787db1a8a40f4434848502b63464493c09d0146041c38493890019241e2c18377027a0eb41d58af10fb640f443487c302b6346493d855b020e1c244c7916b131123564b888e10eb22352470c9a10b06238247fc0f92085238647088ff02a6186a47fc94702b2241c47f8170920f04f41d683ab0f8624163ed88e691ff15644c4855d0ad20da42cc89050f46056c671810711ce1f6c43488ff26b2263a482c7e311cd217e1b4885e91c323840b7889091ff25e44ad929891cf0d0498548e18b3204f41d683ab0ac20d343e1877f0f1e1f6c42d879d209a08343a380e50dbe23849d0810d2616252c821894c91c34e84096812b07460e9c1d48feb1fca109c736417d84d205f246cc97111ab11ac4cd452f827a0eb41d5852f0f320542462c3a7075a1b9c2ac91151989230636f8f4a892f1b9c2ac849691670eb41d4810d099522be2c49278893f0d3c893449d893a149424f48a397aa02ec55b47338e6623fa450c6df298922561648166856f03e41ac82c7040e0ada432c6df0e7121261ac828101f220640b4816b0ec920669c986f925b11ece140923d057d1b5e132839083030dac0f1833d03010c760f3831d050e084c01e800c8cc70b84171830c843740f4434821a8c9b1494291870f099117ae19d80e70b6716cc0a545d1a6f6411a2ddc663002908762848d87043a219429488070a7d16be2b3874c8b4b24b487f448f898a130479a43c1800a30021dec7db10d20dac2bd88e70fe105f6326817c8743016c3d9912c801f3cd479f84c11e6d000e001800e833b000c0ce4129800604a21cbc0030bd50cde00185d0865f000c36b42fb800616ea17ac0030b490b9600188488593000c247429180060f020cbc0030779062e00183a08313000c19b418780060bea0bac00305e903c600182e480af000c1644023800603c200fc0031031006e0018290802b000c0cb400d8046000e46c8187003e06240ba800d002a01fc46f88e111421d6400d85af11b20e5c0c3801f031205d4006801500fe237c8cb818b00060c2481c80568037003400a88d900fe22842d78397030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c72421c8e9108619fa499c25d04c62b5a421cb890fca323a3e2c68f10861f12497c86925722aca474c67f11d2029c1c381710fe223a433f836b014e24bc3488a270ac21084607492f925219fa486c73d21ad241681e88d91565069e02081a691d319fc45e87f111d209b40f3892f04c629244868904925f09b41b581e706820e3c3ed8ab3121b40f446c837f216123a61b588e904d2098c5a048e986820e3c3ee9041195a3dec64748bd8cfe005c0b588bd04c6225c4ea48bd944e0dac1a0838f26f21f723f8c67f002e2f443f888bd17a120f641e87c4917b05ac84387dd0f22289c419c5612945041608288328f8b04143e2459d820a16723e9c1050fa51db6082876c8ee704143b947f1a10e1f6c81e9199156519fe00b87f118be1d7c00b8a27117a19fa466c5110c2e1cda45ec16d117a5004559467f919a289c00b816d018e032469d890d104a19fc474490d9a760324486867f8cfe247e1d18ed0921b2b0c2378a9e91d34a5c55d48cd802e1d7c46648d9a74e30ea466ca27002e23640b688cd280222f246cca27002e2364474816d119923a68cc93790f3923665ef93ab178d233656193ab1551231e1c181668d230e0c0a1867306ae079c1368ea3236a1fec052818b26d21a42412c51909b51fc600b816f18bd19fe05d8bd0802f32ac6578553104a005c234846d191e31f40538b8904ba15ec1b58ef7290a1fc43f186df0c86201c33f853f09ea4c746514283850e0b2200bc01718bd03be13681e706ba0e0c0a18ea3236a02840c582410d2203bc9b482830a8a51ca412c17b002f2094660801702d228d400293f9183122f645e8a26904b32bc00b81690aa6289c2bd850f104923162bd88a891870964a7148bd995a3c7c5c448a98a1e4b7a420cb310322303a00bc01702f120ae4aa87468e9304141a5881d103e21a482092b91a3253143a486cb0be6171c324882a904b4de488347a190d23464384903d2742041c17c81b5270a0a1c24b476f8f6e077a153c2811a2909fe17f88a8840302ec1b9850f0401005e00b8caa843711c46564017802e05cc05381f788d2323a00bccab0ec20e940828173002e085435081f704360ddc13f8125117a230c2a9834b2152042c49b850f21ce337c124870b0e1a1924153427f86ee04f41bd82150d420b0c3b78caf0aa60d2c287868101ee439c66f8249103a207c084870b0e1a192485890410d1e0784842827f10811dbe5cb88250d020bfc1d9d4031039086e2bd8ac514ba086c28785530696163c97388b1103e2a2455d904105fe0eca0fbc6a103ee1e8445e88c31c1604141a5855306ee24dc287820121ce337c12485f30e16192432a91b110821dba461ce0b188d22f67058b668f4315ec3d082ff0502500c163881d0a1e14fc2c7855319751e86412825916862bdc0d187a0904b2e5c5ae87c18aa61e864c8868087670a048a186df076507de52e82591491005e00b8a6b17c2143c70583770aa61a0407b8cdf1752207c0838709208213c48428ba0802f07dc00b81250e460e8c7958fc504424664085903d1186311a110c7111511005e1ba801703c607dc99083a3117a466405d87a11b623afc3e08709104a4e5c11048bd83ee36941bc8375002e15ec562821b0a1e4af41a5849f1f762aa412492910a36147c32190e484372b1453e850f0aa61dda00bcb970a1e005c52e41f7820a22f409e8377043624345f08b4f0d02143c2a9834b103a207c07b90e719be092482081090be61c2c32481f70caa42143e987d11c161daa10dc24d04362e5c461c81d0d0122f652e824d14d522e68dc84b8915b0a4418e40dd81ba22b245bc30905f122d628780aa8eef1ddc84248b1a182422c29f48ad80d6049a455c6d503160902454c34f0502345444c489f83ce0dfc3ea93c5236a1fec0db8290913715843c792d683bb06440ee872b1a4d0ef61de8ef6864f0c9c9c248998f3a21b468c93a1075b1c2408384f087570f1c9714105913615ec0828555075a0eac09d850f1d692246241932e861f09f43e54105820a0c3c4ca488793a61532409c5890312059a408d05b115120062ff86618816189a264ccff113d125e04e80a30019102e2ea85d312610ea62b7811b0312008c408430f8a1e0c3a18ac3e9115d0c3e264889111360c5433085530af60eb41d5880107523ad42a9830f0b1e207c82087470dbe200c205816908da22b42e88497116d17462b7847d110d102e072840b02d211b445b88ad1e9611a445843a98752154c2bd85d10b1d0ea61d4928312950ea62a986610af60eb41d58eb50b1e0c3c40f90410e8e1b7c941846912823d2c1d446618e82198445c810522e519862a9880089971d6c0bc431589920c544c743a784ba43ba18ac89b062a26843ad8812862b268444d857b074e03944a3831508162624409846d02ea258a18ac9710aa20c521d4c46d127d0e9e1d381050ed10e9e448889b020a251c33083a709760ea42a8891f284e1f6c43494af202a1c2449981790b120474236916b0a2a25721d4c89b062b15ec18a43a786d615d439d857b028204141d383ad07520eac26586331d6a439c6f28ddf061e1a0c29084d721de10a42f682470d9119864a3857b0cc20c542a789888cc304141b081790b12028c04e81890c96029c4a3857508fa12ec37786f526b251dc22280150cc21f6c43494af202a) (ReplayFast.packedGroup 6 0xaf2566c43f0872175c8854abb87460e9421d8f23075d26860f5808713420e8c2368a83177a2ace12893ec8c5b168c3164a9fa5ce2e92544c78910892a0e2368b1694fb1c7417c4a6b89061c82532c9450ec1297623e8a4914860202528c60b23ed292601c80350969290e02f806324f10e162418384838b071427549a5814a269251ad34d02e6287e0ca81531277045c49d49a5813e029c4d243858e360e124eac469154a382c61749cf88d2301450c93f9192926d68ae886113692706277848320ed25fe4bf82128e671ccc7b08f9903963f324dad42b024126ce39e856f0ff526c621b843f007252f231ec59f0c7926be2a386da935b057c0b949a9828a42ba4d2c1730736204a46bc07911be344c46b8e4493430e940f546db8a8a1b6c19c499fa6ea005214ac27d01ce0a524cec46d189d0ed61da853e930b2614549499b886e00e421f45338a663e1a4ccc11f022e25a24cac60b0bfe10fa198c6fb0661264e134825304c62ba24c8d0151871263ea768c8c931b094c4f749898ae20cda283c5071449261e07288be89bf3d2c26f88be930b02ec5d844959dfe12547e348eb83ce23aa4bfc03d227125d60a28bd883d707aca364969813e00324aac0652145240e05d8bce912b11c42368c8085170a2c95d4679823e045c0064667a2a22fdc3738bf28bcf0a342d591ae8ba30a0417e456f8cf2199c00a45518e3a1c6c69544919afa3c8c21e41eb814e15442c5817903d64d34234850f112907ae248858b02f207ac3d2809b014200342c4856f0aa205040b1806900ba13bc275854509061fb431989570dee179c2e887208bcf0a0438e85e68923162c0bc855109ea12449a68469112b30bca468c8c8ccb4b9c57f44918fda07ac2c589570aa218cc0bc87a501360284006805d02c614841f481410dee1bc439d843b08e211a464986710c421b1c24885e68c7711c42348c928ba317fc21e89628b53013c9e6456f8b1617440bc45518b1607ac25d876489670e0c44a421d81d608721e6cf231f0212ca0f5c0a703d50cc61e694de83d7162c0bc85d1066215442a98c950b1605e42c481eb269a05044aa856f08fa1cec2a683310aa2255c31d91f70b52026c225463b92d251520f5c14112aa15bc2c581790b1211f439d854d066215440508163012e112c33281eb0c761da448180c500d222bc4b4c51508da31c24b1c46d08d231c2198c58b02f20cc42e8c0a101360622198c7ed12aa162c0bc858906624d344ab86ef12a211f44ba85d1197a13b22e8c57b09ea163c40e882710d21df44b443318b1605e40b1895508fa15ec2c4897f0662174445784f312ea13d43848bf10b1e533440f915917711746034913c866302842b7847d0b120d740a081e7017e02f416480232862038c198828712c616842d481410ade11f4198854d00461c84a1d84f30ba200c24bfc58b02f2058c4aa80a10ade11f42c481410e76153404b844b0cca07ac31d876912060314034897512a1240e05f826d0fea08f448186c892ab25542a78551191925ee85383e120fd25d6279897509d525c63a58ac692c7162405e8971059125564b1850f12aa20843c48bf1161621140758c5c92c715ec4b1836b1ef20e3419d8af292eb13d4384880492e312147da49638fc6201c4b1496d8efa3de24b5d015184125a61b594d3202a2fa20cac09b0329259e14385de92c711a42c785071919257622585b10b521c824abcf63126125562bd84690b1e142462a495188d2314a49fc54f0aa22a9a491c58b0f7605ca0fbc1dd0e561d6c3ae81f68f771cac3dd875b03b92416009800702051eee0ee816f03ed086e2878cb683ef086c65541dd8e5607dc3ac81dc8ddb06dc49141dd995a077462f89510e5624fc513895517120cfc134836b071e1e9c3ed87dd0a4621a43c887bb2532052c38880e518761bb44828c0e92ab09a483486f911f6303a49fc269144e328c499d20d20ad24be1e18519087124161ad9393050224fa420c6eb0e71077662f872b03ee09a442089510ace029c1c887db0fba1f8481e8869120a24bc3dd87c90f6e2e2455986831a76501c9d08d19106a02d40838709013a41c40d481b5036e2c9c49981dd181d24fe321874b127d2546656846b191d253e0da907091734e4c37c80f90b3222e2499c36105020bec02b92d9066d037606e823a908305ac0fbc1f71955127628580eb093907de0bd876918be07dc4a889330e56253c33789310dbe0e443ee87bb0f9253b465193931712303c4208d2692a343e40fb478d8a1e1e341c8494f904e1df4499839091eb143c47a48f381de25422cec25311e50656050800c8327064c0ca859c929715542a88a1c928f01e409b49458cee199400a41ff8dd603ac0ff49418e22308a474c7111889236646c8ad704c22d0246cc26704b22e5245ec7111601171e2e3883c90f34f24437483d907a470a3b9d0731b0d16763b9859c90871c445b347f18e624e323d7cf9b27e51cae3958cae82fb160c1b4817d0aba0d043d7905f071e194c32387db10d24a6495c85f30d961f12395c84311d21fc433f8341002e22f41b58b8904ba4f2c3ed87dd0fc240f4434879120821edc7a78a27125e1a0c8608ab30b06056c99d88d91a32328c08380b50e1202748388b31035206d403c81df00461cac30e910318fa190c28c8878927f3be415f49378a32)) (q (ReplayFast.packedGroup 6 0x308ea68881f0f2230746d58c0b069a054260eca230cae27da60dc469007a315c01e8469143a15ec28792e71a42163c6188c07103e0a0417f834f1a2a1d6c64e49bda59a26f21d6c9a7137903de1bb850f25ce348466f80f718620eb46034c0f86760e22405c80b099907ae136838106ba050c0f381ea98030bd42594ae584c62b92149c21305261d325fbc3571f192fa617f8eb297c300f44914bd9874601f234cc28101f21a625e0d0410f224e8a402c1ed169d1f4e1c387ec8ed71dac3e9431d89fe1c3c40241eb83d62434336829103164f0a0f5c26d03ce0e041ae814104261fec04d81eb067208ec05f831c97731b7c4ab4b918e324a4a5bfc1e724f61d44185868304920904321897e96c71b7c94680e5108a2722531d1131039274e68593d114c5269e1bb89a6931f14144b1c70f299918ee12e8b62807b143c5ec84690c7600f40058b9112c60cf45e08b6309762dfc9734963a8361f6c4349015185d00f65dc8589001618ec5c8846913a604745ec8963067a2f0401e84711705258ea0d87db0fc621a440394af0e12258c4e7898e97b318ec234850f250632525e0c33d06762d5a5bfc54f16fd18ee31d8950977f0d2c95f90c117de212462a4bb98b1618ec0bc45a9867e15542be83690b5202aa5d4cdab17dd277e19e833f13bd2e864298c1e94cb29945484b97a5ae2e0a5caca2111522e0a3a4c471155918ee3a4863a954f295c67d8349029e2a9c07286f908191d265c881690eb6274c234800b0d4208543a44b91801615ec2348b7d11522862580c9bd1b5629da57fcaff13bd0a9e8208b8513be4afc1538b5692df1b7c5804749992a2a944b78b7d0aa61d243404b89870e24025b9c4750f852d9e24f8235107d00f61b0934d017e02f408e85890706050c3d282810f660bec2e884b317ba00f438e8057057d2d762bd836b11692d3e1bf912696870a04163486590ca24c2598c04f03d52c9e632821d18b91ece39d814106c20dfc140833903da2f742ba81b7036a0cdc02b82fb0cd21eca2d4c33f0b524c2a590c2ff00f92c7e0758296962b25d40064abb8dd63d923cbc13b0f2e4b5a51ac375197d274e2348bc50c7628d42348abb0aa6274a583c169155d2c062bd92e711624afc5428aa714ee03e42064aff9b562d5a57bc70915e704742784ae1869622c255dc20108d228d4552850f0af6002c5be92df02d228624e9c75b192924964298c2e9033429ca4b463f8c7e112a0cfc6fb01f6067a0e2c1c509d118fe31f83388d330d6c40c45a98aaa24921d7c3a3075d14d62a18534882b1a6420a4295868a0a52158c2b10b51202627b88088a5f142c297467f8e8219fa1d0c5fb07410ade19682b6893f0de424f42e785ce515a1b6c00b03ed01f6135807c862f0db418b486b865621aa47ec5c311f90ebe1d283ae8a6b14d44e946dd866a1b7253ec7fb21991f661a487d894d70d7c338874c94cb23d44de4a35946a258a2e6c5530b9929262a98341015528d67478469001616244a88bc516fa0d9c68187db0fc621a4403898f102a52bc28a8c2f0e1204748b54815a02a40cc19e881488931a2463141f1889207c24ead4a702a107ae0f381ea939f14548b549a99486292403f48318d1220c24d2c19502a64aea312c40b0c4922b676180cd1cc51b6e1e3843a8ccb452c977460985221fea16cc71b0e3a0b622f3ca6b09dd15467548ec503963ae20f5c1b5115a0ca419c400b83d615442c5800b0a722c6405385e7014a0dec0f38351264226940b982830671179e00581eb0aa2162c29c80a504d6079c1a882130746269403e85e70c1208e46be8f188c13002c0f5855104d6079c2c58539014e0dec1a88213014a0e8c99089a500fa05cc05f85890db62c6416489a92862179c3ad8c1b287a28cc2d686bb20ee1ffc27a8f251ca619922f3c1e7286a1d82005c1eb0aa209ac55981e706a20dec005890d0b16179c30489cf047236fa4e7c58b03d61544005826b1566079c1a8837b121a182431d85e70b5a1ae435d818b042617949a489628c132bf40da8a34833b2bf40da819c8bcf0e8c0b4934d023a25fc146829114c90a360db8a7c801727540f583510aa209ac55981e706f60e8c03e86db0b1616240b4828d21d616b405f815f0c1244e400585e692ff09ac0f3835112fd18261bd81e706a2177c19c87610e7a2c64336936d114e13ca146c1eb02d20d442a8826b1566079c1d1807d0b160a3430489cf0d7225fa4e7d07d157518261bd81e70bbe2b843498760851b07ac0b485890aa209ac559837b074601f457e81670c120454570828d20fa1d6c4e74ae186f6079c1a88bdd06721a5435c8b18957750a414645398ce614e2559c0250c864cfa456c289036e22b24d0c1b515f9267e3758ac085b30b644cf48d388fa234a2a8cae103d6031c908837d0b123c1c4d083a5074642fc0b48af31576394c559875b0d76188c310808f2272031444e8069002a120c27584f309ea145438485511466533454f4ab388e22acc5ea4abb87463e54a67929f15752bce57080c703d605a44d0846905a62744591875b166e4a5c26f8b2e95d30f9c2ff84ee8a6314c48bb4ae195d207ac570875b07460e942c589a508d22f1464a82510aa6143c9738ebf185e02ec9a68aa495e303944224ae988d22c8c0f5858b13492b860f5858b134a18ea56bd1cf1e4a) (q (ReplayFast.packedGroup 6 0x1df48698c1488cf0a9c1298367070e30542a994d103ba00f460a8467121611b436f8c0d1e962fea41ec5530aaa27fa40ac70f19bd1e362388a2a854f0a9c34dd4d9014e03ba2dac033229d0a9e0778b89054e53642da825306b6192c36f878d0a9e1a6c1c3850f0a6e1c244c883811a0e07743d2811d269a125c03385d08f1b094c3c645b586b61be49c9864b0c8616d4065462f971e4b8451642a7a9b2094c1538d0706d90a9e129858b054e341c00b42a78af6094c01e862f0a1e23e4654854f054d18be2c4825306ce0e1c0a1858b08fa2f2442488bf000250f436f8467188220545c7425f8c5e20f20ebc56104bd07460eb8e511f2207447ab4a1d9cde10447344a1b941653220ebca1b0396075c72e4a1b9f6607247444a0b881e106c20e8e7c940339d4786812b1e7927de06b9122894351842508ee3025e38da4f3c00701f9086e282821a937b19dc37a89308c0f15b4303496f81d2156c9e949678036192a4a8caf904fa2c0a4a5c2ff0502523c31393290bfe224a420c50b10812526205910a859f0b3c3aa493f8876147a492c3a31df924563448bd292231be47a548f583de4202448c6f11121227e33a898890cb417460747d3a3920bf23b3c3610aea4aaa149c7c90632078414947498e1e41d49e844f9865a0a141504327865a0c9a149c35f0525013623b84f90099060e0c181850fa1089612a82248d3b144c93c46578b0604f45b98d448717098c1c544b78ac612da1f7c357113d0f761ee83ee8c9b092c13e81808c774994a13460786be1d349c98ac68b530d7c33b85d50e9914961848b4f060d0f7634e83dc89bb079c1bf896687bb181c853823e87b711043008438877b0284011927f00190d4e083895e8563043c0868a84854f143c1a940f789fe15ec1b8871912de149466f40ef81ee03bc48040f781ee05a401e846901ee0a9c15884ff0af60ef4292855512de28021dec46912490ac60b48c311296214a153c2a701ee03bc0b4846908e20ac21d6c6f927bd0ac651085550ff2207c3c88dab181228843fc881d10d215ec5ca8b2127a22f2a153c03d01de11a464d80f702d228744a5857b0a1e34842c78c07103a21a44408bc716424b7c5c040f788d200f407b82a708d213fc2bd82b10a4a4b344b78a848563269ca688a6315090a9e5548e0b186103de07780f708d211c49668aac81ef195c07b80ef08d22f8415382b10aaa26f2158c3ad134e534440e881f10d21e444408b0114ce2c8455342a7955a28842aa89a681ef11a407780f70aa611c465040f781de162c3b382a702d203da153c03d08d203bc07b872b29a220744348d0b103e410427f82a707b60ef460f82b118690f6e51188f518b50ef6820879102860ef444083dd0562282c5d48baf16d20a043ea8357009e2f021decc5911ea2882153c03d08d21caca68881d10d2342c40f8791054e280440d8c36854f11a4077803d01ee1caca68881f0f22207443482a7144632846d589111102302c5908bcc854f0df423494d1103e410440e8869077a22041ee94d1103e0f6c1a782ff05020a9c03e8d1513cd0f6ea68881f0f22207443484ff0af62bfc60e8d21173a09ac5bf43bd8f2228845cb8dab06a2137460440f788d203dc2a98c9481ef11a407780f7134e1d22158c36b077a514435390e681ef00f43dd917d01de11a407b83ad134e53445568aaf103a207c43487912082342c4408b0120a62a145338a571642299207bd17d0af611a401e8a1d155216a407b8c56853b0e9485440ef807a11a415880ef053a1f4c3dd84ff0a9e162c0b4863b0c66146ca4d891506d621bc4a4880f0c2619341ed8405086e31ca31dc2b1053a1f4c0b48469007a03bc3dd84ff10ca24fc4a894a51a0e335c087863a92a3215466b810f17cd24fe292852312de307a432c2b1053a1f4c0b48469007a1eec27f858b1092219438789151a0e2154437877904ba1cd45dc8b5690cb05a44a847d385620a74077803d08d21eec27f88650eb61f4c49f8699259a335c0878a84927f4b3442a8a7690cb4b3449f47d3a59a2a4218ec6130d82219214ec03d08d203bc2a98c9d09fe326429282b1053a2abc18e87d318b525be685810f17211f4e42a8cd71816043c4248c36863b03bc2a9846905621494583829d807a11a464e84ff021a0ddc387829c81df0ac407787d3063a195c15847d388d200f43dd87d302d2314a3e9c9a70eb62a42077c7d301dd195e01e87ba81df0ac432b8469007a1eec27f94d1134e207440f88692082342c4b7816918b6307c5df93d116d203bc5d7496f95222abc93d870f061625bc13a4657807a11a43dd89a70cae2fbc0b48a768caf11a401e87bb134e27dc32b816918b527de32b8aae93bf143c3bb42b188d200f41588a1b0aaa252c8be948106d627dca5289df271624524fbc85513ed286e1588469007a286c18e8a1c943723d4158c469056215548be875b1415202e405878e92234b5c5c242b188d249ac60d8c2305621ceca68881d103e21a43c8875b14162e849e88281175e244496b8b688563308ca68881f0f220ac4505881b18b50ac6a68881d10d213fc0a1837d069e05445118d0b0e1e4f4413a8a0113ce1b7c373828105fe103450d82b90b6e4f7407982b1185707b40064151a9a2207c40e88690f2249ec18581509847308ca68881f0f221d6c5d4cba91415) (ReplayFast.packedGroup 6 0x32c2c5817b07460a3c0c28691001612fc2c5817b069e0a3c0c283830079172e05185bc857b050c42c40cb8b16032c3b442a38d460a8c35386ab202d0a8e80f86b1203103763c887a481970e8c147818502d201f4065403d807a0a04365403d925a4a8419680dc80170af434d85cb007a179c1478185054602f405f82ab057a002c0b4815f24b20b2428684f508da2dd469c8a14854700f42f3856b057a1a6c147818500160d3c2c4826f0706050c1d182a300024324223881301f60f3c84a86fb0de6062c815832d27311e969708d1515b9179e15e800b02d21a6c2f387a50a1e1d6c51981fb19e51f661d18e53075e4744041843a8f4b1d6c1a7828105fe2bcc10293568bcf0a3c0c282bd00160d3c0b4869b04de0e0c111934d0746046c909832d0d950aae28a88bf0a1a179a151c47d0706088c08a811b0b12050c28a82a31e9614341988bdd0de6005417282aa8d97080c950469b857a0db40b480cb8a1e032a2f3c0f30019032e2bd80ca8a0f179c27541fb903e1e4440e88691322153c2838cfb03f518be1839194857b0a3c0c2858b03ba00f415e817a8a1b11f497c42bd87061e9405182c9013a204a0c2c15d030a054400b82bc875b03dc54742bda59a03bc2c582b5075a0af43ad862f0d9614344c743ad81de162c15a84bf024a0af43ad83ad0aa6534440e886913a50eb6547869b14c10af6077858b056a0af431780ef0b160eb43b046cb85fe2d0a1d6c2ff050215ac1d642bd8b161f643b0862f01de25e415e86ca8fb303dc54646cb89fe03dc418855513750af605180f9069e1be446782bc8d37043c126829c8c5f18bc3ad8327131d18be3658809103a21a49e845cb8eb61caa0aec01702ba248a283ca030a0e4b9a0aec15d0d35085e2e58a2a82bb06140a88017042e005c0a888b1007a1d6c005857d02ba1e743c887d90aa611b43178c8301f222fa3ecc57d02ba1e74820803d0eb6002c2c5946508da13d43ec847d117e478c64188a116e922c60a8875b102b08cc1004217842e162c0b984bb0402153c9ea8ca6854722fc1518f4a8d3706140a880170d36005c40a488195e2465240ac03d0eb62ae40058a590696154c2bd850f0b1e207c82094c511621b7c5588f4b08da2a6a3ecc0f902e51a6e935821709761b2c2a7869a8d9711c455f469b8a1e20c455b450d8aa615544e343278aa6153c56042338aa6153c6544151973e005c0c2815114d208cc340881d064e0de414082ff27090c9e119850f0aa62a7a119c75b17ad054607783270466382c286837905020bfc9c2881d0d020542286c47117590c9e2c58173014e028c1a783270df2233c07c82bd8746069415e4327846615f4193853f08e22f6a193c23302821cec40e903d119614342a78ba705fe0c9c24f450d903a08cc287850d05fe2a7a286ca9f06f20a049c2423388e229ba0c2ce8f002f005c0c288f882a311c45f24017830a08cc00b8185173d005e077858b0eb6143400b869b02d227c42aa81508d37154c2c5875b0a1a005c0b494d1103e4de42a994d110421e2427f834f01ee1c3c4f1827505fe2d8a286c75b06fa050c2c4800b02d214344f888c516a514362a9800b069e143434d84df0a1e00048649291093e2a7a286c5530af627741a5850f10a622c412489e313d6190c140856b08fa14342a690e500011a6e4f4869b179d08ce0c282331761078e2d58fbe830b061411987d90f7e0db4365837508e2078c4fe46cb8f7e0db41ba881506ea13fc3ad81e30d9520564fa81e38aaa078a3ecc1850fb215ec40a483993fe4b7c5b0481593f222a45ac480b88e2304a3ecc18504661efe0b48bf08f2f00747788e528edb11b45fd46cf90160832345c6fb272a02a2065c0cb25be1e322e5cca7252e32d227ec70f1281078e27e8814830b061411985cb03c61a2c3ad878c8d1705a40f1c5cb0b1603bc233850f03c607741ba8c5d0e1e153c66f41e38b1603bc233800b0a1e0dd42bd8b6b18ba078c126854f0a7e5334429881d0e1230843df838105024d3408e80b526c20bf22e5c5cb141a1a2c005850f18ca154c2bd858f103a21a45b5896b069621244588c5c8d171cac28780f712c6154c2a78c27109231a22e5c1690d16172c39546cb8e1e1944a66468b8a1e28b42a98853299a2bdc5014659a042280a2e5c3750b965344328c5531459172ea0b881c8b8f2204515450d8a92244a0fdc85316c9061607785550466288c2bd81850eb6143c96f94cd16d61c3c1b64185889a162c2e384ff06da005c28681e306920dd42bd86a10aaa4b8412687970f1e1e543ec818510d21ef43aa865103f617cc367868b0b961db441c86590e5a49ba286cb8f0a12143452b8b868b8f0dd4350855521ce5334345868d14c60db42bd85550b1e207c820879102924b7c317834d0e8e1b2c2e34a638aaa258a2e3c57b0aaa163c40f904121ce04ec1a682490e8e16342e34a238a1e0dd42bd855521ce163c69c8a2294af137c5ba4a238d1220745c6886927a20db2485c46918151a6e2bd83b488cf0d6c23342a782264962119c2a704662e7a233c6f90c961da2119c2a704661a6c5a6846711f311c45ea4467867a03bc3379393179e153c5ae4233854e08cc5eb42a7870e0a9c0ee82531a0d0a9e1538467007a094c1c8847108da1f8c6098bfb100e05d4a768c0c88cf0a9c1298467104e)))) (q (q (ReplayFast.packedGroup 6 0x154c2bd89de82bb08040a88e8f0eb62ae20a8d26b03d205740a887c117ad05761b9815d06da1eec3f7903d103a031c0f4821d0d0211b405d8c83171e305423385150a1e093463283a51d8508760f4858d179e054410e8bd68b1b07a440a45798be61f120f4c1e904030f5c47c837327aa080405d85790a1e0db42c580c7171a32b444a824d0a2a468c76143738fde1e8c439837324f515e62a78ca689ef173460a449b8a9e202423b84f7093500ae01594928ae70a1c600453192ca488227cc1e704d636fa26ed08b0d0112fe3878a04893f2a243c9412380be048a233c33b1572260c5eb446384da41fa1b3c3671491110e338860684eb1c6413a43b3869e252a17dc26d05f50eb62878c848743051426e436f828623aa193c15117450616147818482bb0a3c0ae42ff86fe1e8216cc56d11b9092e16f82d88303092c0c042fb864621aa055c57b01550b4e40887aa858f18c43478443108d0ae629f8b86856f430454040ab86d602aa159c60b23d90a660059155053108963448224855b0ee4320427590f2342a124cd19274221443848818840747448d78603087d07ee0a3880483df0acc915403d8d7a0912005c00b0b1605e401e828f17b2061201ec03d01dd07a62c584ca83770dfc0da85d0837306dc2e8403d83d2143c0dd803d051e06140dc81ef04de0bfc2a9857d0766163a0f7c1bb037200f414781850aa60dbc137837b16ca154c2be858f103a21a468c870b103e41041b7834b298a0924372864903dd06e60dc81fb05020bfc16381bb0aa615ec2c788210f1207ec101800b14b61b9c13a870909e2041c4a38a3a840720843c4881f208207ec17f82810372028c0dd834f00160d2c8608881148d07ee0dd85530af6163c40e8869202a002c54341ef90d240f409e837721624e8495c8d1903c204242f9858d0ed61f420ddc50f007a07bc0dc81bb05fe0a04163803d03de06ec2be875b051e06140fd82330b1d07ee17f826f076506ee3ad81ba83df002c01e875b037207bc17f8281058e002c01e875b037207bc17f82810af6028c287834f064e163c41087891102293a0f7c1ef151e214c19380f9117e11b455141ef875a2b120f4c58b001605e201ec03d01dd06be1a4921725ad068e2cf85a1113d015e8178694807b002c2c58179074a015c0dc828f030a162c0d781410146002c86c803d06f60d3c17f93f718562d3a01ec0a3104600f4927859f0c0606940d1403d8146208c147818506f60e8c0f4803d047907a66b58e5305a506e6005926a80af162c3b0828f030a0dec1a7805712a619d427c83a3266d015e2c5800b00ae0a0417f85b902e5015e1d1858b0ec21bc437b828f030a0dec00581730146069402b81b92216068c01e93c0837340ac11f81b90771068e1d782d2833f0a045a7804f057104a62039010824f3a1c71f84c71cfd037671a88ac8197097456d4037806e51d203acc2b2425002e00580ee80af484c01ec32d0b71002e2c5803d01960a3c0c2800b04de04a2005c03d01ba21242c5817b007a037415388490502032c14781850d22002c25f838302860d3c1d18bdd0b6e01d402b8203059101d61a78281051e06140938001093e07b4101800c80af0a0402b9195001a111c97686b900e9015e140819f27ba1bcc00a81b700ad04a62338764824f0f0c17792e281bb00f4065828f030a0e0c2c580dd02d21a6c3938307013a02fc15b85ca81bb162c0bd803d0ad6032c14781850d22002c25f8383069e0e8c39190cf226a049c05f82c901f60f3c0cf80dd213e00cc2a192e308c6143c36081e881bb12fc2c5851f01ba1b0409440dd897e162c28f84f5051e06140c583a30eb615e4364864301e2037484d843b15ae1b7c9538cef0ca2163a06ec4f5097e1c8c1d1834f0af2184411e842b065a1f6499581a30dbe163c40f90410e86037450441278e4644d41d1828f030a162c093851f010e07bc28781e883df0d3c35d902b047e0cb40f78603291e00520f4d4911505049e2b583c300ae426c093843b0d82188c094c6211255049e0308f252426473c4cb4057847e08ec0c581ed0d1500f6065828f030a0e0c2c5803d017a02fc02b826f04521c9c2e5817a80af0a3c0c2803d017e02f400584bf0b16032c1c1814302be015c1ac80a302d217243938bdd0b7a179c11a81270ba21d94337864b248a1b22093c28f030a00f405f80bd00ae028c0b480cb06b2172417d86910c5d015e01e815f051e061400584bf0286162c0bd83a300ae0a045b391492a5a3b7a02bc28f030a002c065869103f500f601e800b0a1e0a3c0c280cb0b161a8c36286bf0d8e09bc123809d01460d6425f851b0d220e0c10a812702ce1d94298864b106a1324041805707f207a41838573058641c4094899501721a9c15683a103964042156cfa91d7a3eb47d791d5261e0ab2353cd07161507a60a985b9132e07a42e441278d7e1b1c137869105ea0c1c3b287230c9620d437b8057034a4e7c093936329751a8e14781850b16032c34dc09d01460d64348838302d21d9432586f70de2062c120823f065a0ee43d981b9060e0bec8ca45e78d261ae44c48764807b162c065828f030a00f4137817a807b032c14781850d22002c25f858b02f60d3c1d1803d03f60a042f3914883f715e42c5817b0eb6143c51981fb0b1d179e76f81b70e3e475c2d1932a807b) (ReplayFast.packedGroup 6 0x1ba44cf43a9a76a1b7c40b8d671ffd065e4988459032d0e9e252809301590dce1b9841d08363a221b9ce85083e406a1b6c00b255d0d9e50d8a0b083e104c806431d819a3afa169c00b16da51745fa42b980161dc215bc00b16bd08de00582368533397c2098fb6852f033c0688e32846708cc59e86e915e908ce37386eb15f508763b98d1883031adca05415d8016318207bc33b05a50016005800481df002c61e402180160082055c4491761005e43e884d109e21a43e492a50ea9002e005857b01ee22a4055815d070e08cc33f80f70af60ed4077801703022d6c26f821c846703dc05585f90ff108762368b54815715ec00b815d052e0604055875b0a1e20e207bc181015627e200bc299043a02ac0c0815d052e005c3ad883d06da242c4d380f70ce62a041198bec853302ac0c0815d052e005c3ad883d06da03bc4d380f70ce626e44f98233963208ca14bc181101508761b684ff052d060628781808037006c74c41818302087214bc36d0bf233ba0c0c5550af6060210ec21d0aa615ec3bb421d843a02ac516421d8af608740ae875b01561e32141c73b02e608ce0a1837f03ce0d4419c80a5013e0a1c16489a1001908762aa81819316163a0aed46d01570604005815d06d615ec05584f682bb03bc0ae821d0156002c11987bb02ea1db2119c0ef0302029c055800b1a0e09745ac421d83020dac2bd80ab0016087419e88b50a9e303210ec0ef0016029c0558b5883030604055800b0f7d060600580ab14f2087407780a70156002c0c08553134e1eec5ac834b0eda145426e882a843b03bc05380ab001608cc10e8a7b14a615ec1b5854f0a120cf41d3423381de057405380ab001608745398a7b14a61d6c2bd853f1502207c1a59041056d087607780a70156002c2be8181181a2b845ac418182ba02ac0058e8f0eb630520aec0ab0016202a055c0ef030202ac14b809d0af60daca1387db0fba1f8c4349041100e4a64384815d0aa629249ce94d109ea1b7c3dd945508fa046c01191e282bb0604a13846d0af61f6c43492990e1203bc14b809d0156057442a87bb0532320a055c18102ba0cec28782330155057600b80ef043a029c0c0833b070e002c2c587670af6509c83687db0d0621a441a92990e12057405181e905061eec0ba8297070602742c488130312061405f92f10606020485390bb28e22a0a141c855030106161c182f5036e41c414182fc82bb143c0c2815d002e03bc10e81810af6509c3ed886925321c243f188070a7e1f7c3bc833b20da1a0c005866f070e264418e934d023a1b2411688b682bb0874077818106c2192c36f838702ba1eea0c2c57b0302509c3f188070a7e061455842998b120ea44e742979356060210ecb89030107a61b08966830b24640c0c1e90302087400b818504de1d6c07780a7001605a45309153149e0e8c461421d830a08740778181259a1eec00b826f0eb6029c005915308da143c5c78b37190609640c88296843b005c0778185030209bc3ad80a70016454c3808b8f19522cdc12c819115750616287818108e2061461f81691c160f5a0c2c21d030205a4238829907ae03bc00b81850f0a2cd4422846d01ca22fc64042998f764b340c0816907ad0a5e28a8f60830b21a481e933b27424ae468c80b5020e1a0c384809d129e008c0c2421d8a1e15ec2388ca701d614fc4108789108a2cd2100c8bf28263d2a0c0c7ed030203bc4808201043a1eec0ba899c843b536c6104201802e060407789010cde002c05380a30b1605e44ce90e50a8614f4223884b0ae60bd407184b28303162c3b280ef1202029c2bd83610c961b7c0c0881f0f9231745b58b1f1615060629f8c5c82a3079c1bf890d031609b40f3837f121a118c0db8b310522084a015c26d07dd005e2bd8181040200ac0a880171a4207a44f84181805606043ad88f8840305440b481818302054400b802b03d22f5a0c0c57b04022404077802b02a2005c0ee8181284e1f8c403853f08da2f3c0ba8bbc8403054400b885503032ec4015c181005608043ad8151002e15ec69081e9145908062bd8151002e0604100850f0b1e15543c64201903a207c434879125ee171a0c0c15102d200ae077857b02a2005c480802b04020874236850f0b1e15542a98a0d142a28b40ba8855144d00ae287802b06ea15ec0a8801703020ae43dd836d0b120a5ca13825306ce0a643ed8b8f0a4e21a4326875508da31043848c83023a273a15cc855052f07a463241818056240407783750af6054400b81430e760d84051864b03021eec1b6858908fa05d48648445088e006c0c4899d0676509c12990ef0fb6149c434875508da1c245ba945509e6193425683ed1852061649d8496830303bc48083610c961b7c3a4402b8a1e15ec0a88017005608cc0c2858e80572404077857b02a2005c14781430e760d8432586df23ea05743dd836d005614fc2c782b918ba149c3268c3903020e049a6827b22e900ae0a8801702ba0db448086a108d20dd42bd881d103e208441388690f92200c3c487790efa1d5ca13868d18ba2dac075852f10824eb414b802b027105760ae885518b9093685d86c8843b15ec100853f06ea087462e8421144908762bd82010a7e15545124201903e209c3c8877d25ee509c5064185904e1df4a138b2682bb03ac24d415182a206140ae8a7903d3)) (q (ReplayFast.packedGroup 6 0xeb425583a725ba12b622084ad238d0e9e39d83a7297a25cc24191b6874f1cec0ba83a6875b050439d83ad099214d425243ad91a620549fe83ad0d1e3fda2b8c00510950e261c182728133026419c436d8a0a3fda169c17905a6033c00280210e460c0c7e242d3816a05ec2b883830446046c9eb91c703c200143b382d3046f0db411b42d3800a0c046d08f5b1cbe0b4c03c836b056e0e243c691088ae305ec15c857d00f200143b383010eda397c770934501dd15562c7875b0b4114fe35381690b910bce05d83ec85d305640bc858f0eb6382c37241ad835a0a0e0b48768835b16e429f80051826039c03c8173050600147908695074a0e740d68007238e00ec71c41ad8702050c14185550e0e03f400c8013050e2cfc3f182f31cbe06b475682e904b2079c328455587020a0c71c8efd2446208c910825105f220f42aa428387461da213dc3550eb60c841d2837f135a0e8c41a890d04f60a0c4bf8945051a06dc424823c84f70d544d683a3106a1d6c428875b135a0e8c0b9835506421cec41a8b4f0ae205641d2827b04721e5c2de864d0b7218bc073826127f520d6196900284f70d5439d83a506fe2d3c4868339047a09ec0db88348ae30d5495585710f5520d60b9815906aa02bc41a8015119e0bbc1d787cb8b7a19343e585c690a30e941bf8d6b047a06dc99490db0ba6254c05748498472211e86182f8901309b4850476fa1f209ca2d6d3290b5904a640481290ede39fa421c70f108516be85990b4856316bc1588c309083078c8eb421d949a2cec10e8b48907b08ec47a823e839b223c43b81cd111120e67ea86a51fad1f4e1bf87d2906307ac0bd4827a38e4fb228ecfbb0a3a3bf2410c8f70086410a40fcf6d1e2e04bc724481d9fd63cd40978e6a85d7144c32e82eb24f120661b583750aa5205e048800c8d1f1c443794327864e094c345467581d21a3a2ddc6750b75205640a8fe508363f9a40ac40f08223fc2408c62707b618aa405c80b20021abc7fd480b8d4a1aa47fc476f9012101474146d7989e320436b86190edd2026094841b08063a02094c41f083a04a23b7c76f0fc10afe15f8281060d201e7d48fb1098e3ca2247c48f1fdd130626084c31e8d20162b385a884af095c2088d1e8b5f0ac40858aa88a9f17842d7425784ae104c1fd8e8084af39f4203900a8037006c00a407780ee31642a7909304ae382c61a42578a9e01dc62c816d155a201c650825704fe2012403c54f00ee1d7462c425780ee3164609854f0eba32840b793f9144101de2a7808d1442425c03b8c9b296e40f412b4077811a28842a7909700ee11f42a785130b0a351412bc7db1ef22caa03bc08d1442153c64b850b100e30d41b59063194205ac556858300ee095c609407786d6142c075833b284e1bac938849d111625dc3ef870d00f201dc3bc94930e71095e0468a210a9e05ac55685830b3a2f2c39d8141070e1f545958279170601e412b833d0b3223bc7708e62900f153c0468a211c16425a046c08d1942153c404858506d623b40d887db192e21a42898807155a202c94c852308421dd446a8c129017153c384871112be047461a408d9012153c94b808d192d20263f98c9a900f1fcc476887f193520160b78a208ff31c3ca4347efa0ae1fb63c887dd11d9040e23e848502051f8e17a941f00191f6693d8c5e89cb13944ae854c8f8305ac4f0449f81ce127c82642a98a260aa23dfc58306ee4ad40ad45bd8b7a05a43084547889215322a0cf3b1e1204ac73843339c7a3cdc0988ee480af42ac02b432186f60ccc1d28147028a4c240068067047a01a40328141028605cc6f58320865304340878a8c86431d742a085470b321d7c275872b21861efa012c32906660c8401286431b691efe6e28dc90982376a3b6c6410eda230c19347b39fba1d0a3d5c8710b1d1ace35986ad0d6a40923d2cf55039a393a0dcc37f0e3a06e2005c00b145d1e8600594208f3b002c48a478d8016254236cc00b0db10f0600583c08e2f002c38b477780163ada3b9c00b28b51dc60058c248edb002c5a8476b801629b23a4c00b14711cfe0058c908e33002c5d546fb8016281a37bc00b17d51bce0058c2c8dcb002c62546cb80162af2362c00b19111af60058aa08d73002c4e146b180162aaa355c00b15151a9e0058a7e8d47002c54a469b8016314234ac00b18d91a3e0058c168d1b002c60c468b80162fd2340c00b14bd19fe0058b6c8ca3002c5cc464d80162be2320c00b15cd18be0058ad88c23002c52545f980162c0a2f3c00b161d17360058b468b97002c50845c9801627ea2e3c00b167116f600589d68b73002c5a245b780162c72239c00b08e516860058cb28b1f002c658458d801628a22c5c00b194915f60058b328af7002c4f6455580162f8a2a9c00b1769153e0058c9e8a7f002c51b452f80162ad2293c00b1821143e0058c8a8a13002c63f44ff801631d224dc00b178511c60058b7886a70ddc2c1858110da1e7468c815b0e120d4a236c46d08e2126c0e58f3909863fb227bcd511c1a130c6ff44dd8a3212e2256d0fd07d210da24dcfa109863c9a238cff103963e8a236cf6d1dde3daa234ca1908ca2852233c76302de1d821dcc6430cda00940a8424187720902224c73d0e7e00521f7c0c71c610fb60058bd287af002c5c543b5876a29ec3738a80876b) (q (ReplayFast.packedGroup 6 0x142418782f3142a2b441c587dd03622ddc2c082e0861f1424149836b1a061f743c88f4f061d0a4e0d48c8281f306a46418897142a029c2848897142a0d0414980f9123a2bbc5fc826302d629d42c1883b02f903e62848897142a05ac45280f8852706a4641831308122a6c19d8509052631ea189c509061e0a561b585ea85270daca6987db10d20e1c2c189171a320c4c42f428f85a20772132d0b920e1023642e808c835314243ac81a883af1fcc0ee41a99902056e58b826506d6056c0d481d705e6285419f838f0fba1f243c887db10d205641c383cf206a0774052829483af06a40eb82f3142d075e0d48509061e2c5c132836b071e1f6c43487dd190606a40a18001070e15840eb828f03ba342c9d98c29177a1f54a238bfa851f1e4428485811a2231ea0d4c28f142a056c05383ad27aa1a8458b838704f209945ba8bbd00f20cf447781a90dad0a3e58b826506d60cfc1c787db0fba1e4454d83b10a120e1c1be415b851e2c5c132836b1ef201e43ed87e1207a21a43db846b1532160c9ea8293280e056c68c92b9177630a405a81070e121a0c83881a90c32077a147cb1704ca0dac284816b142a0cfc1c787ed051e1f6a1e7c33f00020dac284838715362dd467d92d718f6148c0a5875501ca1c241e7870f03b90f3e2c38143219211f4289895f088e427c1e7818883af0dac64181d716e90a562848a1500022a6c14a83b1a0ae31ea14ac1430b0a41a436f835f2192233c4bc86ef088e11145fd801503120a544af871d18510eb654d82f382d61422147c36b0292480417994a281f30a3c1e0836b06820e343ed90630ad20504000838703ba16141d68a9d01f2144c23e8886875b0e1c1be8c7a874f105c63e43899c1630a21bec58306ee40f443493a10eaa5354189c1070e12257c0ee430f82d62852179c4ff10d228541c385230ab631cc94c87090e1e1c440ee8c290b0a11f4289895f1a8a047454c42e1870e07741b5927b12da21d2005c00b0cea1722168c57f0ff106be18981ae84eb0b840358275235d0b361ea94f107a509d6166827523220b8403581a91f26183c306812905a21624274847d074614240b58c4f142a0dac0d88c7a85a3041c09080df09d215dc2c286bd0de643d43cf87cf0d1e0b42166c087211e46447584275a136464417081a9020e0b34179843f061e1b1413a86f2861f0b84a89918c85e70b8490542cda3220b841fc85a502510ad603f92ad010d09f641485e1003e129422283d4840315ac224801501e21294817417784d60d44a0686c30ba616b207bc0ef02f603dc0e5414f8b1214544e78f4b14a222ba09dc00506e21a349f2927a81ef03dc2c6813b29b607da09dc30f04fa0d14388837102760df407393f90062162c0bb8d4f0ea61d541f683a50d06148c0a7878f0f9a403a0bbc0e7068a21b443787910f921e24a2693ad0e7e080428440f7800a05dc35c86fb0b9203dc1bb863b04fa34646d885cb10de02ec3e7857b074a0b341bd87d703520d0c9e289e082ef1dcc00282f30d4e1aac1a28711074e00c435083890ed21c8c193817707461e3c7e2944d04c21ac415a8680874f0dc41a290650e5e216c19386a287130bcc35580050d4e0c3c365871104fa0d143b986a10ed20c9c3c787c7109a51343588201119a1af2193c71106e209f443487cd283a1f443a982cd0ed60e940f092c085e703bc9f480bb07da0bcc01886a10ed20e94002837b28b2149a179c00505e6216c434928685e7419429342e9869e2fa213dc27b26990b4e2be852703220f5a15bc06924cd0a4e2c182ba831f160c42f40f78e221bea029c2f30a5d00c62d085550b1e00c40c782930aea03dc53586df02ba0e443f087df0f061de40e5805301a601e40988b290bf107fe75f815f1e5503de0ae81cb02f2001415b858f06d6303c3ee87c9060603bc13e80f705a607fc2c5827d181e1f843c182e901a601ec18bd37309fd0ba62ba81410e76162423e85150a9a303c3f0878301a60ba443286df0bda24c2174c07301ca04c40958ecd1f1e0cca07bc36b181e1f843c187db0f9a0d8432586df01ee034c095871120910a4e2aa817a831f16842aa858f02f608dc2ba8a6b02f2063c14988f30fe90a4e0028326831f0a3c2ba8a6b01421dc47c087f4806316842aa82e90b1e02d4018867102f624c40c78005071205e41238671126215d405a831710320574a69833b04a61f6c3ee871910d209f438892990a560a4a1c4c247064e1a9c18bc7f503ce0e0c1b785e31155063e0c781cb800a149a0c7c17b0ce224c436f815d01de0dac60787db067609f433e818f0fea072a169c1dd0042169a0e5c31707d9014e07b80ee806316842aa817b05a605e42c786bf000a1d9c3638303006200843918f771ffe17140668e770066488c7d38053039640141d88de707f22c947f740318b1e1a5c00283030dbe1b1c0a08247016a1cec2c48571075a13d41d38521094612a40498389000e00cc051803107fe1a6c34785368713024c05a838910250e9e2c480050d2e1b1c1b085750282154c01f83a68aa7001428a91f509ea0d842ba81410e76154c0048033014610ec22584d68aa705041238553013a204c1c1876e8aa700149fe83030dbe02b4a568091245e0ce41c180ef0e2214dc39a8dd90cfe1a2c2a98a35109d0eb62c4858f0d2e1b1c1b085750282) (ReplayFast.packedGroup 6 0x1a8401e83c7014600ec21c88bf0a2e00c40028741060a1c0436c800b1e1900f605b86210d420e0c07c87ad023604540c491af00ea07b401e40f9816e02442c484b3090a13ac28b8515006200143a0830524be1c0436c8a00812f008c05b80910b121a840a1801d01021b6c28b851508ae11740188741000a0c1438086d91bae13644ba84b2812316241c1803324423d640b3403f8892513a011c03f004605b4183403f804602b400283028047462c01f8023017e057c0488119012e166407c409782be02fc1fc83832176429c4bd83dd058216bc72985ab0b3e182c196831f0eb2166404b86ff12be08cc1b9411987f204a485d85991029024601f83f90046001435080310e8202fc09d817501220464391802102cb034473b4119804602fc01f816502760fe400286a100621d040ba811902be175c991862882eb02fc1c1814307c242ec1ee82c10b5e1b2430581e3066a115422d84d7075104ee1fc8299025242ec0688a1c807f04ec1fc80230582182c0ba80bf217609bc18386a1030a16643ff8815007e0b2209dc26f060e0fe4043813a82eb09bc1fc8087004602fc1f8830702771b1c08cc2cf0919008e01186a1023205b40b4875b00621cac077858d29b604ea08cc02307f205d41ee8118830f1a840c2c0310e821d9208cc3f9010e0c1c08c4175804607741fc838304da021c18383f90a0601ec736851f0b0e05ac0b38161a24a24b4054402387060fe4011808704de0c1c12385890446050c0b08307020e03340ba8cdd07f218742888e6f1cda469426a91b7025105d63c58b0a82c301ec719413f82d605a400fc01f0ec904a69698e69080e3f8a08cc2970121038e0b680ac81c31aec11f402380460c1c182816d000902b60b480f6812f020ca6340919cbe101c7dc402387f2021c03d82971cbd007621f8129016d006e00f87410d4200c43198023003a006c04d83bc8037007c011801d007e1d04350803107020d840a180050e7644fc05694ad044602443dd8339003624c434b866912360ae418488270af9006e1b087410d4200c448686330bc2038c0708097036e062c0c381f10035038e8eb82e5012d03863a086a1116e00c204bc2b91a0e057204ac5050925007601f86330e821a84018838106c2050c002873b0226047417a8195012602443b3833905da04fc00e81610949007649886970d8200742be40678286153404b81668047007c3a086a1006204640038633277607ac4ab89bd09520f5418a89570dbe206417987ba803f1d04350803107020d842ba8143000a192c01192e523ea019c08c80a7012a03844b9801f0daa243417b82fd25660352070c66f28f5025608c8007002647d41c08361028614f422b84b302ce0254034805d121a1c0c20580818876095c05b406780461d0435080310102150c22380a3092e0bd403340818aea1cec040858912ea125a040c00506c2192c8fa92e50e821a8401891d706c2192c1c0857502861cec15e808102ce153487b848901c2029c19c82fd046a0352040c53b092e019e0a9924280471d043508031004604640898496804705d405183610c961bbc33787410d4200c40a1873b00ce1c7c922860b0102008c02e80e321ca02dc28f83fd02ca1292071c17502a6038a093c3fd016d038e2a1857508ae24fc25a4023828605941008543012e0314011800d0ae6038a040c3610c961bbc0ba871f0c164914051866f0e821a84018838102ce14f487280b70a3e049c0408128824f182c306808700e1019e0ba87bb0cde1d0435080310702001403381670a7a439405b83bb0a3e01ec093923b061239b2093c087024d019e1b0864b0dea028c377814300ce05940f4808f018a062c0c24201a1ca128c25280b707e202041fe41e98dea1bbc00d84450401019e03388b682eb0d8432587410d4200c40a1873b269a04742c4847d219205d40ad8445097a07a449d871d0486125a187c4d10a52133a179c57f0e1e141495842e187360e7419c42cf883e101c7f640f9903a100c2038e6c816f02dc07c8c4e83530dc4167415b823a4d34457893528a9005e282870f0afe005a07cc1a902da06a43ae80f902b62854170834501ce052a170c15b142a03e4170881b18050b8617082f302b6285413f81a90eba320a179c38905c30bcc55180f902b6206c50a40f983521d741878313062e2a6c170878f207a1e440d4815b142a105c1a980f917fd0c5e18782e10f22056c50a8313252e2a7407c8bfc86270c3c1708791180603e4551430f82da06a2179c75d03510b863cc88670352056c50a875d20ca320a149d42d286d06a6149815b142a1d6c28793f9078103e670580f882b706a40b781a902b60a4e2c782e1074a0a4a170c3a30351056e0d4815b000a0f042db82e104de029c238915303220964043908285c30b840d485b7093609440b486bd0176021c03c839f07dd0b862db808700f206a40b486bd093602ec0638e32852716dc043826727d906a605b8c4e82b702dc627816f062d03e644c8c28816f02dc07c815b1a3221d43be821116e9056e07c8a9b061e2dd205bc2e1153614243848293035203e45bd815b06d604f42c189a305e61f943a787db0fba2ef481e8869074e4a3c99d93a10eae161461480b5016e041c34185f320e20b1c4af90a718f613cc23a885685e703e45ba42e1852606a407c8b7b06d6))))) (q (q (q (ReplayFast.packedGroup 6 0x459c71c801f1cd200bc1388e6f01021ad42e191d11caa394c2f8839911fa20dc22987eb0f5239c41c58d4b01d60664724427181a2091c1fc8ab3003e4fbc1388771046e00140bc817b0706079ca04815520fe084c35b87aa84e310a4735808f0a2e16442ca81dd0f5a38f42638e770bfe4624392844b059d007e138801f016e1cfa138c08707f2007c047917b0b320c1c121c7ad02c9055e03b82671611007e00f80b1a1f208da00fc087048e159400f80cb04aa079c315800107f2029c05281710286161c02482c9003a020422b91b712ea09c201ec0a702e1007e04383f9007a01a400f8b4b012f023c010c021018500f600f8087007a197c33791b902ae020201ec307003e2d2c04383f9011e025c010858502e2028c01e8219291214cc06182430bfe18b4314403d8a261eb4a70401f848e021c00f8301014e19cc05287fb07f200f40b8858700f602c4735403d80d200f2058ccdb062e0c7418a8e6d1cde39a40589488803f091c04383f9003e3c641f082198b32007200fc247010e0c1c05383f9011e19cc35d93ef080218a430085ff02e2007c062806500f639547358e731cee38f410c82cb098e0af21e8c3d104d2098c52643fb8706161c9b243f9848e0c1c10043d187a22a5a1f8cb0b04ce318a1f7c9cd04a227921f2c75907810f761af897087a707b40f380a8873b0e741298ae484ab264c12a40cb8196098c133825916dd032e065826104d22b3a065c0cb16210f461338a40879f2fcc1318af487830f04134826316750f06633826716190ef619782b91cc104be1e08e47077a3d840988eeb1eb604bc7b3872d23e23d92097c3bd1ec20f04723812f1e2a47a47ad43cd82d600121e0c0330782488478a43c1877a3d840968eeb02a6471c32d8f5900a202e4002858514850efe0b680c6877b166400291ef1eb50b760a9926285370b7414d43bb86fa1f6a007c00f07763fac2638ff68777130c24743b9867e16ca021c12b0086059215ac2b502550ec603380c485430d9c15093a8875b0a8439b4385870a16ea1d5c01d095202021a5c34d069627821d3ca2520c628b213ec58504fa49e212ac3a703d2095456f43a783d22c421cecbb304a22c321ccc3f90c3d0e2e1fc83be87130fe4895437387f211ca05bc465016d0d9e28880b6866f11bc05b4335882602da199c411016d0cbe20e80b6864f140405b431f880e02da18ec405016d0c5e20180b6862b0fec05b4313883e02da182c41b016d0a8630e80b68533185c05b418585420a6208cc11903090bf613683b881ef03dc9ef42bd8bf60af2175c58505d505862b6816085e722e400242ed81ee0cda0c9c0f7296105fe0bf819285cb001c1d5417d934605f2167c449065d0af602d83e50365014600989e68083010402883cc84fb158c2c2895f08fa410c30584b5216a001c13e42b9881e02da15bc01d0102145c28983d08487019412141a98352148c2958747064e216a150c4c11e86131c80e42999e8240442629012828b05142b2854d0b0e436214bc98d142509be31f854c8177291405d8ae280f701ec05b4257822e4962126c3850e3643dc18684470cf1088e010817084173ce47f8812f1cdd081635988390d521abc7ed42038c1e01bc1cc4201852e0c7472f41ff9c6e033c71541f191ca509a0f4c26303d104a605b8309010e04a20f5ce93025a3a7a0f4c26704a22eda0f1d1f5089502ae06480ab09fa408a0c2cffb0d5a3ef20bacae925b505961998921025a04bc71c41618dde11fa0a7c811025504ee3078603010104ae1b38441016d046635a86a91f8103e688f854f07a903de2b3800481c70984133862e81c31d6c0e593f90b41024603c857c80eb079c33683b9017a0a82024c383216616bc1ee82c1251500fe1b48976807b489412640238e0211ec1198f0c80431a8407180210b0e0612010c03d0042117c3398023016e0e0c01f809102d652d40b092e30b6a059a01fc0e3004219bc8c0403d81c6008422f845908c219bc01180b70286162401e92dd0a2e1d9201ec66b007e03c2010c023016e007c01e909b009205a4137802100d22bf4a5a4049803e00f484d8023016e0e0c0c38587009201d40b380bf056e118c8a785990b6a0eaa03ac38302c201b43d69267101101260b58186807b008c05b801f07d2471c01e804900ea0246056818680eb0f9c2c481430aca145c3ff84ab088212cc1e2845709c6151a024c03d004602dc00f91d10b1210a4212853309da1b1c3d680e0807b008c05b801f07d2471c8e883e70b120e0c0ac81432a4a138410584e723ee46dc111814f08821b1c01e816d02d61d6418386bb20fe08f4102925b28de0124119866704c623c2024cfc301a239d201ec6a1006200143a086d928121d9443d878d0f950086933913107ed007e010826f007a01d401186a1009205ac00f40498e460c1c0ee838305de05840bd858702ce081423c925b0092150404884c71e2e1ddc79940919cd63cd40958f02809301247bb87771fd1008601e8075070600842c3816d02d60c1c177816102ce02d41028091012f1c8c0b284fd04ba210a048c1ff28723bf2010c03d00ea1a84002830500621d043918765004205a47e282ef02c901d605380f704da079c03a8023016e0e0c2c38167017e3d641368599003a080c35d907e80eb0e0c3d693d6807b025c01180b70122) (ReplayFast.packedGroup 6 0x71204cc09904dd02460b5801b800a02448a9816902d6007c00d827900cd006e09f801a8123029c00d406785a604ba00dc3cd02d61cfc1118243269a3d640b581690ed205a40b58223048602dc184801f01220954393811d0b120e040a0815d0aea006c34b80810256134c28a84d700ce078a0aec16902d6007c2d0855d0a4e08dc0ae425582d605a436387688123024472f424384aa05a412187ba84ab05ac0b4815c8487007c68342378722412c842422382d6088c3508169003e03bc293815d00621cfc1b288b2844705ac14140fb81f616320edd1790711073e19b80b700ed07362858c5c837b0afc18441ad835a0cd41998e6e835b39a41898fe683532cbc82b89d0833f16640954099813215320ccc70f11d1064638892c6830f1c3c45e4157867e0cf44f0415181d203ac4dc4145877a3f1c19a8e6281f7039c0e540df86ce0eb2060c4cb02f2030400283a50a4e163c1eb80050ece01d42be404980921bda060c17907da0e940f38931000a0f7205ec7110dd20d1c0d440b187461c0400581010db23c3204bc1cd1a7a2b2a047c74b0a6501d612d8074811b03843a44075832204ba02ec37f03ce36fa024ce0b0d4d010606f902680470dfc0f381da80430084011825916d5008e58580218042007ca33823704ba098c1b488e720c61f6c1be8ad48043032c11b802104ba098c0464021819608dc02480cb046e0964011401f8082098c010816b141a007c010804104c601743ac8c6480bb010413183f0803f4a5c00f404180822c2a024c75916250106010801f04ba01043f787c0808309a4010805d0286000c123816b00820a043ea836f00ea2d2444b89d8808300840b58269003e122c23d804112b22762020c16b0eb21fbc4ed84091395008611b805d0042000a00fc05d0006007c11b802190621da200fc01f04c601740018143048e008404b816b00820f0450780750ac21f541f183ce8083017404b81e70042161c00f8003048e0104024808f023a1a72047c00300ba023c0b5826303ba0c9c506849f17e1023e0a180010fa9010600f80790ac601740b580210e82000c28c80b1269a04744af808f017e02f418491cf0082030440f88f703aa22ec73740b18042025c00f80b103b901d61c083230e7a01d2058c247000601740b581e704c60e040a18a0d27f21414882937d17e21b7c321835714fa067a04bc01f04b2098c5b54021803e096413180210196008e3ac8b708043007c1318c6500ba079c00183810286091c39d83e50eb20dbc1af86070faa0a242928677128a246c0db90b302be41fc1758846803f007c011802116261d641f8408d8eb22b72010c01f004605ac046875913b60cfc010828e811b09a4011801f00ba091c06583c11692079c0b5860713b219ec1b5808c8047007c02e8003048e08dc2e385e70b9a079c13484430359007e3a0805d0006007c0ee809704d202c4010c25d00ba000c9a680bf023a16240b5802106120a34011851324f2257c160871b017a473c06088f7188604aa060c3cb078644e205ec5630cca410a011c1010045008602e8003269a02f40a1808f0782008456a408f823a06e49a680bd017e16242b1851324f2095c04782c0812f4d3405e80bf023a16242f38b0d02d6158c289927912be273438e93f905822bb412b808f872e0b2407d92ee803f01740a18003114a179c586808f0196007c58893f927562bb40ab87d5104a0002047c5e7011e05ac4e6408f848e000c02e8097159e1c3c3a08505263615844ea889b0c861e4c4348779011e1d4204bc5e70702050c0f3816b139a4fe404b8aec816308dc41881ac812f1f541ab91b500eb01d43fd405d8ee205ac02e825304c6272419f828f00ba098c3b88b4b04aa1d641298aeb000605ac4e48247012e256c1ce4097823a4d342c383810ac6144c93c895f08fa01a4305871b05221fec1d8405d80ba2c2a047d3710e6d01761288bb080430d5c7518150803f05ac4e682671425000e0108003238e0c1c00f402f819e00b6016802f098a131c76b402f8f623a8200fc00300ba007c04781dc803f161400f85170006471c521802e80070c1c001408f8e461c3c0678ed2805f0c1c0178002805b3b6476e84c31d49000e00180218162061c3d5400387f2023c016801f0a32000c01080c100d2030c0af8096818314640478439079644e40b5913300ca025a010c519078610e4034808f00420312001c3f9003e00b428c8563011e091c06581990786029421c83db025601a44d9800d0182120400194df028a4b8c8e6830c8333007c01685190331025e8bd8164808f054c0b2402d805a02c40de80d1005a007c7368223008e39a409583db039e0fe404b83c121b65392111c50b0739011e22b801f01a2011c7368cdd07f2023c0e7800d028a121c06f84851c7a07742628e77132a1ca20e7c0d11cda0fe400f806500d238f400e8e6b098607742c28ae90a0d06f601685990161011e05280a31696088c065402f803e00bc0678f59008e3b32016c02d09ea011c0ccc3f922ce090a023c0cf1eb2471c02f82dd03d500b6067801f005a00bc7ac8ecc805f10ac2188435019e3d6401991c71d923b2c7679223008e17bc35a85c31d76073c7018398805b034400f83f91cda459c71c802f085e108c8fe85dd1cde39ac7248e71005a07540de90c7093100be06883f9048e)) (q (ReplayFast.packedGroup 6 0x1604002413192be0012094d043000904162c280048207144c00240f98a320012075c517000903662b1800481af1d6400240c38b0e0012056c75f0009026e3ae800480d705b400240578b2e0012023c5930009010e2b38004805315940024023800a15942fe80568027035c14d803b102d001e002814102d6079c1ae80670046001c00991c7015a029c050819500520dfc14383390a8a0b540028d3519ba04c42cc8dca805300148d78301024a167c023813b07aa14641ec4013800a008c030806b00ce06d4180816b0b32030a003c0050046019c0b58007014e02849118013005206d403583010186145c1668128805300140098a1f235e167c30182b6802747440378a1e800f00140118013000e01bc03589050206144c38a4013832a004c06c80d71349008e002802300ce0c0c093804302d600a413680c30136000ca29409b800a05ac011812522ba09b4053804312aa428c06b925702060bec04d40c3a37e0592014c06700521d8a04dc00502d615a40a08071047e049487485850a99010e093800500ce010c011816b0602471c031809a8087001401180430b0a030c01a810324ee13aa061c0050b0a008c021802900ce0d740f3816b018609b410491c7041e018c521871509de26bc11893cf09de1c2418080f91826087477680eb194d03e6180880a818700140b585692076029c2c280230086079c0a0823f047643a4192832b134a153403189c0808700140b593b080530014011816b014e00a402180050b0a00cc04393b100fe145c031850714862ba431982b4808700140198067060605ac03f80630b32026a014c127000a00a401180670606029c0b58043013707740928723001d010e00287590ad2010c2d493cf0185010e00285850e7615a40a081050c661974a7084e5002242b2014c0050046019c18180a70eb21cec0b581f50ad20504021809b0c66467c21183c91e4651c4014858508fa15342f690e910162cd2014c30303ba049439181870052082c2f88fa681370014021802300ce0c0c0b581f5013617a42cf86010c160f9c0ee81250b3200a60b281a70416207c38785c51e7e39dc7d3810f0051026e00287590cc201960cf80048087001401180670606029c3ac804300ca18940d6406580860c0c30081ac808700141ae80a101f1008e002809b07420dfc0a081e70bbe029c3ac802301420654910806d00ca2424122820f129224c41d5804281871974319814e80870014319819e80470014033830901361d6417c8801004600cc2cc80428047001404d875900ce0c2417c8801014e0e840a081e706fe0d7448681950186021c411802300c6091410789310b2616649078a431361030e0028599008d026e002837f06ba079c0b5809b08ce118c13682fd030208ec1098f5901863c8c0348080824f16640024105887a049a077c889121e33b206fc219000902f64978004815b0014033816b237d019e0b7800480bb232447840538682063a018c1011275002e095808311bd0016002817b00160e9416980df00cd002e082817b0062002c0b983a5264202b402e83a300a615f202ec37906a201740f3819d0d26243430440ad82f600c4005837926420d440028105074a031c77d805d03ce1a4c486882322660a440c58069281a084c2f2808080a705ec1d283ed018e014c1288ebe8093390c067903b1d4900c60778005015a012408286a1006205ec70580bc815b02b40bd4105820a1da400580ac820b05cc08281788213471c100410580961d82071c12b0ba6053a060c069216d01d606680d11d21005e51e8a4f068e1ba400b4067a2a604ba025c1690eba1d6c0d582150182012c33d87aa80971d74002876702d20e943ad858f0292012c29f868100ea1842025c75d0eb6163c07180671eb205a43ae81ab042a03043a583a507463f0c0028767025e190c1bd8067016a1d6c2c7873b0282397c0828239046a508c17082e7053a012c03c81091b621a1485886870c5e193438587b9068607940bf4105825e173c7cb88f10c9a492c9f486850dc61a1c08241ab82d2031c033c75d0eb6163c002816903c608541d280c103561d9c1eb826100cd06ae87581ab15f9078e3ae875b02d203242c7879d00a6247a046c08d0ea9072e19782b91c96071c72b41c5a2da0e120aec32f062e0ae473c40fb8a160dac375849d0efe07c41db80730c2604aa070c3bb284d037e1eb82590af902c60858367026d0236437877901bd006e15c83051f91002e046800502ba05a42c6800b01621d841aa856d0e9a1b7c0e580fb068a07140ae858f0ec205a413d83a50746006c3d09376816305740b480e10b1902360ae81690b1a190c058875b011a03ec2cd40b1816205740b4858d001600143b0856d06aa1d2c2c780e30c860bbc057845f244e233c0a7909509ea072c07d81f7068a052c3c787950f2621a43de8789108a18bc3c0927a816300140ae81690b1a03ec070858f0a72083c0588293124902c6133857c803703ec320826700f23aac72f400b8016006c3b4400b82d2163400281cb068a002c0f180b1038b005c0fb40b1803605a4080800b038a02c20f1c01b000a1b640b481010016071410d851b07463c120e2c16904f61e8406483a31e15006e0e2801b0b1a001400587410db24d9a0e2c17b0eb605ec0b4808c82f705ec048817882bb02440bd413f9f2a) (q (ReplayFast.packedGroup 6 0x35c0568053156211f409d89bf096205b202ccc5d18ca4a5c50640419e6e3fc47f58ff300b21aa438b4019820a03ac00c842d09d213bc0358040803303ac082801909d213bc242806b1736080200cc18701d6041400c84ed00ce059401d8218803301ac1f484250032036485192ee803301ac1f48025015a4264300809b03c6019c851915d0242429400c80a913660b84103899700ba4ffc11941e380d6019c4da41df8206082a0e7c043013616a413c41cb9526382c61040bb846e02ec2858732835b03ac84d40f181e2072a0b9c32f04460c142628e4082df11240a340f387221f7c3c487dd20821f6c434836b0e820e9c081847d01e6148c32c87550e1206b2079d05f10561b7c1b3807b0a5a05ca05bc0990142035c0798a19145a02dc3f289e0816f028404c80d701e605bc5168341143215741b581cf130227e405b9035144d073e050809901ae03cc0b78387003d05be5168a19111a26fc0be813f84c62742079c09901ae2cb42b0855f192902de04980b70142026406b864306d604fc0d880f2827f026405680d701420dac32180f3003e04fa079ca1907ea28b205bc09306d6026406b80a1016e03cc0b78469143228b44f48a2501d615741a0825308fa0e3ca4287db0fc21f7c36f88690f061edc3c4817313a2039403c884501a61cc439681df043e1d4a0b7c36b027e094c44b8bd6827f0cfc900838f191a080c64a40f38706079c136935d10c24d3490940b78916024c1b5809901ae02840d883a68127026405680d70142283405b8a930186050c6298c6527f24a5c9f9869f26f24df45f88c5d0f322dac43687870f6a190c43390470dbe024c123826d17622c2c1ba80790fb20e4c09480b501ca4d3442287f11841024e06c87fb019a11f4094816f0a9a03cc0498861001903360ee87d91a164f441b18c2120a22ec205bc0990d4202dc6298897192902de1bb80b710ba319205bc55f06ee160c09e834d27e61ebc9be93790f1e1e6432384510ca621b40c188670f861d5c3aa90470d9a15e2050c1cf0132033403380d70b0604f40828e0b03c6314c6328c21016e15740758071039a317437380a11a8a195c23a8451105a155a050c099019a019c06b81e318ca073c6298e0b184202dc0388c5d0dce0734075855d02b2050442d90f128961d0c5b58bf108a600ac06389851db63b5405094bc80e303ac0ac8105028211f40bd885b21e2512c5b58bf10056287c063813f07d2047c521807083c7073c04c80cd00ce035c7058583028216740f18c9518822f5c0fa8ca9000a05ec60a87db005608445c741f5816e03ac7058c410b0616745eb837f06ee04f403381050282142c07d8c1506b200ac1408b8f00422cdc19e8d03053e01e442f948720da1f6c3ee80b5007e041c38486831a8a4e14401907101ca13bc23a85450aae37c424a84270941078e0e7806706ee04f41a088e720c61f6c81e818302f64cec64680cf02f9073e04c80cd00ce035c048816d95262a9455c836b06821574831838d15621f748209085273a29e436f816c819b019c3dd80cd259a024454940cd8f76026406694b70f4621cc94d40cd8f76229406b80911571026606682171456026465692cd01222ada04cc0cd03c6085c515804b03ea0d840a081cf00ee010c39d810501d6024455b813d0b06382c2ce8c3f17aa0dfc12b8ca70c66142c07d8c1305021f5412180cb04f202647bc8fc708ea1f7422792ca84af012c00284bb1825085e06681e300ee157c04d8b2d03e9033623581e3019a2a9403581f504d2073c1b58d0703ba03ac0488217067e24cc646847d04ae30bc0c8852308421dd460280e50df205ca12bc1430086030c39d847d0a9a0cfc1b5934d035a50fc3848637290e4e4c2918421180903360f182551432012c0fa82690b064f5415d8bc5185e160c1b4826907220a7c3ed87e1016a033481e88690f6e4e8494c8757020e1c2434186a920e24954121425582920564127c09b02e1085e2358a1883c7093c23581e304ae093c65a8ab714560d3467b878f207a085c20b872a842f32d40f18a2b04ae2adc0b4821683c7095c1278255196a2adc2ae806703ea0d041b482590e56234447381e318261f74471816c84b3095c12a8ab700ce07d420c8cb484af024412a806b03ea093c515938f0f221f747bc824284ab11ac1274217849e11ac10b424f80ee24a40fa806b192a2a9412780671431093e78f8b7d27aa50045e24243964611ac59a423b8186059a11cc47701d205342ad85f682170ca4622810b158508de4818ab080fb031c1a8837b064209ac0f38dbf00fa1b0ca06407d83ce09ac1bd807d0d8629f2119c101017611ec1198e9684632fdc0b84223860a0cbc745421d86fe20f210dc3090ba20c1a10cc47d2955084e5a08c6b049e2f7a070c0e106663f1a107c83f1e45082e08280d914b905760ae820b1cf60c5473f420b863e0cd480441cb802a062c1564145828a072c726420382761f720a3c029028e41aa0facc5308d6318a0f8cb4b001507965748f9283c711ac6318cb520c6329a070c01b1f9900160708004835b0aa400241ab926e00120d3c8050009067e1fd8004833b5384002418f8e2a00120c3c3bf00090606101800482ff09f4002417b86fa00120bcd25d000905ce25b800482df2084002416d91fe00120b5c4dd000905a61a980048277) (ReplayFast.packedGroup 6 0x471c030823f010e188c01140718316008a037c1e90129013e8e584ee808b08fc1bf823d065a07b483386ec804f011c1884021800a1d8a009c67b0ec5000693b8001004202240378071008a013c139812702560f0c1e2845708be062c0788d1d0c16183c1f580d728e2009c37e830706120dfc10d8013037a51bc1ac84790489013e0938021011201bc038800102560f1422f86c903163e540f8402180020114038806f0112022c13c802101d6426c46b4021800201bc02280710112022c0958457078a12ac13c8093005200840c0909b0c1e3e5445384af009e25d4259809d02e1008613c802111bd022e213842b25a9022693b806f008a0eba037c00107e61804212806f002a174c0bc806b07460e940608200802b00a400a406f800210943008071008a00a40378015802a40bc32f862680df10a421283f30baa174c31181ab02f201bc13c805d01124b8ca5a815302aa06f2044c4290baa174c31181ab084a05e403783f304f2017422383e901120c1c006893b0ec6054c0d18100811300ec05180cb04f201742508171023a0c1a037c44707e6426c03791d10cc6022401d80cb04f2022a044c00d12760a1c3b1815301ee0402038c045000200a403880890c0215bc0bc902f0a96152400a8623034e03340378f95243605dc3b140cd87e60334070c3a3074a0172066c1a70c461d8a044d27700e20192013c0ef004e220c0e48d9480e300a400080a5013e068421183c5084a115c02780452136295428281f6809f04147c983e908922c52022c0010052013c07083c70106115c04f8045020a0fa458a404581c2020c1038001019a01c479182a5078e0f14044804f022201148f68121014e03ea090c0ad15fa0322088c09f014e0fac8de85c1072a03ee118830681e7011c0a340e18002033407083eb024e3c9409540e18002033409384ac819b00a430084250bb200546a5902e80e3236c0938001025602241e28f731ca5011600a889d0349000609380450002021c09540458c0218a42ec800123520fcc8538127028900068d6804529d2049c0d090a70002295406681a1214e3534082807101c213848db40e194aa0414111916b12c21cb40e84071820a138c8db40458342429c46b90a70342394c0229029237624e4093812900e203368fd8f1102e607da038ce5900e23f3205bc8df1a261ad43d240a1822213da049c0931c9204bc0ec8f6e8127024c73781d51cbd024e0e99404811b10e40ae407580ea07fa045c4a104ea514a038c3050626398a00dc01b01c10166244814680af168c94e402b94561a244f4400581ae02b43508127008e00140158143012207dc02b894318ca283402c870f0a0a4fe45f8809326f2136c436880d00021d449e88d0b019a2ec46108b6b054e4c6c93786490caa1b7c37087c50fce17d42598107061d015e00280ad01ae00ac0fb809105a21fcc1a08a2c805707740158053a59a2a4a015d2cd05a20d0455c4005824e02b4038802b00a6015c0b8814106ce01ec1b5808b06820012045c001071a25dc3ef80e50f123e2c0bf4057816e01c2029c071016e049c0488057005601c402380d7015a0dac0a1847d0002056c0ef836700a628b403d885d067e25dc7368c9501ca0c0c0a3817f0a1a0622029c36706d611f41a0838d0fba1f7c09d877914062ca403d86df031a25da015c071005602dc05680d7024e02441b583a7036232a49fc856100f61e9c42e8c0d170e32343488087073a0a84597402b80e202dc0568171028201c409380d700a632a455c807b01f6382c2c1859d182a31045eb802b010e2cdc01082a080a701c41a08127015a0dac8318ab11c16160c0298c39290e041c045870909de0c248f9408b82820d64140834100020dac831838d15621f6c2c18053134640f4434906d290e041c5e7933b0d061c2412480b504c901c606b80ad011602b406b8c65008e049c23e80710286024450693f902762fc43c3809309be14341b3800100f6051c0c4852d02fd01c60568a930b060ddc0508071015a023458540a1808e049c384916b020e01c41b3807b0f7d01c605680d718ca05a45068e0b184211f409380710962314a045c1cd18ba01640488a931c163084056812701222a4c1bb85830282035c63286e70ab2250c02386a125621c2c386808b109a216c39c8d8727ea4a8c5f885bf16d600ac4c2924b0142113412f408b9526160c1bb92b10e1a1c2c4a1903d10d2195c99d9199257218c404587c5058e194c58586150f6502de023812701ae02b405b836b01e632a428581b101f60e9c60a814101220d6455c8e0b0b0631042ce828117ae0dfc0158b3700422e3c03c8f79067a25dc3df87db290e03940838d45270a1c240dd81b90ba215148e381c3094103ce06b80b706d6049c23e8005145a217464a882f01ca0ee2002c47d008e049c06b80ad0282024455c8e0b0b0635140028c410b3a1f6c60a8bd7072200ac01040b7816e0484048834106d60e343ee813d027602b400f80f2827b0484048834106d60e343ee879101ae20cc1d3412186820dac1c687db10d2418c02381270242041c0b6813d1a8a34640c1847d090a1c2444b84ef144a0fa4597826302fa125c646416d86d6418c090810706820e343ee90410fb621a4023812701ae02b4558813b22d626fc38492990a4620ac0b6412186820dac1c687dd024e)))) (q (q (ReplayFast.packedGroup 6 0x122017c047005d05ce023894c802b001400a416f800a073a009c0050025002e002800a82170014085416d800a06620b3c005052d013e002804e80570014015415d808e065a0adc0470a0d0556002863c829f011c2594147800a228a0a2c047236d04f60238d448277011c276412f800a41ea096c005189904a60028c66824700145c94121800a28c208cc0051971044e0028ac882230014609410d808e1532082c0051389032600280c880ef001403b400782821f540034099800a026200cc8bf02a6006207dc59f0baa43f207bc0a5013e00340c4938881eb1cec834835f0faa079c48692e528861c0c0d390fc81af0d6c140873b03721f545ee80d705d903c6075811f271103be07c84da81c71cec44240e1808e231a06fc3810475035e06b81c481a30dc40c840cd820605fa065c00501c5031e27d8238818700140a740c1800a05da05dc0eb03c902e600293ce816f00141e840af8206056a056c0eb02e902ae00286608153001493440a181f220ba04bc005239502560028ab6805300a48174093800a189a045c7bb144d02260028b04810700145a44081800a276203ec005162101e60028b3a80df0014653406d800a2e3202fc005187d01760028bd480b700145154059800a32d202bc103033901560028276809f1c8c0554049a2c63ba2022c1f70e46011404d8067021e04344dd8a8f252e4fe45588a71226a0124056810a80934eac1588001147d01161d28723024a3cc406880488083341c0ee403d83ba1c8c25f836c805f036423e89a880473f44780812d1e5d00769a6806b01d600ba00cc0af296a03ac082800f109611f405e82ab06620f9c0b74015820601ec1b3829903be18ac7414013867e0102008c00518c5003e01d94c30151002e00080570b46002c0078011007a020a008c081035a053a007c00f0016000402b809306120c1c171801300221d8c0da91350e7a16c42d586f105da07141ad9433213607ec36d800c8023004c000805701261cf42d885ab038200443b181f305da0d6c6b982da80270054000400f8016000402b827704f208ac113820900260d5c8da80a5228e354c0da83068017000402b873d001609dc13c820903ce3534a38817106ba1492005c1270002015c72983070b4600740a780190016020c0078e59016e1c6c16f8505056620f410940198002015c7298309002b16c42d587630cf60bb2007c0010b46053c1e38057003a394c18385ab0016020c72c9307016e141400191ed07ee084c03687d2800700a4082824c8003000400a8127001e001402780bd011a00742eb83c7159a189c99480030046265400c8097060e01540418e4d00b2011406384150a1608da02cc30701860e0410d82f50226047402c4055860e00a401e838117ee1b7410d404f802a049c000801d005b00143154019861235f402e400f80d602b400c8055002a049c000808d078e00b404685d72396013c1d1800e809f02342eb9329024a0ecc24880e08033015400a8127000202341e3802d0bae013c03583a3074a472c566932900ba020c03e90eb1332006202ac02d015a18aa016c0150002037a011c003060e0c24996827704f2079c1bf82810bbe1d8a009c00702e1000e03c8003058600540008e6b004639cc0098e5f0d5a098c63140239cd6008c0168863040100b6729923900b9008e13b822f042a008c72a85fb03b606ca001c0150002000c0938acc80070054000800300f239aa001c003002a01e4009c27904ee113473985f500460e243fb87fd06e61a940098e708047016c02a8e55045a38ca001c00327da00560938005002a030c0438023242248c40b3838106362cfc0358091000209dc0f4802d086e0f0c891802f860e1472016c02d0baa174c4a98762805b013c8e5805e802b001400a8087004600040178127086e266c1e1802d167e488c091848900de05c4064804703ee0e941d18205014234cc188406f8282019c13b81e90192081402382f1062101061a68c6e805b005459f81230046228c01780870002049c4cd9223242210dc1e183b700de010413b839f01361cac016846d041e1c8a037c1e904a22f7c5ed850500ce08e44f740419d863a7476085510216130c791883f03b900be0438023002a00bc21a85312396000402083a300bf09dc03781f68083005401784350a62472c000800f801e07da017c435004600542cf85d929ba3d648e380b900be07dc38f80010a0a201c00781c7074602242494015800200bc1ef8041010e005404585d30a6648c40c7408ba462013a00ac6210c460052020d157005f00bc0758086805f008c000844d010e10dc4cd802f07860e8c0568067074a032462492112442046402088a303d500be00084370786266c0118f5902e2488c053808304e62d2c05d85508047008c1d2802f02e2029c03840898d8e00f413c4071800a09e2017cf59033d008e011807100720004043922300fe208c21883c5047e017c0c5808b03ba00bc0448094811708fc1e2818b000213bc41e837f20ed00be11f81dd005e022610e936e804701c401c800100460dec0448087244601fc4118431078a02b457e805f034a20f427780b903aa061446c408986f601c401c8001010e488c03f8823086202b402f883d09de02540fb4071810e00040118127086d008e1ef802300e23d6411f80f50c060dfc12040239eb2) (ReplayFast.packedGroup 6 0x4450181630039002600494ab01e50076080835b24c6049c39d80c5003a07bc2e08193078e00d4065401d86ca049c0f082350452079c4f0815704ba340c06887dd0fbe14ac18c8789144a142c09a82c51f3100461c080e3023a4d3406b9204801b000c008801d01222ac400f850b1a0e1eec01481530122007c49d809d0146003407887090e3a14dc36f815c8053000c19b8094803b0044048801d003f000c053946a803b000c0488a87000600441c887df0ef20244558850b0e221cdc04a86191489004604880031525001e00e8006801f03e41e180a1011e12e2003c00700e6003c0ee850500222fc41a280e702721e1c3c8814a802300a404c8007001e0774282802100220524470801f009200cc0c9864318ba156c0a6878f10d22dac3ec8047035d00ce0a48021001e001c04c802911c20774282801f006501260a48021001e07742828029000e0264470801f20d200ce62e86df12de053200fc0f9078601744bc86f901c616d40b5879b01c2013a00ec00f03ad001e00781dd003a0b44003401d867e001e003809900ca00a400781dd076e0f0c0638c5c800f00a400781dd0a0a008404c801d01f202f4300819b000e037200ec14902e2026400781dd0fe6317400781dd009a0084008857f277a2fc461081a30702038c0f0801d020e037c05a8225176208d404b85d0803b1c3c2bf84cd0d9e203c18592c88037000c00f80b6801f026400d80a9001e3d6401980210052003c0188149049e006c0708b4b18920072019c021001e0524127811b238d00c6075802e801f00a40108149049e03ac00d8011003200cc023800f02be047401880dc801f00440238149001e1282023c26904c22daa019c01b015100c628581cd18720cfc596852301a100a619b80108037004419b80210cf641a41af873b00220524075824f265a002c009801b0a6600a40bc809f014a0624186818f015a1b441f482ed0e4200c44b4401ba65a0f1c219809f028a0624242814f01920154102401386be002c127873b00260f1c0a294ab078a0f1c075809f028a062424284830176059407b824b0e41004e12780eb0cf641a439d8029011a0f6c095809f014a0fa402482ed034e0034080828b0e05002e075800a8023014c009801b002201bc82b850b01d21e644228867198a020a009c01b002600443c387890f221f7c10688ed0251006e008804700b204a42ad801b0f0e1e4458d8dab00ee044483486f10065006e02c8011025203a4285801a80b3016414a811080b3011c00887ef06d6217403b90690de20162023c01100a60cfc02381110fde048c38285230abe1fcca43807702321c244488059800201e2023c04701da048a029c0110252142c074814d0f261e2400d404784ba23ea008c04702220a54008404780b205240b8804700220084071805300bb1be40c9863901f225e43f383d301a901660088053008e004419f83c300b24e943ee87df0f221e243bc805d03ee0b64010405da6961c4c07286df02d5016602380ef00b20044096891103ad016602380f9002204449fc80590786017409681610002022202ec3650bd5016600880538c6a01da023c011067e0d9c03d814902e20a3c01fc1df020602bc1838e6c8067000403e401b908a01f200ad1330401002e1e188cf005e030a003c16f0125000e02c80070006019c02d4003800e002c001805900ce0d2c00a8a251f9e274200ac00300b2002c003806713c2193c1a58741259a006c395885b002a43c43a288c11431006e434903d259a4e8468c872b020e1c24098400b801605640b880590016016c00d93d513d1006e13580590016016c7058a0316422744060861904ce0212005c067000f000c3a08020800705d4001809b00b2001c966808a800f1cec30d800b000e01b45b582690c8a382c2c1829f0fb62d9405a903d10d205ec9d0929925722e1c08387090d060cdc285907101d606dc0238ad301564aa2003c73b000e006c0ac85830396191419b87db01d640f4434813d27424a642428195020e1c249c4401b9c16017a005c61b02b2160c0058011028e07e402e400b9c16160c9ea8bb1174a19143ed886925321c2419b80f101d604f424284970131000e08481750016000c02c801b005b0cdc02d401b8016000c03d83670e7605640a08033067a097410887db0fc21f7c01f87830f12039409b80b1020e049c01680cd066e034c264814700be026400d800505fd00ce0058003066e0042005c05902b2022c3bd8052800703ac02c815902ee28340a0809903962c2c000800b0066000a0bbc159049e03ac04c82110fb621a481e8583027a4e8494c8485124d05d6010810980b2026c0338a2c80b305d402c80f9021209540be8b8f06924b34395847d027a1e3c0a589870131016612a817d00b205dc0ba417d82ea241c08493f902fa01b40888f4f0d3e1e4c03b878901de01ec058827f00bd05f6084825502ea3c7c9d58b7d01de05de00a92cd0e5505d6084825502ea05dc67d87930f321e24433909d01d2142c4228b3682ef4a5c5c7417580de2e1c78f8ca882d30e8c1d44109920e026c0848059259a4a5c0ba81f68213026c1d183a5073605a404d81591c1650049e28c41036a13e4431810882d34f545eb92cd252e2f440b48bce82eb05a4037416787de09a40b3404989c603cc0c4404780aa001c0384005800a)) (q (ReplayFast.packedGroup 5 0x21c075802f0022003c002800d2122178c17481fc801f004c04380eb000a00bc00740138022004c00688408027001400887230da2001ca958531107d004600380110a62004c00280070022002c278800e8027001400380110016004c278808701f20de41d1809b05ee50ec1e480fa8027001c2984011810e03ac0178007000a0044025824e8023000c00880071562142c04380eb000a004c277813b085a1b4c37e8067074a04bc2ed82a30011004e00393b08023021c00280f1001a1c04a3484f11126045c00880672686009449e82e880230e94002400f81361c02006c09b0009002e02280030e1e0882004c003000e041494b8112800f01ac002c0990012050c002800b01220084003803100260062003c00d00160014010800f01ca03e400480910786001c0ee8505004e04e409a934b00e6041c50180bd07b647b406f400d800a002c1e180f90042058400080090122001c4e6400b801202440028367001201ec005803f03ba001c09f8d06801700240488007141900260018a9302e200140048269004201041b0800b066d00260018007020a050400280d900420024088833b001a0d9c03d836b05a225dc3dd80e5020611f429a8172801b000c00280210012044419d8007020a0d8416887bb0017002c04c40098006001c082800505e612ec34c80f903ba0494391816d02161fa2002c021013200340038a0d001a001c016800d001200142418001002219143ee879103510046006800701010016996800d0e76010c003810d000a3de43228080800b0034003805b00120014093800d02e2001c1b58a2500221c24388830d023a280a008c7df0ef21f6c43487530d524472004c1dd0012008c3ed400983ba049c996800d02e2001c3228391024200249de8a02800b049c996800d02e200140ee85050022498c080801b003a007c0398139004f1e14011c8692535007e39d8043021a111400392e3004e0bb40c98995055e3b7c01e401d81b652ac9a182e48037498c05989f7006a4b8a008c00503ba1414093800d02e20044083815f026a3a543c480cf12f9004600281dd0a0a049c996800d02e2001c773810f1406341c004c38102ce097407a89e0800b049c00681710012004400280e1017e471c0068127265a001c00989e104ba01c425040058e76001c0b380c90056008c0028f0a80234cb40b88007020e04740af8a03002201cc09987890fbe006c816401180ea004c0384009824e4cb40068171000e04040d18009002204544fb9343018500460038127001a05c4996926302020044501836501c2059c01583910fb621a401d800d295604ec384875280131cec00492630202) (q (ReplayFast.packedGroup 4 0xe941d18007000200340058009040225540348056801300141d283a3000e0022006c005074a0e8c003809b00220034282872b0012047c1f48056801b00141cd83a50746049c00680070002003a008c00507360e941d18127001a001c0008367001f03749fb9132801b001c002806707460e94028800980020052001c06700090006002800d010e001c59f800101f200bc2988003001200d403380fc8013021c000800d000a019c0b583c3037d000e0058011107e01842534001967e00140068087000e196c0008003081a002c81380eb09de10b40b440038cb6049c00740018006001c5588005001a026c32d806700120004009915700320ed400b861904ce3ff490c8fd8802f000c002800700ce026c000801903ee11ec00b40198cb600040068005081a1c8a009c00d000a001c0078011881a002a007c003000a019c0038ab10a16003404d800e8003000c002865b00ce001c558850b001a026c04380eb0002003e1da81511e1d000659f8007000a196c006840d204e0d3c0438001007200dc14280ad0e41000600180b9000e001404d8b3f204e021c0758067156201fc031818f02b6120c302800f000226dc94b8a4e801f000c0038ab10a16001404d8067001205541d282a2801b021c002801301d62cfc017800d006a019c07f400d8026) (ReplayFast.packedGroup 1 0x50746000c0008005074a049c0b2820100d60b5a001c003000e498c0044007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34097 : (runProg 6 (evenMask 217) (s34097,get4 s34097 0) p34097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h39 h40 h60 h63 h64 h70 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34097 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R Z7723 u28 28),(R u1 Z3 1)⟩,⟨(R Z1121 u6 6),Z5129,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1822,Z5612,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6584,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4132,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5245,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R (R Z5764 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,Z6850,Z2785,Z2785⟩⟩,⟨⟨(R Z508 u76 76),Z4364,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5357 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u60 Z2250 60),Z6108,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2995 u124 124),Z7234,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4608,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5475,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z6396,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3393,Z7533,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7825,(R u65 Z32 65)⟩,⟨Z1169,Z5161,Z1169,Z1169⟩,⟨Z1838,(R (R Z5655 u39 39) u103 103),Z1838,Z1838⟩,⟨Z2660,Z6680,Z2660,Z2660⟩⟩,⟨⟨(R u70 Z290 70),Z4198,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1342,Z5272,Z1342,Z1342⟩,⟨Z2164,Z5812,Z2164,Z2164⟩,⟨Z2840,Z7059,Z2840,Z2840⟩⟩,⟨⟨(R Z559 u76 76),Z4442,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5380 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6154,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7316,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4643 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u128 Z1650 128),Z5515,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2507 113),(R Z6449 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R Z7579 u28 28),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1198,(R Z5197 u84 84),Z1198,Z1198⟩,⟨(R Z1870 u104 104),(R (R Z5685 u39 39) u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,Z6773,Z2731,Z2731⟩⟩,⟨⟨(R Z347 u72 72),Z4238,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨Z2197,Z5855,Z2197,Z2197⟩,⟨(R u128 Z2877 128),Z7109,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4519,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5404 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z6224,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7364,Z3158,Z3158⟩⟩,⟨⟨(R Z985 u84 84),Z5067,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1737,Z5545,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6488,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,(R Z7639 u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1217 8),Z5220,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u70 Z1970 70),(R (R Z5727 u39 39) u103 103),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2764,Z6819,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z452 65),(R Z4300 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5330 u84 84),Z1394,Z1394⟩,⟨Z2229,Z5992,Z2229,Z2229⟩,⟨(R u60 Z2947 60),Z7174,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4558 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1536 93),Z5441,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),Z6356,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),Z7505,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z1042,(R (R Z5094 u39 39) u103 103),Z1042,Z1042⟩,⟨(R Z1788 u39 39),Z5575,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,Z7683,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7734,(R u65 Z20 65)⟩,⟨(R u70 Z1133 70),Z5136,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1826,Z5621,Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z6596,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4146,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),Z5252,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5774,Z2133,Z2133⟩,⟨(R u63 Z2796 63),Z6871,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4390 u39 39) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5364 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u12 Z2255 12),Z6120,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2999,(R Z7243 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4623 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5482 u39 39) u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2421 109),(R Z6408 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,Z7546,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,Z7844,(R u1 Z38 1)⟩,⟨Z1177,(R (R Z5167 u39 39) u103 103),Z1177,Z1177⟩,⟨Z1852,(R (R Z5664 u39 39) u103 103),Z1852,Z1852⟩,⟨(R (R Z2678 u84 84) u124 124),Z6704,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z4210,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1346,Z5279,Z1346,Z1346⟩,⟨Z2176,(R (R Z5821 u39 39) u103 103),Z2176,Z2176⟩,⟨(R u40 Z2846 40),Z7083,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z563 u76 76),Z4454,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5385 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z6164,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3051 u127 127),Z7325,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z936,Z4666,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5526,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6456,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7598,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1202,(R Z5202 u84 84),Z1202,Z1202⟩,⟨(R u109 Z1917 109),Z5698,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2743,(R Z6795 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4254 u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1378,Z5308,Z1378,Z1378⟩,⟨Z2210,Z5962,Z2210,Z2210⟩,⟨(R Z2889 u104 104),(R Z7118 u28 28),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z671,(R (R Z4524 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5413 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6248,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7390,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z992,(R Z5074 u84 84),Z992,Z992⟩,⟨Z1752,Z5554,Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R Z6506 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,Z7646,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),(R (R Z5227 u39 39) u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5736,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2771,(R Z6829 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z472 12),Z4319,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1401,(R Z5336 u84 84),Z1401,Z1401⟩,⟨Z2236,Z6004,Z2236,Z2236⟩,⟨(R u60 Z2959 60),Z7202,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z806 80),Z4567,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1556 29),Z5455,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6364,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R Z7512 u28 28),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R (R Z5590 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2575,Z6544,Z2575,Z2575⟩,⟨Z3632,(R Z7695 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7776,(R u65 Z24 65)⟩,⟨(R u70 Z1140 70),Z5143,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u40 Z1830 40),(R (R Z5627 u39 39) u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2626,Z6640,Z2626,Z2626⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4159 u39 39) u103 103),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1327,Z5259,Z1327,Z1327⟩,⟨Z2151,(R (R Z5791 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2817,Z7041,Z2817,Z2817⟩⟩,⟨⟨Z531,Z4402,Z531,Z531⟩,⟨(R u29 Z1473 29),(R Z5369 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6130,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7285,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z894,(R (R Z4628 u39 39) u103 103),Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5489,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2468 80),Z6424,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3452,Z7554,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,Z5174,Z1183,Z1183⟩,⟨Z1859,Z5674,Z1859,Z1859⟩,⟨(R u49 Z2693 49),Z6736,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u70 Z298 70),Z4219,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨Z1350,(R (R Z5285 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2182,(R (R Z5828 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2853,Z7088,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z580 12),Z4478,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1495 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6188,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3066 60),Z7341,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z960,Z4702,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5534 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6470,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,Z7616,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1207 8),Z5208,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 Z1927 40),Z5712,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2750,Z6803,Z2750,Z2750⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z4276 u84 84),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R Z1384 u28 28),(R Z5317 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2214,Z5976,Z2214,Z2214⟩,⟨(R u113 Z2921 113),(R Z7124 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4536,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u93 Z1528 93),Z5426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6272,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7492,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z999,(R (R (R Z5080 u39 39) u84 84) u103 103),Z999,Z999⟩,⟨Z1759,(R (R Z5560 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R Z6514 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,Z7669,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨Z1242,Z5235,Z1242,Z1242⟩,⟨(R u40 (R u8 Z2050 8) 40),(R (R Z5753 u39 39) u103 103),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2775,(R Z6834 u28 28),Z2775,Z2775⟩⟩,⟨⟨Z492,Z4334,Z492,Z492⟩,⟨Z1406,(R Z5343 u84 84),Z1406,Z1406⟩,⟨Z2240,Z6012,Z2240,Z2240⟩,⟨Z2979,Z7206,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4591 u39 39) u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5462,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2363 109),Z6376,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,(R Z7517 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1088 93),Z5113,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1813 u103 103),(R (R Z5600 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6554,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3641,(R Z7712 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,Z7819,(R u65 Z28 65)⟩,⟨Z1155,(R (R Z5157 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨(R u60 Z2646 60),Z6660,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1335,Z5268,Z1335,Z1335⟩,⟨Z2158,Z5800,Z2158,Z2158⟩,⟨(R Z2836 u103 103),Z7054,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z555,Z4414,Z555,Z555⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5375 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2279,Z6146,Z2279,Z2279⟩,⟨(R u63 Z3018 63),Z7310,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z907,(R (R Z4634 u39 39) u103 103),Z907,Z907⟩,⟨(R u80 Z1640 80),Z5499,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6434,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3458,Z7571,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,Z5185,Z1193,Z1193⟩,⟨(R Z1866 u104 104),(R (R Z5680 u39 39) u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6753 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4231,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1355,(R (R Z5290 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2186,Z5839,Z2186,Z2186⟩,⟨(R u128 Z2868 128),Z7095,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4494,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1499 93),(R Z5398 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6200,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7347 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z981,Z5060,Z981,Z981⟩,⟨Z1733,Z5540,Z1733,Z1733⟩,⟨(R u113 Z2519 113),Z6478,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3527,(R Z7634 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1213 8),(R (R Z5214 u39 39) u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u70 Z1960 70),Z5721,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2755,Z6811,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5322 u84 84),Z1390,Z1390⟩,⟨Z2222,Z5984,Z2222,Z2222⟩,⟨(R u113 Z2934 113),Z7143,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,Z4553,Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z6288,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3304 128),Z7499,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z1008,(R Z5084 u84 84),Z1008,Z1008⟩,⟨Z1763,Z5567,Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R Z6525 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,Z7675,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3939,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5239 u39 39) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u45 Z2090 45),Z5759,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2779,Z6839,Z2779,Z2779⟩⟩,⟨⟨Z504,Z4344,Z504,Z504⟩,⟨Z1410,(R Z5347 u84 84),Z1410,Z1410⟩,⟨(R u60 Z2245 60),Z6020,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2991,Z7213,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4599,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1580 93),Z5468,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z6386,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,Z7522,Z3333,Z3333⟩⟩,⟨⟨Z1108,(R (R Z5119 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6574,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3649,(R Z7718 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R Z7725 u28 28),(R u1 Z11 1)⟩,⟨Z1122,(R (R Z5130 u39 39) u103 103),Z1122,Z1122⟩,⟨(R u40 Z1823 40),Z5615,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2605 113),Z6586,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4134,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z6863,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),Z4370,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5358 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u12 Z2251 12),Z6114,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2996 u124 124),(R Z7239 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4614,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5477,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6402,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3395,Z7534,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7828,(R u65 Z34 65)⟩,⟨Z1170,Z5163,Z1170,Z1170⟩,⟨Z1846,Z5657,Z1846,Z1846⟩,⟨Z2666,Z6682,Z2666,Z2666⟩⟩,⟨⟨(R u70 Z291 70),Z4202,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1343,Z5275,Z1343,Z1343⟩,⟨Z2165,(R (R Z5817 u39 39) u103 103),Z2165,Z2165⟩,⟨Z2841,Z7061,Z2841,Z2841⟩⟩,⟨⟨(R Z560 u76 76),Z4446,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7317,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4644 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5516,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2508 113),(R Z6450 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z7581 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,(R Z5198 u84 84),Z1199,Z1199⟩,⟨(R Z1894 u39 39),Z5693,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,Z6777,Z2734,Z2734⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4239,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,Z5299,Z1360,Z1360⟩,⟨Z2198,Z5874,Z2198,Z2198⟩,⟨Z2879,Z7111,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4521 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5406 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6228,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7377,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z5068,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1749,Z5546,Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R Z6496 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3555,(R Z7640 u28 28),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1218 8),Z5223,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z1971 u104 104),(R (R Z5728 u39 39) u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2768,Z6822,Z2768,Z2768⟩⟩,⟨⟨Z455,(R Z4306 u84 84),Z455,Z455⟩,⟨Z1395,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1395,Z1395⟩,⟨Z2230,Z5994,Z2230,Z2230⟩,⟨(R u60 Z2950 60),Z7176,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4559 u39 39) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R Z6358 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),Z7506,(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z5103,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,(R Z7688 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7735,(R u65 Z21 65)⟩,⟨Z1134,Z5139,Z1134,Z1134⟩,⟨Z1827,Z5623,Z1827,Z1827⟩,⟨(R u113 Z2615 113),Z6630,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4151,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),Z5253,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨(R u63 Z2802 63),Z6872,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4392 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6122,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7244 u28 28),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4624 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5483 u39 39) u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2435,Z6410,Z2435,Z2435⟩,⟨Z3437,Z7547,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,Z7846,(R u1 Z39 1)⟩,⟨Z1179,(R (R Z5168 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1853,Z5666,Z1853,Z1853⟩,⟨(R (R Z2679 u84 84) u124 124),Z6731,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R (R u70 Z295 70) u72 72),Z4211,(R (R u70 Z295 70) u72 72),(R (R u70 Z295 70) u72 72)⟩,⟨Z1347,Z5280,Z1347,Z1347⟩,⟨Z2177,(R (R Z5823 u39 39) u103 103),Z2177,Z2177⟩,⟨Z2847,(R Z7084 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u12 Z567 12),Z4462,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),(R Z5386 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z6178,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3054 60),(R Z7332 u28 28),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z941,Z4676,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5527,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6458,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z7612,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,(R Z5203 u84 84),Z1203,Z1203⟩,⟨(R Z1920 u103 103),Z5700,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2747,Z6796,Z2747,Z2747⟩⟩,⟨⟨(R Z352 u103 103),(R Z4262 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,(R Z5313 u84 84),Z1380,Z1380⟩,⟨Z2211,Z5966,Z2211,Z2211⟩,⟨(R u49 Z2895 49),(R Z7119 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),Z4527,(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R u29 Z1509 29),Z5420,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),(R Z6250 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3195 128),Z7489,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z993,(R Z5075 u84 84),Z993,Z993⟩,⟨Z1753,Z5555,Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R Z6508 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,Z7653,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1229,Z5229,Z1229,Z1229⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5739,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2772,(R Z6830 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z475 12),Z4320,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1402,(R Z5338 u84 84),Z1402,Z1402⟩,⟨Z2237,Z6006,Z2237,Z2237⟩,⟨(R u60 Z2962 60),Z7203,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z807 80),Z4575,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5456 u39 39) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2360 109),Z6366,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3317,(R Z7513 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1077 93),Z5108,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1801,Z5593,Z1801,Z1801⟩,⟨(R u49 Z2576 49),Z6546,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,(R Z7698 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,Z7785,(R u65 Z25 65)⟩,⟨Z1143,Z5144,Z1143,Z1143⟩,⟨(R u40 Z1831 40),(R (R Z5628 u39 39) u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2628,Z6644,Z2628,Z2628⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4160 u39 39) u103 103),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1329 u28 28),(R (R Z5260 u39 39) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2152,(R (R Z5792 u39 39) u103 103),Z2152,Z2152⟩,⟨Z2820,(R Z7042 u28 28),Z2820,Z2820⟩⟩,⟨⟨Z550,Z4403,Z550,Z550⟩,⟨(R u29 Z1474 29),(R Z5371 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,Z6132,Z2269,Z2269⟩,⟨(R u60 Z3009 60),Z7307,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z900,(R (R Z4630 u39 39) u103 103),Z900,Z900⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5490,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6426,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3454,Z7559,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3774,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1184,Z5176,Z1184,Z1184⟩,⟨Z1860,Z5675,Z1860,Z1860⟩,⟨(R u49 Z2694 49),(R Z6737 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u70 Z299 70) u72 72),(R (R Z4222 u39 39) u103 103),(R (R u70 Z299 70) u72 72),(R (R u70 Z299 70) u72 72)⟩,⟨Z1352,(R (R Z5286 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2183,(R (R Z5830 u39 39) u103 103),Z2183,Z2183⟩,⟨(R u40 Z2856 40),Z7089,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4479,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1496 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R Z6190 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7343 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z962,Z4714,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6472,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7620,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1209 8),Z5209,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 Z1936 40),(R (R Z5717 u39 39) u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2751,Z6806,Z2751,Z2751⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R Z4277 u84 84),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R Z1385 u28 28),(R (R (R Z5319 u39 39) u84 84) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨(R u113 Z2927 113),(R Z7126 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u70 Z708 70) 80),Z4538,(R u80 (R u70 Z708 70) 80),(R u80 (R u70 Z708 70) 80)⟩,⟨(R u93 Z1529 93),Z5429,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),Z6278,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7494,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z1001,(R Z5081 u84 84),Z1001,Z1001⟩,⟨Z1760,(R (R Z5561 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R Z6516 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,Z7671,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R (R Z1248 u72 72) u84 84),Z5236,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u40 (R Z2051 u39 39) 40),Z5754,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2776,(R Z6835 u28 28),Z2776,Z2776⟩⟩,⟨⟨Z495,(R (R Z4338 u39 39) u103 103),Z495,Z495⟩,⟨Z1407,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1407,Z1407⟩,⟨Z2241,Z6014,Z2241,Z2241⟩,⟨Z2982,Z7208,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4592 u39 39) u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5464,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z6378,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3325,(R Z7518 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z1091,Z5115,Z1091,Z1091⟩,⟨(R Z1814 u103 103),Z5601,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z6556,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3642,(R Z7714 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,Z7820,(R u65 Z29 65)⟩,⟨Z1158,Z5158,Z1158,Z1158⟩,⟨(R u40 Z1835 40),Z5645,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2647,Z6664,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z281 70),Z4171,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1336,(R (R Z5269 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2159,Z5803,Z2159,Z2159⟩,⟨(R (R Z2837 u103 103) u127 127),Z7055,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z556,Z4426,Z556,Z556⟩,⟨(R u93 Z1484 93),(R Z5376 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6148,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3041,Z7311,Z3041,Z3041⟩⟩,⟨⟨Z926,(R (R Z4635 u39 39) u103 103),Z926,Z926⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5501,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2491 49),Z6436,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,Z7572,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3811,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1195,(R Z5193 u84 84),Z1195,Z1195⟩,⟨(R Z1867 u104 104),(R (R Z5681 u39 39) u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2719 113),Z6767,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4234,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1356,Z5292,Z1356,Z1356⟩,⟨Z2187,Z5841,Z2187,Z2187⟩,⟨(R u128 Z2871 128),(R Z7096 u28 28),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4496,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5399 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7348 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z982,Z5061,Z982,Z982⟩,⟨Z1734,Z5542,Z1734,Z1734⟩,⟨(R u113 Z2521 113),Z6480,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,(R Z7636 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1214,Z5215,Z1214,Z1214⟩,⟨Z1967,Z5723,Z1967,Z1967⟩,⟨Z2757,Z6812,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,(R Z5323 u84 84),Z1391,Z1391⟩,⟨Z2223,(R Z5986 u28 28),Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z7155,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4554,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5436,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3305 128),(R Z7501 u28 28),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R Z1010 u28 28),(R Z5086 u84 84),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z6526 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,Z7678,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4122,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1254,Z5240,Z1254,Z1254⟩,⟨(R u45 Z2095 45),(R (R Z5761 u39 39) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2780,Z6841,Z2780,Z2780⟩⟩,⟨⟨Z505,Z4346,Z505,Z505⟩,⟨Z1411,(R Z5350 u84 84),Z1411,Z1411⟩,⟨(R u12 Z2246 12),Z6022,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2992,(R Z7216 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4602,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),Z5471,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6388,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3337,Z7524,Z3337,Z3337⟩⟩,⟨⟨(R Z1116 u6 6),Z5122,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u40 Z1819 40),(R (R Z5609 u39 39) u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2591 49),Z6576,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3651,(R Z7719 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7728 u28 28),(R u1 Z18 1)⟩,⟨(R u70 Z1124 70),Z5132,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u40 Z1824 40),(R (R Z5617 u39 39) u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2612 113),Z6588,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4138,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1287 93),Z5249,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5769,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z2789 63),Z6866,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z511 u76 76),Z4378,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5359 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6116,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2997,(R Z7241 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4615,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u127 127),Z5479,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2409 109),Z6404,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3432,Z7536,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7833,Z35⟩,⟨Z1172,(R (R Z5165 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1847,Z5658,Z1847,Z1847⟩,⟨(R Z2675 u124 124),Z6684,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u70 Z292 70),Z4203,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1344,(R (R Z5277 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2170,(R (R Z5818 u39 39) u103 103),Z2170,Z2170⟩,⟨(R u40 Z2843 40),Z7066,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z561 u76 76),Z4450,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5383 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z6160,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),Z7318,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4651,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5524 u39 39) u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2509 113),(R Z6452 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R Z7582 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1200,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5694,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,Z6793,Z2736,Z2736⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4246,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1374,Z5301,Z1374,Z1374⟩,⟨Z2199,Z5958,Z2199,Z2199⟩,⟨(R u128 Z2881 128),Z7112,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4522 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5408 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6242,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7381,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z988,Z5069,Z988,Z988⟩,⟨Z1750,(R (R Z5551 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R Z6498 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3559,(R Z7641 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1219,Z5224,Z1219,Z1219⟩,⟨(R u40 (R u8 Z2043 8) 40),(R (R Z5730 u39 39) u103 103),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2769,Z6823,Z2769,Z2769⟩⟩,⟨⟨Z459,(R Z4308 u84 84),Z459,Z459⟩,⟨Z1396,(R Z5333 u84 84),Z1396,Z1396⟩,⟨Z2231,Z5996,Z2231,Z2231⟩,⟨(R u60 Z2957 60),(R Z7177 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4560 u39 39) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1554 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z6360 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7509,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u29 Z1050 29),Z5104,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1791 u39 39),Z5582,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z6541,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,(R Z7690 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7748,(R u65 Z22 65)⟩,⟨(R u70 Z1135 70),(R (R Z5140 u39 39) u103 103),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1828,(R (R Z5625 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6632,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z218 u6 6),(R (R Z4157 u39 39) u103 103),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1304,Z5254,Z1304,Z1304⟩,⟨Z2149,(R (R Z5789 u39 39) u103 103),Z2149,Z2149⟩,⟨(R u63 Z2805 63),Z6876,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u12 Z519 12),Z4397,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1470 29),(R Z5366 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2260 12),Z6124,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7245 u28 28),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4626 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5484 u39 39) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u40 Z2440 40),Z6412,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3439,Z7548,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1180,(R (R Z5170 u39 39) u103 103),Z1180,Z1180⟩,⟨Z1854,Z5667,Z1854,Z1854⟩,⟨(R (R Z2680 u84 84) u124 124),Z6734,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4215,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1348,Z5281,Z1348,Z1348⟩,⟨Z2178,(R (R Z5824 u39 39) u103 103),Z2178,Z2178⟩,⟨(R u40 Z2850 40),Z7085,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u12 Z569 12),Z4470,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),(R Z5388 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6180,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3055 60),Z7336,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z958,Z4679,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5528,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6460,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,Z7613,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1204 8),(R Z5204 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨Z2748,Z6799,Z2748,Z2748⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z4266 u84 84),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R Z1382 u28 28),(R Z5314 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨(R u49 Z2901 49),(R Z7121 u28 28),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),Z4531,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z6258,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R Z7490 u28 28),Z3209,Z3209⟩⟩,⟨⟨Z995,(R Z5077 u84 84),Z995,Z995⟩,⟨Z1755,Z5557,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6510 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,Z7667,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1231,Z5230,Z1231,Z1231⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5743,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2773,(R Z6832 u28 28),Z2773,Z2773⟩⟩,⟨⟨Z478,Z4324,Z478,Z478⟩,⟨Z1403,(R Z5341 u84 84),Z1403,Z1403⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨Z2965,(R Z7204 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z813 80),Z4583,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1564 29),Z5459,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z6368,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3318,(R Z7515 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1082 93),Z5110,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1811,Z5596,Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z6548,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3635,(R Z7699 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,Z7789,(R u65 Z26 65)⟩,⟨Z1148,(R (R Z5149 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1832,(R (R Z5630 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u60 Z2643 60),Z6648,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1330 u28 28),Z5263,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2156,(R (R Z5794 u39 39) u103 103),Z2156,Z2156⟩,⟨(R (R Z2834 u103 103) u127 127),Z7046,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z551,Z4404,Z551,Z551⟩,⟨(R u29 Z1475 29),(R Z5373 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2270,Z6134,Z2270,Z2270⟩,⟨(R u63 Z3011 63),Z7308,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z901,(R (R Z4631 u39 39) u103 103),Z901,Z901⟩,⟨(R u80 Z1638 80),Z5495,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2474 80),Z6428,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3455,Z7561,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,Z5178,Z1186,Z1186⟩,⟨Z1864,Z5676,Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z6741,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,(R (R Z4223 u39 39) u103 103),Z300,Z300⟩,⟨Z1353,(R (R Z5287 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2184,(R (R Z5833 u39 39) u103 103),Z2184,Z2184⟩,⟨(R u40 Z2859 40),Z7090,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4482 u39 39) u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),(R (R (R Z5393 u39 39) u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R Z6192 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7344 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z979,Z4715,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6474,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3509,Z7625,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1211 8),Z5211,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1956,Z5718,Z1956,Z1956⟩,⟨Z2752,(R Z6807 u28 28),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),(R Z4278 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R Z5320 u84 84),Z1388,Z1388⟩,⟨Z2219,Z5980,Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z7130,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u70 Z711 70) 80),Z4546,(R u80 (R u70 Z711 70) 80),(R u80 (R u70 Z711 70) 80)⟩,⟨(R u93 Z1530 93),Z5433,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),Z6280,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7495,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z1002,(R Z5082 u84 84),Z1002,Z1002⟩,⟨Z1761,(R (R Z5562 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R Z6520 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,Z7673,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3886,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1251 u72 72),Z5237,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨Z2777,(R Z6836 u28 28),Z2777,Z2777⟩⟩,⟨⟨Z502,(R (R Z4340 u39 39) u103 103),Z502,Z502⟩,⟨Z1408,(R Z5345 u84 84),Z1408,Z1408⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨Z2989,Z7209,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4595,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5465 u39 39) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2365 109),Z6380,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R Z7519 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z1095,Z5116,Z1095,Z1095⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6560,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3644,(R Z7715 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,Z7821,(R u65 Z30 65)⟩,⟨Z1161,Z5159,Z1161,Z1161⟩,⟨(R u40 Z1836 40),Z5653,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u60 Z2648 60),Z6668,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u70 Z282 70),Z4174,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1337,Z5270,Z1337,Z1337⟩,⟨Z2160,Z5805,Z2160,Z2160⟩,⟨(R (R Z2838 u103 103) u127 127),Z7056,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z557,Z4429,Z557,Z557⟩,⟨(R u93 Z1485 93),(R Z5377 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6150,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3045,Z7314,Z3045,Z3045⟩⟩,⟨⟨Z927,(R (R Z4636 u39 39) u103 103),Z927,Z927⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5512,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2505 49),Z6440,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z7575,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3813,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1196,(R Z5195 u84 84),Z1196,Z1196⟩,⟨Z1868,(R (R Z5682 u39 39) u103 103),Z1868,Z1868⟩,⟨(R u113 Z2720 113),(R Z6768 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,Z4235,Z340,Z340⟩,⟨Z1357,Z5293,Z1357,Z1357⟩,⟨Z2188,Z5843,Z2188,Z2188⟩,⟨Z2873,Z7100,Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4506,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5401 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7350 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z983 u84 84),Z5064,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,(R (R Z5543 u39 39) u103 103),Z1735,Z1735⟩,⟨Z2522,Z6484,Z2522,Z2522⟩,⟨Z3531,(R Z7637 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1215 8),Z5216,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1968 70),(R (R Z5725 u39 39) u103 103),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2762,Z6815,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z446 65),(R Z4288 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R Z5325 u84 84),Z1392,Z1392⟩,⟨Z2224,(R Z5988 u28 28),Z2224,Z2224⟩,⟨Z2942,Z7156,Z2942,Z2942⟩⟩,⟨⟨(R Z748 u16 16),Z4555,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5437,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),Z6352,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3306 128),Z7502,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z1011 u28 28),Z5088,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1786 u39 39),Z5572,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),(R Z6528 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,Z7680,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4123,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1255 29),Z5241,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2781,Z6842,Z2781,Z2781⟩⟩,⟨⟨(R Z506 u76 76),Z4354,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1412,(R Z5353 u84 84),Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z6024,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2993 u124 124),(R Z7227 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z830,Z4604,Z830,Z830⟩,⟨(R u93 Z1582 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),Z6390,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,Z7525,Z3339,Z3339⟩⟩,⟨⟨(R Z1118 u6 6),Z5123,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z6578,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3668,(R Z7720 u28 28),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R Z7730 u28 28),(R u65 Z19 65)⟩,⟨(R u70 Z1127 70),Z5133,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u40 Z1825 40),Z5619,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4143,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5772,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z2792 63),Z6867,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z512,Z4386,Z512,Z512⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5363 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2254 60),Z6118,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2998 u124 124),(R Z7242 u28 28),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4622 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z5481 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R Z6406 u28 28),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3433,Z7537,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7835,(R u1 Z37 1)⟩,⟨Z1175,(R (R Z5166 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1848,Z5661,Z1848,Z1848⟩,⟨(R (R Z2676 u84 84) u124 124),Z6696,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z293 70),Z4206,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1345,Z5278,Z1345,Z1345⟩,⟨Z2174,(R (R Z5819 u39 39) u103 103),Z2174,Z2174⟩,⟨Z2844,Z7082,Z2844,Z2844⟩⟩,⟨⟨(R Z562 u76 76),Z4452,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5384 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z6162,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7321 u28 28),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z933 u84 84),Z4656,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5525,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6454,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z7586 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨Z1201,(R Z5201 u84 84),Z1201,Z1201⟩,⟨(R u109 Z1906 109),Z5696,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6794,Z2742,Z2742⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4247,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1376,Z5303,Z1376,Z1376⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨(R u128 Z2884 128),Z7116,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4523 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5410 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6246,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7386,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z990,Z5071,Z990,Z990⟩,⟨Z1751,Z5553,Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R Z6500 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3563,Z7645,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1220 8),Z5226,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u40 Z2044 40),Z5734,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2770,Z6826,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z471 12),Z4318,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1400,(R Z5335 u84 84),Z1400,Z1400⟩,⟨Z2235,Z6002,Z2235,Z2235⟩,⟨(R u60 Z2958 60),Z7181,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z776,Z4563,Z776,Z776⟩,⟨(R u29 Z1555 29),Z5448,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6362,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R Z3314 u127 127) 128),Z7510,(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z5106,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨Z2574,Z6542,Z2574,Z2574⟩,⟨Z3620,(R Z7691 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7761,(R u65 Z23 65)⟩,⟨(R u70 Z1137 70),Z5141,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u40 Z1829 40),(R (R Z5626 u39 39) u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2617 113),Z6636,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4158 u39 39) u103 103),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1307,Z5256,Z1307,Z1307⟩,⟨Z2150,(R (R Z5790 u39 39) u103 103),Z2150,Z2150⟩,⟨(R Z2810 u39 39),Z7039,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z522 12),Z4401,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1471 29),(R Z5368 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6128 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7275,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z883,(R (R Z4627 u39 39) u103 103),Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5486 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6416,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3451,Z7552,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,Z5173,Z1181,Z1181⟩,⟨Z1858,(R (R Z5672 u39 39) u103 103),Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6735,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u70 Z297 70) u72 72),Z4218,(R (R u70 Z297 70) u72 72),(R (R u70 Z297 70) u72 72)⟩,⟨Z1349,Z5283,Z1349,Z1349⟩,⟨Z2179,(R (R Z5826 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u40 Z2852 40),Z7086,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u12 Z574 12),Z4475,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1494 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6184,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z3060 60),Z7339,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z959,Z4686,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6468,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z7614,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1206,(R Z5206 u84 84),Z1206,Z1206⟩,⟨(R u40 Z1925 40),(R (R Z5709 u39 39) u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2749,Z6800,Z2749,Z2749⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4270 u84 84),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R Z1383 u28 28),(R Z5316 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2213,Z5974,Z2213,Z2213⟩,⟨(R u49 Z2908 49),(R Z7122 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z694 u16 16),Z4535,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5425,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6266,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 Z3229 63),Z7491,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z996,(R Z5078 u84 84),Z996,Z996⟩,⟨Z1756,(R (R Z5559 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6512 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3575,Z7668,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1236,Z5231,Z1236,Z1236⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5748,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2774,(R Z6833 u28 28),Z2774,Z2774⟩⟩,⟨⟨Z491,Z4326,Z491,Z491⟩,⟨Z1404,(R Z5342 u84 84),Z1404,Z1404⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨Z2978,Z7205,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4589 u39 39) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1565 29),Z5460,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6374,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3319,(R Z7516 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1083 93),Z5111,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z5599,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6552,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3639,(R Z7703 u28 28),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,Z7818,(R u65 Z27 65)⟩,⟨Z1154,Z5155,Z1154,Z1154⟩,⟨Z1833,Z5633,Z1833,Z1833⟩,⟨(R u60 Z2645 60),Z6656,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1333 u28 28),Z5264,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2157,Z5798,Z2157,Z2157⟩,⟨(R Z2835 u127 127),Z7050,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z554,Z4406,Z554,Z554⟩,⟨(R u29 Z1477 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,Z6136,Z2273,Z2273⟩,⟨(R u63 Z3012 63),(R Z7309 u28 28),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z906,(R (R Z4632 u39 39) u103 103),Z906,Z906⟩,⟨(R u128 Z1639 128),Z5497,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6432,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3456,(R Z7567 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,Z5183,Z1187,Z1187⟩,⟨(R Z1865 u104 104),Z5678,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2713 113),Z6752,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4227,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1354,(R (R Z5288 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2185,Z5838,Z2185,Z2185⟩,⟨Z2867,Z7093,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4489,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1498 93),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6196,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7346 u28 28),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z980,(R Z5057 u84 84),Z980,Z980⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6476,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3512,(R Z7633 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1212,Z5213,Z1212,Z1212⟩,⟨(R u70 Z1957 70),Z5719,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2754,Z6808,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R Z4280 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z5321 u84 84),Z1389,Z1389⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z7138,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u70 Z715 70),Z4547,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6286,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7498,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z1005,(R Z5083 u84 84),Z1005,Z1005⟩,⟨Z1762,(R (R Z5564 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R Z6524 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3596,Z7674,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z3910 u84 84),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5238,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),Z5757,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2778,(R Z6837 u28 28),Z2778,Z2778⟩⟩,⟨⟨Z503,Z4342,Z503,Z503⟩,⟨Z1409,(R Z5346 u84 84),Z1409,Z1409⟩,⟨Z2243,Z6018,Z2243,Z2243⟩,⟨Z2990,Z7211,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4596,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5466,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2382,Z6384,Z2382,Z2382⟩,⟨Z3331,(R Z7520 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z1099,Z5118,Z1099,Z1099⟩,⟨(R Z1817 u103 103),Z5606,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6564,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3645,(R Z7716 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,Z7823,(R u65 Z31 65)⟩,⟨Z1167,Z5160,Z1167,Z1167⟩,⟨(R u40 Z1837 40),Z5654,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2651,Z6676,Z2651,Z2651⟩⟩,⟨⟨(R u70 Z283 70),Z4175,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1341,Z5271,Z1341,Z1341⟩,⟨Z2162,Z5807,Z2162,Z2162⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7057 u28 28),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z558,Z4435,Z558,Z558⟩,⟨(R u93 Z1486 93),(R Z5378 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6152,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7315,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z929,(R (R Z4642 u39 39) u103 103),Z929,Z929⟩,⟨(R u80 Z1649 80),(R (R Z5513 u39 39) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2506 113),Z6444,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,Z7576,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1197,(R Z5196 u84 84),Z1197,Z1197⟩,⟨(R Z1869 u104 104),(R (R Z5683 u39 39) u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2726 113),Z6772,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,Z4236,Z343,Z343⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨Z2189,Z5845,Z2189,Z2189⟩,⟨(R u128 Z2875 128),(R Z7107 u28 28),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4515,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5403 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6220,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7351 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5065 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,Z5544,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6486,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3536,(R Z7638 u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1216,Z5217,Z1216,Z1216⟩,⟨(R u70 Z1969 70),(R (R Z5726 u39 39) u103 103),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2763,(R Z6818 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z447 65),(R Z4296 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z5329 u84 84),Z1393,Z1393⟩,⟨Z2225,Z5990,Z2225,Z2225⟩,⟨Z2946,Z7165,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4557 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),Z5438,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),Z6354,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3310 128),Z7503,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R Z1014 u28 28),Z5093,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1787 u39 39),Z5573,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),Z6533,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,Z7682,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4126 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1278,Z5242,Z1278,Z1278⟩,⟨(R u109 Z2115 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2782,Z6849,Z2782,Z2782⟩⟩,⟨⟨(R Z507 u76 76),Z4362,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1440,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1440,Z1440⟩,⟨(R u12 Z2249 12),Z6106,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2994 u124 124),Z7231,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4606,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5474,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6392,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3361,Z7532,Z3361,Z3361⟩⟩,⟨⟨(R Z1119 u6 6),Z5125,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3689,(R Z7721 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34097 ok34097)
