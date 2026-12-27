import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s32602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 1062939679261392932) (lf 57349)) (node (lf 125906229502117) (lf 8264843990133075312664) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 936833943771676680) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 138005084799064) (lf 15906676933) (lf 15906676933))) (node (node (lf 13355901063) (lf 117660831105059) (lf 9076689904751377694788) (lf 13355901063)) (node (lf 1062944631225090188) (lf 9371729701549977747484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 630859) (lf 137998641790996) (lf 630859) (lf 630859)) (node (lf 8523735147) (lf 8707800026287440527368) (lf 8523735147) (lf 8523735147))) (node (node (lf 13959807116) (lf 819749701120606252) (lf 13959807116) (lf 13959807116)) (node (lf 9002839869819446395028) (lf 1008900880974053420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 2097403) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372058511608756486326) (lf 1062930883168370708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386017198214) (lf 1008913531129298998) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2056383) (lf 7379562420672666271798) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 891813891691561016) (lf 761941) (lf 761941)) (node (lf 3424537) (lf 2097200) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597575) (lf 3440987) (lf 1107976775717814310) (lf 1597575)) (node (lf 100617059360903) (lf 9371729699350954491928) (lf 100617059360903) (lf 100617059360903)) (node (lf 6912811079) (lf 698140415009931276) (lf 6912811079) (lf 6912811079)) (node (lf 6912794663) (lf 1099009161364930670) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 83567984271384) (lf 1153052359644790852) (lf 13490004101)) (node (lf 91277957943850287122137102) (lf 900805692481929244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747527) (lf 140754333892628) (lf 7449747527) (lf 7449747527)) (node (lf 7315726417) (lf 108861046964236) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190542357) (lf 1008913530458210348) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 7379517380278345973806) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617969311018801217558) (lf 1098968479434702884) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056435) (lf 828744798566744086) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462613) (lf 1008911876090257472) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 900825483691229248) (lf 4094009373) (lf 4094009373)) (node (lf 193520556802128) (lf 1130517868833275972) (lf 193520556802128) (lf 193520556802128)) (node (lf 3260709) (lf 130855037943876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 1107994367903711280) (lf 4630683653)) (node (lf 1044936279761125512) (lf 864774696439644184) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 1130534357749841932) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 108860778528776) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 774704902311346204) (lf 1044949469739286608) (lf 1155085)) (node (lf 3691421747) (lf 783720898263105580) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1044920335768289302) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679253) (lf 135249460641806) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108257235077) (lf 1144021519413788718) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639157) (lf 963865983540887598) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 1130531060959739942) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099733975230) (lf 8707908120375079010326) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 121506572181645) (lf 116561319460940) (lf 121506572181645) (lf 121506572181645)) (node (lf 516151) (lf 963880277192048712) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1130517868967493702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457327) (lf 135253889826896) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 140753326932016) (lf 2617319431)) (node (lf 59926403964965) (lf 6420241642551826022428) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 1130511268139532302) (lf 57730333745161) (lf 57730333745161)) (node (lf 893005) (lf 1153022668803866632) (lf 893005) (lf 893005))) (node (node (lf 3154239499) (lf 954852741669879836) (lf 140753461166168) (lf 3154239499)) (node (lf 64325255864341) (lf 7822239236948668891180) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 12349300792) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 675621311187435540) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838659603) (lf 1008913530995081268) (lf 5838659603) (lf 5838659603)) (node (lf 1581241) (lf 7822284277342989189172) (lf 1581241) (lf 1581241)) (node (lf 1827027) (lf 114359611818032) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 11140792358) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 1144030862041055299) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 9371954913417183887446) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 138002668650576) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 17181802604) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3342675) (lf 140748494929956) (lf 548875)) (node (lf 56628003266567) (lf 7084324427007554584600) (lf 56628003266567) (lf 56628003266567)) (node (lf 97926681115943860034904130) (lf 1130531058946473992) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15369543845) (lf 17181925464) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188963496369373188) (lf 774708756306296856) (lf 8707800059272789360708) (lf 1188963496369373188)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 1130511268542185492) (lf 59928820162635) (lf 59928820162635)) (node (lf 139654017663206) (lf 1071931485487562760) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10109185075051545919507) (lf 900814494413422636) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 31339772796967) (lf 9371900847131911159852) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 828752501791981604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001705) (lf 101165136543766) (lf 17249001705) (lf 17249001705))) (node (node (lf 31337759301653) (lf 900825483422728227) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 9371810780636921724982) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 138001058037816) (lf 761885) (lf 761885)) (node (lf 3473693) (lf 12348751928) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3318163) (lf 891813885987192880) (lf 1335443)) (node (lf 11208532105) (lf 810731500911099928) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 1130494775330652172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 140753461534830) (lf 15638257831) (lf 15638257831))) (node (node (lf 1253513) (lf 954852741401444376) (lf 8707800060372300988486) (lf 1253513)) (node (lf 855780147877691534) (lf 9371846795140289593372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449698319) (lf 747682760361295894) (lf 7449698319) (lf 7449698319)) (node (lf 1657385143260479568) (lf 135249326424076) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801187861) (lf 819750800632234030) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8264961095818015064110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 91269867372582) (lf 135804653068487) (lf 135804653068487)) (node (lf 208914994659388) (lf 1107967979624464406) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 101165338640532) (lf 1144021520621748288) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559213) (lf 9371846814931498893376) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1130531062973005892) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 114362497499206) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 1062963868517138480) (lf 11074084997)) (node (lf 3154485291) (lf 9371810764144247308312) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 140747891376140) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742795) (lf 130851011411976) (lf 7315742795) (lf 7315742795))) (node (node (lf 42333143932933) (lf 878297595318222876) (lf 140751447720016) (lf 42333143932933)) (node (lf 16308936883) (lf 9371729710346070769708) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 1130534358420930582) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 9076545759876487626766) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136348821) (lf 900818886352863267) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719513) (lf 9371900848231422787630) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972287513) (lf 1130534359494672422) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067201) (lf 101166076067876) (lf 17249067201) (lf 17249067201))) (node (node (lf 990895282651873420) (lf 123151745384515) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1040447) (lf 9371900862525073948744) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 1130531063107223622) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 15972810840) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 882806687940509752) (lf 4764852231)) (node (lf 59926672416781) (lf 7379472334386467536924) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 137998239465486) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906717924) (lf 8560172030501967134728) (lf 15906717924) (lf 15906717924))) (node (node (lf 122887) (lf 963877533110681628) (lf 1153052362060709992) (lf 122887)) (node (lf 99517816152213) (lf 864785691555921964) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 13288824902) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 107762072190996) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546404981246148614) (lf 864791194952532022) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 900818886621462580) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 127553751547952) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 135251071254566) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 1144031961552699459) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 738675560167014408) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1130533262801600592) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 17181868148) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1107976775717486630) (lf 1106053)) (node (lf 10847144912192639614982) (lf 8264916047727113371672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 1130534357481406472) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 1130534363923857512) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188989885655097348) (lf 819744752580083736) (lf 1071964470836396100) (lf 1188989885655097348)) (node (lf 61026184060967) (lf 819740899189112860) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 85222083985428) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017630382) (lf 8707908112678497615880) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12013723795) (lf 107213927055404) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 6715425586424339398702) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587159) (lf 1130512369127571492) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248985273) (lf 129752439291926) (lf 17248985273) (lf 17248985273))) (node (node (lf 48932092846103) (lf 105558217089088) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 9371846809433940754486) (lf 1548349) (lf 1548349)) (node (lf 123160135106716) (lf 1130534360702631992) (lf 123160135106716) (lf 123160135106716)) (node (lf 3408159) (lf 134152767569976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3514795) (lf 936856480001851440) (lf 872488965)) (node (lf 15637733513) (lf 7084369463003828371480) (lf 15637733513) (lf 15637733513)) (node (lf 963880284776317062) (lf 891797947766325260) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 140754334679156) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 963877532842246168) (lf 1071965570348023878) (lf 1138699)) (node (lf 1071961176664227982) (lf 8265096193911231774748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1504262754050588686) (lf 1130504671606538262) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7852679219) (lf 6124994650483552600078) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 900815587818102830) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 7896071250339426730030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1130511269750145062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210015244697662) (lf 8707691947592964833302) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1286299) (lf 954873085252239432) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 1144019866924712000) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 1130534361507938372) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326247) (lf 130855172161606) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 130849266401328) (lf 13221601413)) (node (lf 11611234443) (lf 954846689524023320) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 10403037198) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 828737101985349640) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988683) (lf 864780749122306076) (lf 1153055658985029712) (lf 11610988683)) (node (lf 8929043885775664726162) (lf 810742496027377708) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933395) (lf 1130538756467507222) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 9076626824669780443150) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230218758660702340) (lf 98961147322420) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 7084369478396991160372) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438467608) (lf 1130538757541249062) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 127554355527716) (lf 3162371) (lf 3162371))) (node (node (lf 19193643030) (lf 139651063988300) (lf 19193643030) (lf 19193643030)) (node (lf 12819292335) (lf 963886874261880908) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1130534361642156102) (lf 1892547) (lf 1892547)) (node (lf 3178809) (lf 129757942218856) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 1062950674377670712) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 8264916049926136627228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 1130534357884059662) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833233580) (lf 7674737322161552801800) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95667109314694) (lf 1144003926019784732) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025317) (lf 9371810775139363586092) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 2056280) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 127553281785876) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879239) (lf 100066497495094) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 9371846808334429126708) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 130852286480432) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 13288128560) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927598900822020) (lf 1144037463741677664) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 85221278351368) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1130537660848177232) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 828752497295687716) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 1153029267886997542) (lf 1597573)) (node (lf 15503581351) (lf 7084333434206809341976) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 1130538755527983112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1071986464089030764) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778631) (lf 864774695835664408) (lf 8707908145663846449220) (lf 10268778631)) (node (lf 61026049777679) (lf 864776895462899740) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 1071941933398343700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976881) (lf 6789077436038792790028) (lf 7449976881) (lf 7449976881))) (node (node (lf 15944596496403) (lf 963864884029186092) (lf 15944596496403) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 7896017207143898185774) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 1062939682415673380) (lf 47834326425623) (lf 47834326425623)) (node (lf 135256306679992) (lf 6125057705276382412822) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 48932092846089) (lf 954870336271843392) (lf 48932092846089) (lf 48932092846089)) (node (lf 532541) (lf 8265096208204882935862) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 140749837656120) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 114362363281476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1071964470836232240) (lf 1409392645)) (node (lf 15637880969) (lf 7896026202248525037592) (lf 15637880969) (lf 15637880969)) (node (lf 1646665) (lf 137998105247756) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1153003977105915912) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 1144003925751349272) (lf 1153049061244076102) (lf 9597722763)) (node (lf 4362477615) (lf 6641611587432091074604) (lf 4362477615) (lf 4362477615)) (node (lf 663629) (lf 936833944711200790) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 9529851918) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657349) (lf 1008901984982138926) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 7896107279136445759534) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 1130517866820010022) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358953151) (lf 936831191771381782) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279072873654419468) (lf 1008916280780783688) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592303) (lf 8265105220901695832128) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 1130538759554515012) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 13959364688) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7231862348606289805445) (lf 3277175) (lf 1062977062656868400) (lf 7231862348606289805445)) (node (lf 1417261) (lf 8265096191712208519192) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 85221681004558) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 74772696662024) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 900827138327379996) (lf 1071986461069115480) (lf 11611119757)) (node (lf 64324987412517) (lf 9371756731943835041836) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 11141341222) (lf 14430150867) (lf 14430150867)) (node (lf 69826975031351) (lf 140747018534926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691192343) (lf 963869282075697204) (lf 3691192343) (lf 3691192343)) (node (lf 12416622745) (lf 8264961099116549947444) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 107762541953072) (lf 1810643) (lf 1810643)) (node (lf 3260675) (lf 17181212708) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 1008922875703066708) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 1144037459110920268) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 1130538759688732742) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 17181769832) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 130304812884133) (lf 7379481341585722294300) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 1130493676355878932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927727) (lf 8781541966586139164680) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026907785) (lf 783720904101576748) (lf 14026907785) (lf 14026907785)) (node (lf 134702322458773) (lf 8265042159511796252716) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 15973179502) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310421687) (lf 135249863294996) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819738705199775878) (lf 963870386754863158) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056381) (lf 8265096207105371308084) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 138005219033136) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 15838576688) (lf 3277077) (lf 3277077))) (node (node (lf 12148056197) (lf 7084252369413516525592) (lf 12148056197) (lf 12148056197)) (node (lf 680003) (lf 882790748243132424) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 138004547862616) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 882795692824231972) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 1071946878650351652) (lf 155653)) (node (lf 125906229436549) (lf 9371648634557661675544) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 1130517864806744072) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 135250333057112) (lf 15906676901) (lf 15906676901))) (node (node (lf 13356032135) (lf 139651063988259) (lf 1153030369411907652) (lf 13356032135)) (node (lf 1062952877763674252) (lf 7084360458003596869660) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 876619) (lf 828747553519894548) (lf 876619) (lf 876619)) (node (lf 8523735087) (lf 1153035862943596552) (lf 8523735087) (lf 8523735087))) (node (node (lf 13959807112) (lf 864785690750451747) (lf 13959807112) (lf 13959807112)) (node (lf 9002857884217955877012) (lf 1144008871808434220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 747687708499165220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249001717) (lf 1153051256911921172) (lf 17249001717) (lf 17249001717))) (node (node (lf 963870385950048390) (lf 1144014371850010678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 864791189114060854) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1130512370469748792) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 107764488110136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3473755) (lf 140748629147686) (lf 1204363)) (node (lf 127005875364007) (lf 6715425574329711493144) (lf 127005875364007) (lf 127005875364007)) (node (lf 6912925767) (lf 10403020812) (lf 6912925767) (lf 6912925767)) (node (lf 16040927463) (lf 1130537662861443182) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778629) (lf 89620398833688) (lf 1153055658179723332) (lf 10268778629)) (node (lf 91277957943849737030778894) (lf 7822320292945868685340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436399631) (lf 16845553686) (lf 5436399631) (lf 5436399631)) (node (lf 7315726385) (lf 114358605185036) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801155093) (lf 1144008874291871788) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 819750794793762862) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419557713788950) (lf 1130537657895387172) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056427) (lf 891795194289455126) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 1008913531800387648) (lf 101715094446217) (lf 101715094446217)) (node (lf 499757) (lf 7822320312737077985344) (lf 499757) (lf 499757)) (node (lf 193520556769360) (lf 107762542116932) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309861) (lf 134153572876356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 140750776483888) (lf 4630814725)) (node (lf 127555698213000) (lf 7822284261949826400280) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933703852103) (lf 1098963530625744908) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908965) (lf 114358336749576) (lf 1908965) (lf 1908965))) (node (node (lf 42333143932939) (lf 878296495806578716) (lf 1062963868517204048) (lf 42333143932939)) (node (lf 7717969971) (lf 7822203208151649861676) (lf 7717969971) (lf 7717969971)) (node (lf 5436448841) (lf 1130531059885998102) (lf 5436448841) (lf 5436448841)) (node (lf 7852679221) (lf 738668410120208398) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136316053) (lf 819754099167117364) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107974297) (lf 1008901980485681198) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106505241) (lf 1062940781927301158) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445881521099197104318) (lf 1153051257046138902) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 846763051944411276) (lf 117653516156995) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 1008916274136842312) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 108862053744710) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 17181573200) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 140753461166128) (lf 4764803079)) (node (lf 59926403964941) (lf 6641602571436743295004) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 891797947900542990) (lf 114912455614661) (lf 114912455614661)) (node (lf 892973) (lf 7305793433487435923464) (lf 892973) (lf 892973))) (node (node (lf 122891) (lf 954848888547205148) (lf 140753863868504) (lf 122891)) (node (lf 64324987297813) (lf 7896026213243641315372) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 16845832248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086115580952630) (lf 90169885884436) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 3691175943) (lf 1144013272338382900) (lf 3691175943) (lf 3691175943)) (node (lf 12953526425) (lf 7896071253637961613364) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 138002668585008) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 127554489745446) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 1008923970718318659) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452080) (lf 698134917183275016) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 1044949473161969744) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 135255903092846) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 828753594659766310) (lf 286739)) (node (lf 10846928735012479320070) (lf 7379472332187444281368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 1062934733338279944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1062977065811017832) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1188989884648439812) (lf 783715955561054232) (lf 1153035866970128452) (lf 1188989884648439812)) (node (lf 26941189349415) (lf 9371756723147742019612) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 891797948303196180) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 1098953083654438920) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659219) (lf 900814488306475052) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 8265105209906579554348) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002017000365523092) (lf 1130504672546062372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001657) (lf 108861718052886) (lf 17249001657) (lf 17249001657))) (node (node (lf 48929945346069) (lf 900825483422752832) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 900819986133090358) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130531062167699512) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 127555697705016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3375457) (lf 101160975794224) (lf 1597587)) (node (lf 15637733541) (lf 7896017195049270280216) (lf 15637733541) (lf 15637733541)) (node (lf 118210990497927) (lf 85221546786828) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 140754334629998) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490135177) (lf 954870333587488792) (lf 1153035867104346182) (lf 13490135177)) (node (lf 1071961176664260774) (lf 963856087936237596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449665551) (lf 1130494776001740822) (lf 7449665551) (lf 7449665551)) (node (lf 1657385143260282928) (lf 17181016076) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83418980840614172431630340) (lf 864786796906020910) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 9371765740242601426990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 137999849750566) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914457788476) (lf 140747555078166) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 828746454143238280) (lf 109956263641155) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 954868679756578880) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1062957274601717828) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227943) (lf 13288276038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 1071971067906097200) (lf 13221568645)) (node (lf 3154468875) (lf 900803493458673688) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 698139315632504846) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355938164705535279146) (lf 135249057988616) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 8707908152260916215888) (lf 42334217805837)) (node (lf 12282388627) (lf 6715425585324827770924) (lf 12282388627) (lf 12282388627)) (node (lf 15034097864) (lf 1098963531296833558) (lf 15034097864) (lf 15034097864)) (node (lf 16443662549) (lf 882783596853985294) (lf 16443662549) (lf 16443662549))) (node (node (lf 6641530511650192507012) (lf 900818886352986164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526455) (lf 8265105211006091182126) (lf 12953526455) (lf 12953526455)) (node (lf 53332287234073) (lf 1098969578946330662) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358772929) (lf 108862657576996) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8117414155484147122316) (lf 123158389325900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 8265105225299742343240) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1062958374113345606) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 16375513176) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 1153029269094957112) (lf 2617434119)) (node (lf 59926403915789) (lf 774704902915325980) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 1044920335231418382) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833233580) (lf 8707745983091911983112) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 385039) (lf 1008895937198424092) (lf 1153052362329145452) (lf 385039)) (node (lf 134702322573477) (lf 7822284272944942678060) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 16845946950) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 108861583835156) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834835) (lf 878307492667850806) (lf 100615582834835) (lf 100615582834835)) (node (lf 516139) (lf 7822320306140008218676) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 138004279394352) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 17181229094) (lf 3178761) (lf 3178761))) (node (node (lf 10773132750418740527108) (lf 1144031966183538774) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922748) (lf 1130493675550572552) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 1071971070926241872) (lf 7852630117) (lf 7852630117)) (node (lf 3293509) (lf 17181884534) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 828753596807315494) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 9371720692151699734552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276696404162) (lf 1098963530357309448) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274567) (lf 1099005862830047336) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 819738699561877528) (lf 1098986069003272260) (lf 10268778631)) (node (lf 61026184060943) (lf 8264961085922410414108) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132458639373) (lf 137998642118676) (lf 51132458639373) (lf 51132458639373)) (node (lf 1144045712696983726) (lf 8781695088973470040072) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 954857684640038947) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 7084360467899201519662) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 90170356072484) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580601) (lf 130851950936086) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759285257) (lf 107215269232704) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 963870381587398710) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1130537659237564472) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 135252279214136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 107758045659184) (lf 1409359877)) (node (lf 12416491657) (lf 7379517368183718068248) (lf 12416491657) (lf 12416491657)) (node (lf 1035937878814244998) (lf 1130512367516958732) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 81372987424776) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 1008895936929988632) (lf 140750776631366) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 8265105201110486532124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1504262754050555918) (lf 1130511268676403222) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7986896979) (lf 6789077437138304417806) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516339626131) (lf 900827139535339566) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 8265006131814288850990) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 891803996086911014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210015244632126) (lf 1153022669743390742) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1269907) (lf 963880284506996808) (lf 1269907) (lf 1269907)) (node (lf 864795044384964764) (lf 7896161332227578953792) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589652176) (lf 1098986071620747332) (lf 140752589652176) (lf 140752589652176)) (node (lf 3162411) (lf 134153707094086) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3162487) (lf 134148203937840) (lf 11074183301)) (node (lf 15772000427) (lf 963853888912982040) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 738675560569667598) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 882780298319101960) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 864776894858919964) (lf 1062977062656868440) (lf 95118293049483)) (node (lf 1482805) (lf 7822230229749414133804) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 140747891458070) (lf 7718232147) (lf 7718232147)) (node (lf 16443416757) (lf 1153029266276384782) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957683957892) (lf 107214463926324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 7379517383576880857140) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 140748629696550) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 129753378816036) (lf 3187075) (lf 3187075))) (node (node (lf 19193643022) (lf 963886879429279828) (lf 19193643022) (lf 19193643022)) (node (lf 17114325175) (lf 1008922871206674508) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1098987171132375110) (lf 1892515) (lf 1892515)) (node (lf 3211577) (lf 130857453863016) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 1071957873766629432) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 9371720694350722990108) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 1107970730014720014) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906668716) (lf 891787498916200456) (lf 15906668716) (lf 15906668716))) (node (node (lf 9597722761) (lf 1144000075715338268) (lf 9597722761) (lf 9597722761)) (node (lf 134702591025301) (lf 900814488574951468) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 15570526312) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 129752305074196) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782161559) (lf 100060658950198) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 963869282075770932) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 138004682096688) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 13959299120) (lf 3178765) (lf 3178765))) (node (node (lf 12148121765) (lf 6346382606463792283672) (lf 12148121765) (lf 12148121765)) (node (lf 565315) (lf 137997836484616) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1130538760359821392) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 9076626836764408348708) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 936839987864404006) (lf 1138823)) (node (lf 12282290311) (lf 7379481339386699038744) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276495052932) (lf 140747891343368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 900803493189935128) (lf 8781695121958818873412) (lf 110511187370119)) (node (lf 91277957943850287122169894) (lf 7896071240443822080028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 1098963531162615828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 90169349013516) (lf 7449944145) (lf 7449944145))) (node (node (lf 29139004465171) (lf 1008900880973791267) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 8264952088618760306734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 1130533259848810532) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753999036600) (lf 6789140491931134230550) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10330573011789929414664) (lf 963875879145463872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094074925) (lf 8265105215404137693238) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 891820488761327684) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178789) (lf 13154058308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 140750642249776) (lf 2483134469)) (node (lf 101166211170440) (lf 8264961083723387158552) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453701) (lf 1044920335097200652) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 9127198728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624254603) (lf 1143997876692082712) (lf 8781713137456840015942) (lf 13624254603)) (node (lf 4362477613) (lf 6715398563727063498796) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 1130517865746268182) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 108861181181966) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339658901) (lf 1008901980485607470) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542169) (lf 8265042160611307880494) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603593) (lf 91269867700262) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358887647) (lf 1153035863883120662) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1279072875734867988) (lf 1144024264971190339) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 532543) (lf 9371909865326282195008) (lf 532543) (lf 532543)) (node (lf 843843) (lf 140750642962500) (lf 843843) (lf 843843)) (node (lf 3457325) (lf 127557308317776) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3342711) (lf 1071984262045827120) (lf 1105927)) (node (lf 26941055131661) (lf 9371900836136794882072) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333810761) (lf 828747553117241358) (lf 57730333810761) (lf 57730333810761)) (node (lf 893035) (lf 1044909887320358920) (lf 893035) (lf 893035))) (node (node (lf 95118293049477) (lf 89620667269148) (lf 1099008059235991640) (lf 95118293049477)) (node (lf 64324987412501) (lf 7084369473998944649260) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 16845684774) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386390102) (lf 8781695092272004923406) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5838675991) (lf 1008905279020367907) (lf 5838675991) (lf 5838675991)) (node (lf 1515701) (lf 9371765743541136310324) (lf 1515701) (lf 1515701)) (node (lf 1810635) (lf 138001863180336) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 11140464678) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 1008922871206674499) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 8265105231896812109908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 140750777180230) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 130857722298476) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8707755023276515573828) (lf 11208351879)) (node (lf 130303739076749) (lf 783712102170083356) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 747682760227078164) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1040495) (lf 1153030365385375752) (lf 1040495) (lf 1040495))) (node (node (lf 9530605704) (lf 878297596391964716) (lf 9530605704) (lf 9530605704)) (node (lf 6936804533563976614036) (lf 9371846803936382615596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 16846274670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323415) (lf 17181081620) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963853893275631750) (lf 963877534855512118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564851) (lf 8265105214304626065460) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 17181138992) (lf 794717) (lf 794717)) (node (lf 3162391) (lf 15972810800) (lf 3162391) (lf 3162391))) (node (node (lf 15369412773) (lf 7379400274593406222360) (lf 15369412773) (lf 15369412773)) (node (lf 1614019) (lf 1130511267736879112) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 130852286480472) (lf 15638241477) (lf 15638241477)) (node (lf 3440973) (lf 1153029267752779812) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 1098968476817227812) (lf 90119)) (node (lf 8412526040113556504708) (lf 6420241640352802766872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 85221278679048) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 138005219033176) (lf 16443547845) (lf 16443547845))) (node (node (lf 7305658333200028598407) (lf 734172511369134104) (lf 936856480538820676) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 7379508363183486566428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 1130504671472320532) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 1044909887320686600) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13959790728) (lf 864785697394393132) (lf 13959790728) (lf 13959790728)) (node (lf 9002857885867424645268) (lf 7896161321232462676012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 1130494776941264932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896681) (lf 1153055654958497812) (lf 16577896681) (lf 16577896681))) (node (node (lf 1253401) (lf 1144014369366499382) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 7896071254737473241142) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 1130517868027969592) (lf 761933) (lf 761933)) (node (lf 3391773) (lf 108863999754296) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3490139) (lf 8781695105466144456742) (lf 1335435)) (node (lf 8486322024707295297670) (lf 7084360455804573614104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839052807) (lf 738675560435449868) (lf 5839052807) (lf 5839052807)) (node (lf 16577798375) (lf 1108016360619688046) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 83567984533528) (lf 936857580050448454) (lf 110511187370117)) (node (lf 131403384971431) (lf 7896107269240841109532) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747471) (lf 738675561106538518) (lf 7449747471) (lf 7449747471)) (node (lf 7315529777) (lf 127552744914956) (lf 7315529777) (lf 7315529777))) (node (node (lf 29139004465157) (lf 1144021519279570988) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968320663) (lf 7822239238048180518958) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 1130538757407031332) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914994790492) (lf 82469278056470) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 828746454143238280) (lf 1144019869408149568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499741) (lf 7896107289032050409536) (lf 499741) (lf 499741)) (node (lf 141302345490641) (lf 138001863344196) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326245) (lf 135253084520516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 114355115524144) (lf 9463472261)) (node (lf 127555698196616) (lf 7896071238244798824472) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874311) (lf 1130537656284774412) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908937) (lf 9127526408) (lf 1908937) (lf 1908937))) (node (node (lf 42334217674763) (lf 783715955829489692) (lf 1098992666073038928) (lf 42334217674763)) (node (lf 12282405043) (lf 7895990184446622285868) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 1130533258909286422) (lf 6510223437) (lf 6510223437)) (node (lf 7852564533) (lf 8781388847497343172622) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339626117) (lf 864790095440904244) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 1144009971320061998) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332425) (lf 1130533259983028262) (lf 53332287332425) (lf 53332287332425)) (node (lf 9408965512754617893054) (lf 91270471270436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990878240020267148) (lf 117660831105100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516143) (lf 1144024264971223112) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 138001997561926) (lf 1925349) (lf 1925349)) (node (lf 3522863) (lf 15570108504) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 140753998102576) (lf 1543626759)) (node (lf 26941055082509) (lf 6715389547731715719196) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 936833944174329870) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 7674728314962298044424) (lf 7315497005) (lf 7315497005))) (node (node (lf 3154239499) (lf 963859940924637212) (lf 8781713156148537688168) (lf 3154239499)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 13154607172) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 9932505108) (lf 17114783987) (lf 17114783987))) (node (node (lf 5838659591) (lf 1144013269854871604) (lf 5838659591) (lf 5838659591)) (node (lf 1515673) (lf 8265006135112823734324) (lf 1515673) (lf 1515673)) (node (lf 2056415) (lf 10402594864) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 129753513033766) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 698139315229851656) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1130531063778312272) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 17181818990) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 91265371078694) (lf 548883)) (node (lf 10847144912193109418018) (lf 774702703892070424) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 1130533257969762312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455))) (node (node (lf 9740205143286557491204) (lf 783709902542848024) (lf 1044942872669519940) (lf 9740205143286557491204)) (node (lf 26941189349391) (lf 7084369465202851627036) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 1130512368053829652) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 1107960283043397640) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 900827139401121836) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 9371909854331165917228) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 882795697320525860) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577798329) (lf 114359276273686) (lf 16577798329) (lf 16577798329))) (node (node (lf 31337759301641) (lf 900827140743299136) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 7896107283534492270646) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1130533261190987832) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 129754720993336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 1107986671322202160) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 8264952076524132401176) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044231) (lf 828747552983023628) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 1108019659154571380) (lf 16040911047) (lf 16040911047))) (node (node (lf 1646729) (lf 963859940656201752) (lf 1044943972181147718) (lf 1646729)) (node (lf 1071952929991475342) (lf 1008892084881031196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1504262754050588742) (lf 85222217875478) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657384043480219696) (lf 1044912086343614476) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 86321931657363) (lf 900815587817930787) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 864786791067549742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 1130504672680280102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089087) (lf 7674674279463350894614) (lf 2089087) (lf 2089087))) (node (node (lf 101165338640520) (lf 109964249628744) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058221) (lf 963875879145537600) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 1130533261996294212) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260711) (lf 127556637229126) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 127550328864816) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8265042148516679974936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 698140415144149006) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 17180983304) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 819744752848519196) (lf 8781695128555888640080) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 7084360466799689891884) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1130537656955863062) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 1044913185855242254) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822122132367603810436) (lf 900827139937992756) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 9371909855430677545006) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438565960) (lf 1130537658029604902) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248821441) (lf 114360215797796) (lf 17248821441) (lf 17248821441))) (node (node (lf 157234323701774) (lf 139648916504652) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953575599) (lf 9371909869724328706120) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130533262130511942) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 16509747288) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 891813887195267128) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 7822194192156302082076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147913) (lf 1062934733740933134) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233580) (lf 8781532959386884407304) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222795) (lf 1008892084880957468) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 7896071249239915102252) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 13959913552) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783959) (lf 114359142055956) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 900819985864613942) (lf 118207768879251) (lf 118207768879251)) (node (lf 417835) (lf 7896107282434980642868) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 129752774836272) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 12348489776) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599370608674) (lf 1144037461594194016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441922744) (lf 747682759421771784) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 1130534362313244752) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 747687704002871332) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 7305793449980110340134) (lf 1204357)) (node (lf 12282355879) (lf 6641611576436974796824) (lf 12282355879) (lf 12282355879)) (node (lf 954873085387358340) (lf 1130537656016338952) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 1108013062084804712) (lf 7047274535) (lf 7047274535))) (node (node (lf 1122439) (lf 878301993096364056) (lf 1107993268392230980) (lf 1122439)) (node (lf 25841409253391) (lf 9371765730346996776988) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 1062934734143586324) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976937) (lf 1153049057083326472) (lf 7449976937) (lf 7449976937))) (node (node (lf 7748434236364146507923) (lf 963864884028997667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 7379508373079091216430) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 137999715860516) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248886969) (lf 135249997512726) (lf 17248886969) (lf 17248886969))) (node (node (lf 48929945329673) (lf 954868685058244672) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 1008906378532192310) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1107986673805738040) (lf 17114603743) (lf 17114603743)) (node (lf 3473695) (lf 17181376568) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 1044942872669356080) (lf 2483101701)) (node (lf 15637880997) (lf 819738700165857304) (lf 15637880997) (lf 15637880997)) (node (lf 8486466154191170060422) (lf 936833944040112140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 82472499068936) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 1008889885857701912) (lf 8707908146763358076998) (lf 2885787659)) (node (lf 35737416622125) (lf 9371909845535072895004) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 891797948437413910) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 9076473702282449567758) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 95668450983982) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 9371810776238875213870) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 1130512369261789222) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563640382) (lf 1153029266813255702) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269899) (lf 1008916274136809507) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 135253218738246) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3211639) (lf 135247849783344) (lf 13221666949)) (node (lf 11745452171) (lf 1008889885857775640) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 747682759824424974) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 891787497708060680) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246853) (lf 878307490923020316) (lf 1071984262045827160) (lf 10537246853)) (node (lf 31339638579237) (lf 7896017206044386557996) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151123) (lf 11007123492) (lf 5839151123) (lf 5839151123)) (node (lf 1103514964915290292) (lf 1153030365788028942) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957885309060) (lf 954862087988478004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703129) (lf 819754093328646196) (lf 106115288703129) (lf 106115288703129)) (node (lf 190221686292554) (lf 101165472088112) (lf 190221686292554) (lf 190221686292554)) (node (lf 3195139) (lf 130852890460196) (lf 3195139) (lf 3195139))) (node (node (lf 157234323701774) (lf 963886874261880899) (lf 157234323701774) (lf 157234323701774)) (node (lf 17114325167) (lf 1008923970718318668) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1130537660177088582) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 134155988795496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 7674737355146901635140) (lf 11208302727)) (node (lf 130303739125925) (lf 6641611578635998052380) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 1130538755930636302) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 14026924173) (lf 1144021518205829148) (lf 14026924173) (lf 14026924173)) (node (lf 103915996881045) (lf 7822320301741961707564) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 16846225512) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 130851816718356) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 954863187500105782) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548459) (lf 1008905279020564532) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 138005084799024) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 720944) (lf 3244301) (lf 3244301))) (node (node (lf 11611185285) (lf 6420169582758764707864) (lf 11611185285) (lf 11611185285)) (node (lf 581699) (lf 828747552714588168) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 127553751547992) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 1153022670682914852) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1062940778773020710) (lf 1204359)) (node (lf 15503646887) (lf 783709903146827800) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 698136016963354636) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1099008061853302892) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268778629) (lf 900809545872900120) (lf 1153049061109858372) (lf 10268778629)) (node (lf 91277957880799342247591950) (lf 8265006121918684200988) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939107644646129676) (lf 1130537656821645332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449944113) (lf 9395634188) (lf 7449944113) (lf 7449944113))) (node (node (lf 46731190509587) (lf 1008900885470511148) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 9371756733043346669614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753864818872) (lf 9076536757075279380502) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10330573028832560988180) (lf 963877535526600768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 9371909859828724056118) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401323098192) (lf 1130512371275055172) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195173) (lf 127556503011396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 108857557303344) (lf 4630618117)) (node (lf 127555698213028) (lf 9371765728147973521432) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166964805) (lf 1062934733606715404) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908967) (lf 101164197019656) (lf 1908967) (lf 1908967))) (node (node (lf 13624270987) (lf 1144021517937393688) (lf 1153052359779008582) (lf 13624270987)) (node (lf 1369129474381430828) (lf 7084333445201925619756) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 663625) (lf 85222218203158) (lf 663625) (lf 663625)) (node (lf 9224480056519836713138) (lf 129751902421006) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525703317) (lf 1144009973803499566) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405154423445291032) (lf 9371846805035894243374) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48934106603545) (lf 137999850078246) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358887615) (lf 1062931982679998486) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1279072875734867980) (lf 1144024269602144328) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8523358271) (lf 9371954901322555981888) (lf 8523358271) (lf 8523358271)) (node (lf 876611) (lf 140754334285892) (lf 876611) (lf 876611)) (node (lf 3359023) (lf 129756331606096) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 140753058463792) (lf 1006706695)) (node (lf 59926672416811) (lf 8265105198911463276568) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933703852041) (lf 1130504671069667342) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 7305739390291907379208) (lf 7315742765) (lf 7315742765))) (node (node (lf 774704907278172292) (lf 85767007789084) (lf 140753326932056) (lf 774704907278172292)) (node (lf 31339638464533) (lf 7379517379178834346028) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1269808) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390070) (lf 1153049057485979662) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447000599) (lf 1008905283517022260) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 7379562419573154644020) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 108862053597232) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 107763280150566) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 1008922877850550356) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 9371909876321398472788) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 140754334302278) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 8781541999571487998020) (lf 13355835527)) (node (lf 846771849111306380) (lf 7822203199355556839452) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044949476249747592) (lf 1130494775867523092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735087) (lf 936823495189987336) (lf 8523735087) (lf 8523735087))) (node (node (lf 114358739894408) (lf 810742501865848876) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424759972) (lf 954857684640301100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 16846323828) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310323383) (lf 828743699055116308) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386017198226) (lf 1008906383028650038) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564843) (lf 9371909858729212428340) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 882806692436803640) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 16375513136) (lf 3277079) (lf 3277079))) (node (node (lf 15369281669) (lf 702645109854011416) (lf 15369281669) (lf 15369281669)) (node (lf 1630403) (lf 891797947497889800) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 138004682096728) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 891802892078989348) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548871) (lf 3539279) (lf 1107975676206186532) (lf 548871)) (node (lf 1368103) (lf 6715389545532692463640) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 137997836812296) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 17181139032) (lf 16443547813) (lf 16443547813))) (node (node (lf 1122313) (lf 878287699444989976) (lf 8560226106682844512324) (lf 1122313)) (node (lf 1062952877763625100) (lf 810733699934355484) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128656485138570) (lf 882790749048438804) (lf 128656485138570) (lf 128656485138570)) (node (lf 140203773452463) (lf 1062924286098604040) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 900814488306286627) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 90170355744804) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896633) (lf 10066722838) (lf 16577896633) (lf 16577896633))) (node (node (lf 13745439023113) (lf 1144021519950659638) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 8265006136212335362102) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 101165472350264) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 114361557975096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3539291) (lf 882806686598234160) (lf 1597579)) (node (lf 12416508069) (lf 7379508360984463310872) (lf 12416508069) (lf 12416508069)) (node (lf 56630687883271) (lf 747682759690207244) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257863) (lf 1130538762373087342) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490004101) (lf 107212584878104) (lf 8560226107782356140102) (lf 13490004101)) (node (lf 131403384938639) (lf 8265042150715703230492) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698375) (lf 1130493676490096662) (lf 7449698375) (lf 7449698375)) (node (lf 7047094321) (lf 129751768203276) (lf 7047094321) (lf 7047094321))) (node (node (lf 46731190509573) (lf 810743601377476654) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 7896026214343152943150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 140748495478820) (lf 118211661586583) (lf 118211661586583)) (node (lf 208914994790460) (lf 1062931982679670806) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84122707067016) (lf 1144019866924638272) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 8265042170506912530496) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 1044942876092203076) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 17181474884) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 1044949469739221040) (lf 10000343173)) (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1107970729880502284) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 127552476479496) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888517) (lf 783712101566103580) (lf 1107999865461997648) (lf 24740957888517)) (node (lf 12148170899) (lf 8264925065921484406828) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1071941933532561430) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 6789149494732342476814) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525670533) (lf 878307492533633076) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 8265096203806836424750) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332377) (lf 1071947981182058534) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067233) (lf 11006246948) (lf 17249067233) (lf 17249067233))) (node (node (lf 990895282651873428) (lf 123156241842252) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 8265096218100487585864) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1044943975603830854) (lf 1990885) (lf 1990885)) (node (lf 3211569) (lf 15838576728) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 7305793459875714990136) (lf 2617368583)) (node (lf 59926672416805) (lf 7084324429206577840156) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 85221681332238) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 882780299661443080) (lf 7315497005) (lf 7315497005))) (node (node (lf 3154239495) (lf 963856087936163868) (lf 1153051262549065832) (lf 3154239495)) (node (lf 93091568025196665124454420) (lf 7379562415175108132908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369477) (lf 16845930564) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880279) (lf 101165002326036) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1144021519816441908) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 9371810779537410097204) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 16845045808) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 130853024677926) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 1144031964036055126) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 10402988040) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1062963871671484496) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 135256305746036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 1044926379994775590) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 7895981166252251250712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 1071941932593037320) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 1071984265065775208) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188989885655097350) (lf 810737553325326360) (lf 1062957271447437380) (lf 1188989885655097350)) (node (lf 26941189316623) (lf 7379517370382741323804) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 936833944576983060) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663150) (lf 140746615881736) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14161191059) (lf 94568939356204) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 9371954890327439704108) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (node (lf 17248985321) (lf 10067050518) (lf 17248985321) (lf 17248985321))) (node (node (lf 48929945346057) (lf 105564055633984) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 8265042165009354391606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1071957876786708536) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 130854232637496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3490145) (lf 891820483057057840) (lf 1089541)) (node (lf 15637880999) (lf 9371756720948718764056) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575462789314) (lf 882790748511567884) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 140753864188020) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490135177) (lf 963853888912908312) (lf 1062958370959065158) (lf 13490135177)) (node (lf 1071961176664260750) (lf 1144000075715411996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1504246260973486094) (lf 137998776008726) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986913395) (lf 8781695091172493295628) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 900815593925050414) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 7822284274044454305838) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 882796796832153638) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210015244697710) (lf 828744800714293270) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 101165338624136) (lf 954873083104755784) (lf 101165338624136) (lf 101165338624136)) (node (lf 12685058205) (lf 1008911876090331200) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 1071964473856475204) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 129755660517446) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 129749620555824) (lf 11074117765)) (node (lf 11745468587) (lf 9371846792941266337816) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 1130485979371716622) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 1153011673687425032) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537246859) (lf 819740898585133084) (lf 8781713142954398154832) (lf 10537246859)) (node (lf 16308920467) (lf 7379508371979579588652) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 1107970730551590934) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 140747018207246) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309074) (lf 98966985867316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515703) (lf 9371954891426951331886) (lf 1515703) (lf 1515703)) (node (lf 12691760790363645214744) (lf 1107976778201088038) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304291655872) (lf 11006574628) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 19193315342) (lf 139646433067075) (lf 19193315342) (lf 19193315342)) (node (lf 17114341567) (lf 9371954905720602493000) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1071965573368102982) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 2097240) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 936849883469054008) (lf 4765048839)) (node (lf 90673421184014633310388236) (lf 7895981168451274506268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035269) (lf 1071941932995690510) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906717868) (lf 1153029265873731592) (lf 15906717868) (lf 15906717868))) (node (node (lf 11745222791) (lf 1008913529384468508) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 8265006130714777223212) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 1269848) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783927) (lf 9932832788) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834823) (lf 900827140072210486) (lf 100615582834823) (lf 100615582834823)) (node (lf 1414164371881738282) (lf 8265042163909842763828) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2056395) (lf 138004547862576) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 13153894448) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923200854310916) (lf 1144037459110920259) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441906360) (lf 1130494775062216712) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1098992668690514000) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 90165859450916) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 882796792335859750) (lf 1335429)) (node (lf 11745419399) (lf 6715398552731947221016) (lf 11745419399) (lf 11745419399)) (node (lf 1026930679425286276) (lf 1107970729612066824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 1130538761970434152) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004103) (lf 864780748853870616) (lf 140750642413636) (lf 13490004103)) (node (lf 34637770711055) (lf 7379562406379015110684) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 1130533258775068692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976913) (lf 1153055654153191432) (lf 7449976913) (lf 7449976913))) (node (node (lf 1220629) (lf 963864889196724268) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 810743595539005486) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 1044925283906158628) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753999134904) (lf 17181098006) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 48932092846101) (lf 954868679756505152) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575901) (lf 1144014369366573110) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 1130538758749208632) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 1062957271447273520) (lf 4630585349)) (node (lf 15637717129) (lf 7822239225953552613400) (lf 15637717129) (lf 15637717129)) (node (lf 1035945575395639430) (lf 85221547114508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 7674521149379438624776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 1008913529116033048) (lf 8781695123058330501190) (lf 5033271307)) (node (lf 3288719405) (lf 9371954881531346681884) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 1130512368188047382) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 1153003977508569102) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 107214061273134) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813337) (lf 900815588086579246) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 936839992360697894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953199) (lf 1153030366324899862) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286173) (lf 1008916274136809539) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 9371900858127027437632) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 1107993270875504708) (lf 827427) (lf 827427)) (node (lf 3375405) (lf 17181491270) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 17180590128) (lf 13221798021)) (node (lf 15772016811) (lf 1143997876692156440) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 1130494775464869902) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 936823494652854280) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988677) (lf 900805692213452828) (lf 140753058463832) (lf 11610988677)) (node (lf 64325255864371) (lf 8264952087519248678956) (lf 64325255864371) (lf 64325255864371)) (node (lf 102158438002440724053245970) (lf 16845668388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1062927584633487374) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 963869287243235380) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 7896026217641687826484) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 138001057775664) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 135250937036836) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 963886881576763476) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1144031961552699468) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1107994370387132486) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 135255500439656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 891820484265033796) (lf 13355786375)) (node (lf 103915460010125) (lf 7084333436405832597532) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747652) (lf 738675560972320788) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 909419) (lf 8707754990291166740488) (lf 909419) (lf 909419))) (node (node (lf 14026924169) (lf 783720896249823267) (lf 14026924169) (lf 14026924169)) (node (lf 134702859460757) (lf 7896107278036934131756) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 15838961772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310421719) (lf 134150351650836) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145159) (lf 954863182198366262) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 1144013269854945332) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 135250333057072) (lf 6510321749) (lf 6510321749)) (node (lf 3522835) (lf 15570108464) (lf 3522835) (lf 3522835))) (node (node (lf 15369347237) (lf 6715317487938654404632) (lf 15369347237) (lf 15369347237)) (node (lf 614467) (lf 1130504670667014152) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 138004279394392) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 7305793448880598712356) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1098969576328855590) (lf 1335431)) (node (lf 15503515783) (lf 8264925054926368129048) (lf 15503515783) (lf 15503515783)) (node (lf 5839069255) (lf 698139315498287116) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 1130537662727225452) (lf 7986798631) (lf 7986798631))) (node (node (lf 1122437) (lf 900803493190197272) (lf 8781713136357328388164) (lf 1122437)) (node (lf 91277957943850287122169870) (lf 9371810766343270563868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436432399) (lf 1130538756333289492) (lf 5436432399) (lf 5436432399)) (node (lf 7449747505) (lf 107761535320076) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004497941) (lf 1008900880973979692) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 7084369475098456277038) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788998) (lf 1130534359360454692) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089211) (lf 747680004737122326) (lf 2089211) (lf 2089211))) (node (node (lf 84122774184073) (lf 1008911876090232867) (lf 84122774184073) (lf 84122774184073)) (node (lf 499765) (lf 9371954895824997842998) (lf 499765) (lf 499765)) (node (lf 193520556802136) (lf 936856485035114564) (lf 193520556802136) (lf 193520556802136)) (node (lf 3227941) (lf 129755526299716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 1044943972181000240) (lf 2483200005)) (node (lf 127554490237064) (lf 7379562404179991855128) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259987013) (lf 1071941932861472780) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 107761266884616) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 774708756574732316) (lf 1153055658313941062) (lf 7453250302387237781643)) (node (lf 1466419) (lf 7379481350381815316524) (lf 1466419) (lf 1466419)) (node (lf 794705) (lf 137998776336406) (lf 794705) (lf 794705)) (node (lf 2007157) (lf 130851414065166) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 1144009971319988270) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 954858784151928878) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 1044926383417786406) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099734106334) (lf 140747555405846) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10478164998020038557708) (lf 116553870311491) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4228309039) (lf 954873077803089992) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 936857584546742342) (lf 942147) (lf 942147)) (node (lf 3408175) (lf 130855843250256) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1071986461069115440) (lf 1543577607)) (node (lf 24741897609229) (lf 9371954879332323426328) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 882790748645785614) (lf 57729796874249) (lf 57729796874249)) (node (lf 893029) (lf 7674674271766769500168) (lf 893029) (lf 893029))) (node (node (lf 1171471) (lf 107212853313564) (lf 1108016358136594520) (lf 1171471)) (node (lf 64325255864357) (lf 819749695282135084) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 2056240) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386258998) (lf 82473304375316) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3691175955) (lf 1008905279020490804) (lf 3691175955) (lf 3691175955)) (node (lf 12953526425) (lf 864790089602433076) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 138001997414448) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 114360350015526) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 1144030864524427348) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 9371954912317672259668) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 114359611883600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 135255768875116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 98966985793588) (lf 9002902928456405270596) (lf 11208417415)) (node (lf 1062952877763674276) (lf 8264925057125391384604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044949476249731208) (lf 85222083657748) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 909359) (lf 8560226073697495678984) (lf 909359) (lf 909359))) (node (node (lf 114358739894408) (lf 810742495423397932) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424759956) (lf 963864884029259820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319253) (lf 16846340214) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310192311) (lf 81369766428692) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026202252887867526) (lf 1008906378532118582) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 9371954894725486215220) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1130511270958104632) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 16509747248) (lf 3326231) (lf 3326231))) (node (node (lf 99517413499013) (lf 7895909108658213191704) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1130512367248523272) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 134150821412952) (lf 16443613413) (lf 16443613413)) (node (lf 3490125) (lf 1153030367264423972) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p32602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8e8fe87e88dbf1b8c2dc86dea4d300dc8fa526783b6187c18b8210a4cb076c3108210a4c70a3c1075261851203c292fc3f50c3a144c214525d908218ea92dc8290f5d49662f1863aa4af18ac38085d50d2549568f6883aa4a70a4410751f587e617c4277840c8a6b0ff423391f48a6714cc2b085348d73020c35c525189b214c2927c6b50c0a177a926c4f10819447e1fd911ea4870c5c921524b8c3a14742145249a45e018c420876f811a0cbe414876e865b0cb41bd832ea3bf07648ef524383b6490a923c015002205e2922c01102f5490e30a806b042110be1fe842e8efb076c0838189061a08440b487ad108a1df2920c07d08650c1637686ef02f90c061828373060148fe398923da20e074291dc58b2473164c2d55237827a163c28352358b821b6c41b886110a906060c08ee7032a3e220c0c19303323bba0bec181003a05f28e8c3bb23a148ce9198eef1f1206247875233a4663b9c0c88edea467065c0c58f088ce7042c0a5466f8ce61714337523190d61eee42687baa45f184c31d522d84920a7a915c6090409219614f886510ce1efa914c3d1064d412e085817aa0931c7c34741ef83b200ec13581eea08f41248258695208d47ce1b791f310c5489e09a9218a44b078c112c6330449488e3a685b0a4430f348bd521f87f6162c20d45b386c20fb22d8c5b30aae16c290ec87d0fb70dbc3f387daa43721dc3e7c85d0f9d48662c783e2839306c40e452178e7a0f3434544db89b61af2427c861109d485639b8688a4270794128802ca4230c3c108520f879a0f92906c2890d19482e1fa806f085148263d08851908a2142903c377071209f2902c0550299480e0f1862f0bbd4806348876aa3ff022c3cec79d23fb21843b651fb8d2220ea8fcc08b0fdf1fbc42f876aa3ef093c1544d939b260b7464e480d90ba20328fac04b08311aee2ef87210d7615ca8f9c8730fa947c61dc83da8ec321943b0882d0b3d47be1cc872688170fcc20551ed90be1fba8f5c1d903dd47a6154868ca3cf085c34651e5873e1c9a35bc7210d6d478e1f985e708a2102a8f0c7750f3d1ade35b8572a3bf0b742f4803f03e147762f384550c7547468e8859ea3b71c7c2cb86ff0e8147661e0815903a1475e1e280eb03a546d61dc91b4a3ab0e8c333872aa3a716848e8c3df239f20bc41887e2a39716548e551cd8aee15142cd48498b0a198442451cb8e3e1d2c1f7c3cf0e8505562cf84f30375053e0a7801502a90fb61f7837107d91d5e02a84148eab003c3ab87548ca7194c2434437810210da8e4c71f0dca1d042b086bca38f168439991c5a20a20aa3c0c85d0f0110de1fe852b0c6210da8e1c3d50e8947062fd8412a37f17a40f7519b800e00048cd51bd859a0e3a8ddc6d30e3146e61fe84690c4e10d28dbc2c5065146d61cc83dea367468c3e951b1821605fa3a2c71f0e8946be1fd81e100ae00b28d6c4e50a9d46ae232919ea35331c46378572a34f468c41e51a58c12015c20b47eb90521faa8d1c8610f394686234919f8c4e46628cec10d071d1e9602982f902a11d7e3af87a4817f06d405f519b8bce18ec8b0840c9037211440d443187fa10c28ccc3fd0865465e31691898c6a0aaa35cc3fd23110bae17586070d721b528c0c375055d1e3e8c0878ea32b19d41575193895e46463b28794a31f20ac2d0511d804605e2402d11d100946363268688a31745bc43151898c6a10ca8c3c1e3044946160858178a3070ec40e3480190024606439882aa2ff051c09a802ca2fb04c40a0802ca2f7093c15741c78b1e071a8bcc139005945de1fe8436a2eb204c2d0517387fa18d421b517183c618d4112485787560faa3bac8570ee945a60d89168a2df21cc4004779908a1de28b6c8610fd1203e439880ea2d71e1441647658eca20123dcc8670f71204e88b882c8ec71d8c4095169875607228b3c7eb10521e8a8b2c3a92285458e127913aa2c31fa4430883ca2bf454c423c64d0cd51aae42386aaa2bb1f2442e8868a2b718ac34451599fa21a647e95157849e0aaa8aac5cf0baa1a228a9c5c30b8a1a228a8c76710d921c606086592285211e4388873108d212e3b2884aa26b0e8489a514fa20a218a397c67b0e5d45361d483e4a2970d7c1f2514986aa43fa8a3c1e503ce0e3a8a2c3bd0cf645068a083dca287093c1415141a1ee1cca87cc67b21f144fe89583dca27b1f843c2c8670f091ece89583da8ea71d4c3d9824ca27707cc1d6827ca2730ffc2008572a26f0ff43168081086544d62c491338cc61caa898c2c5225f093c1d6838ea25b16240dd512ba22e1f82894c3af02760f8a893c1c9038a0ebc0a85125869a06b2891c5890e5144860a181aea23f181420c47a78f361a4642f87a68d1f1a3c2e686908fcb21f41ed87698ed21f923e2c7690f8920d63a988350b81447642688788f8321343e047bd90e61ef288dc10b0059446626c850690931aac3958849222f219c432511587760f7c0e991138fbe4446439878ea21f19ec886c3c922171ccc884c1d3220f21ec3cbc8310f2d44164398870a2070304141510186a643fe1d383e4a1fb0ebc17e50fb875a09fa87cc3bd0e660f7c87bc87110e61f7a3b3c7670f1543d625f85a0838f06c409e81c687c706c40e343e187c60d9c1f050f38afa0e5c0dd50f187760742877c0af035d43b619c83b707c1) (ReplayFast.packedGroup 6 0xb8c044934f8f3a07c295dc5f525754d36408851ea697014420a53498bd24c529a3c60900ae106a9a2c0bb0ca54d0e01b808ca6831134917533f80624cf602e808aa677015c20c525d865e497299cc463250d4cde2fa9300a66b17ec2379286a23f015488f5333881a102c2bf84cf09361ff43eb53318be64c5298cc5fb2631494e30d9252a65f020c8d5532d8c3620a2993c2df264d4cae040919ea65317d4205531b8c4e4c6a98fc61b00624c7a993c5f303e14c96162832aa36746cc19e53238e261422990c61b00c24c7e14c931d81164804107531b88d2490298cc465082d4c5e3a8877301994c5601d826523d54c4e02082dd03e14c46035830d25594c3e4068808a60b010c21f930503e14c3616283d106554c2e2ab8530a6130eb48a1530782da0452982d1a3107a48ba981c5610b551d7e02185f526020b743f6875f03e14c06278840ca5fb115497e52ff8a2a110c21452fd8bea47ac8b3840ca5f70ea41f292f986fa0a0a90ed21d0e694bde8d181f0a5eb01dc94b52bb808610340f884e525754bce03092aaa5e30a9c977c62f230d4aa603692a8a5db0d241f252eb87960f9a974c59f0eb220b2973c2c505f5095e12b85dea5cb140420d52e38b9a19a2970c62324d54b7e2818150a5bb0f4c1c75291a4be144c94852db8f0a43ca96cc62d22ed4b5e2c58504a5ab0644188851714714b4e2f3863aa5a320ec91752cf8c9a209a966d16d107a477209bc13702294b2e2f2863aa37f00f48df52c98be21032961c15b02b22e32958c04b254f17ec20b529987560f8a948c7f11036154293fc2bb21f1447e280911ea49f01dc218443580ee10d27f9cd0f1a2215ca78dcf1b062e3fca78ec30d061e3c72925c07302f51de63bc8f4ca493019c95351e38c2a083a8dfc48f23c5449e30084169ffb0f441944ec5819e00b2439c74d07d9219e311918c90c316341d781c890bf1d1c2d841c58b1a071242ec4a309423b123bcc7791ffa10ec7fc4779889e110c7fb400f8ef2003a42cc70f07d910d6313843482ab15f40aa484da2724ac2422c44d2491210e0d89126907301bc948483188924a8a417c05d254d191e18786469053018493145b780d616da413c3fb249d2096037927e90470fd4925482180de4a6240fc1d9237d07b60ec81ec83d707640f541f183b207c2204c3f30811084e0ed82128417076c105442987ea10a2107c1db041d08360ed820c8fcf115496141098fce04223ccc7e70f311e363f3878c8eef20c43bb47ff906220ba3eec8310ffd1d763ee875c8ee31f743b8475b90521d6a3f9c8290fe5192e426864a8ffb21343fe47c990ba1f223acc8670eb10dbe433836e8ff3219c3fc47b590e61ed23e5c8730f9520764228858849b2184126475190be1d42325c8430c95170641c85c08aab209c2aa4809904215523ebc8230aa91ed640e85548eef20942aa4759903e155226bc80909ad0dbe3eb836e849b1ed412641098eee0422007c759001d1d463a8800e8eb71d6c007475d8eba003a963c5d50cd54a3e0d8928ea58b18b4217526580de4992939c44b24e549061fe9240a457078491544db8e42136a0f7c5ef03dd194e1ff86528eaf0fec3ab514d879a45321f7c71f07dd47061fd91c0822b06cc08a46bd8e421af239fc71f0e7d1d0638f87408e871c7c3a1448787fe121a0e1c1b1038507160d881c4839706c40e5420583c2081220ac3fb0829106e1fd841a8caf1c8c32b443587fa10d2168c1e705a1138e20084e2a2470e94891441787f6105a209c3fb082520de3188836a3b70f4c8ed5171810645c28d2c3fb23494ad61c1837d06514ace26c852c85db115495a42118c2a076c9598210850f0bb41c7428185020dd4143524d88aa4932961c04124994b0603b92bf8c5a4662898c601250d1f661e891308f171e2c1b788310fb14af63178688a5770b4c0a847b18fba1ec295cc5590a594ade2cb91c2a56b01048ee916124994ace8fd863aa49b0fcc2f3924ca5530fd495452b18d6e15cc08984e2a2e7020c8b952af8bfe19a2206c3f308194ab60ed8210844b01fc0f1832504494aae019819501194aa628a8428a4a7076c92952a78c2a498a952c07d22ed4a8e2f2922ea42b193490a52a18c9e15ca93dc64d0cd149c690080888a5314a493d485b8c4e10e48cc483787fa020429584348efb01ac3be477f8c4e10ce1fe80770865191e030861f24e1002e30b86470dc2215442d88610fba20dc3bf85c1001605a294fc02301e116be2ca85ae8fab21cc3ea836ea53b190c2ef526383b6498a948c51525214a6e2fb8846a5230fd4310929125330c34932529787fa189c2368432a4e3024435786e124e21ec2286c6f50659142628485590a194a160379284a52b0ea413e52938dea14ca20cc3fb08314a4692d8428a51f163c0e2528d8b8a1a32945c5690ac614b2944c37505511dee42f877a8b6f16dc2da830d04214a1e1fd8051082d4a1692f925b0123076c048528385e6053a940c5d10ba600b293fc3f5062e492c932925ba4b61fca93ec3fd0bee01442328416a4f714942b9527982e606b293bc68924eb1b942ef527380c6497a938c7dd10b549be43088370b81214e42f88528007000c0b4521183b60184048c61f2421023e0478001012149b61f98037081949ae326868ca36306848d851fd8f0a1e423f4c257071d)) (q (ReplayFast.packedGroup 6 0x23ee1bb83890506527c6a18c3d0cea06d41fd83fd1b56372c01e862100de23ec68c82650bea47ac64a879a91f7350c1fe8dcb00de18841fd8dab007a17240da820511f6382c11b8c0b0882022c3b58c958d2231b6931820f24c231b247dcd4307fa372c037862107f636ac01e838903620dfc21f85e7192a528c3f587f3081a102c8df84290afe122c2678759100612c406f828f0552232406588faa9471ebc92486a718da03dc6f34c9587f636ac1fe8dcb087e18e46a1806f007a302c12182ef05e2022c64a8e1d0eda45b4964549f836606d40f1802d07f60ff4a4f8c3d1b56372c01e94a31a3208a41158c0b1c161164a52c0630c26179c92e808aa9470fec6d5803d04ca5276a518e0b07f636ac2fa803d07fa372c1188c0b08825272a51c3fd1b960fec6d5843f103e24343d180ad065e302ca50c0630115527ea4d82670cc22442a4ec06326e5526e1fd949b04d2244424a8d0d04561a8c6d3549b984a08ac3518c3aa93306cc0da88fb11f200b2a4bc267184952560ad81cea927032c0de5491842a0d34121548582860d640d54789896e15e406581bd0f125212a47c6010bfe140aa46c57b227e1caaa45c1e503c60aa2a44c57d22b951c617c9470a90f095415754858af25062a41c47f08f2189c8bb54818eca2052a3fc5690ac614c2a3ec1d304e71e3c2cf426f84e60da4137547b8c9e121aa3cc58d0b5913ee267853d09f551de15b867d20bd51d609d8300a8e7175436a54718c0e0812a37c217047551b61a6821b047551ae1ea82b18dda165c3a042ad85620df41565469827a4a3aa1fc3af287d519e31c8244a8cb02a412251d58af24f1c8ea54638eee21b4a065461899e1ed2a2fc215065951769fd872aa88b1bfca22545b827a1412a2cc21528af4ad415544e789ce1ed2355c66305761aaaa2ac1710359514e2fe8204a8a312e4355544f8b1a44a287bd0f728090fa61e7874b07d151361e682aaa8970f3c1f2514b879a452aa11c363284550de1e486d9286d51262c6874b28810fa61d3835507d10a7e12480eb053d5056a0a8868a88f19f4a21544582e60caaa21c3c90e6551062ca85ac87df165c1f7543f8276070a3e2c29f0f8a12c29e7c117279d45261e69148a87b0f2c1f2543b8b0a1caa138c24904e150e618f807f2309486e90d8734a86f059c39a910703a916be3a585aea32b037c8ca47b78faa1edc13654358cc650061e49400a8670d5c1f454318dde1d023e6c36f0f9a0c623e1c7970f8550be2c5939ca4330eac90c542d842a0aaaa15d1352853218c882942787864f6aa12c37506e20dcc10a82ab0e6e0ca2a11c3ab07d150862ca87470b59507e2c291d4a83b0814a0dc6070e3145e60548365035a03ec0d7810b00f203b48bc54198902126aa0bc0a906b206ba355c3bd0d555006395940110c5505640684faa827088491454118d7e448aa07c3bd0e614bb61e592ec90e70d8c439540d873e1b1c394540b83e60b1c17d480b899e202aa04c863220a5012405c4fb101612043da53ff81ae4ffaa03c24f07aa0abaa02c3c927b5500e0f982faa80344149ed53ff81a200b29fec1f304754fee3bb886ca7cf0b049f353f98cc24fde1ed93f5a2561caa355c67b0d554fce3308726a7e3198424093ef8e561f763ee8496a7db1b6418d93eba4361cc29f4c481092d4f9e36382e4a7cb198424b42e5873e0b9439453e38f9e1e4a9f0c605082d4f661d893d8a7bf16542d553dd89ba04529edc67b0e654f662c69390a7af0d7c04c81aca7ab0e942c486590e554f4e09d82fea7a307cc17e47c989b214ba173c7c905cd4f3e35f82fea79b120425853cb822e0c029e4c14305fd1c963308724a717171c9c553c790da1ffc2cd53c581d607529e1c3cf0e920faa9e0c08123091aae3558732a77f0f2c1a583e4a77b198c89a93bba46209b29dcc7c105354ede36c82c124394ed61e5834b07d144261e491090e614ece318842e900b201425653b189024eba8aec11f03750b968ae82e4a75f1ccc40284b0a75b0e0c13f53ab87ca0df413f53a982920f8a9d3c77710f5425640684f6880b101429d9094a74b0f341f553a38db21cc29d0c74d27354e7e16c87d4a73b164c2d6539b8b1616b29ccc35f07d94e5e3a685b28f8b1f1440347898ffa1e229cac63108651f763ee886ca72721ac3fe849aa72303640e4538f84fa4e361298668a717175433450ff87960cfc87f538982ae1b5c1955387842a0aa29c2c58d22d14e0e2c681c8a7030204218537f87960d241f447ef80c2112c310808d0fde10a29bec5f526294dee0cf904a886b11b421a51b3a64e0b7c8d9537980ba02229bbc19326261e74047484d80864c9c8b391f489ff156427f884c838301340a981b1038215ca94fc50f253d446e03c911aa6eb18841075373a3fe4c529b8c32f011d043608682d0a5e301ec978536f82ce49929b6c289253f01e494f8182a6d702e40785369821e052a9b3c03523fe4d229b2c2a701e14d8e0cc808ea6c316543a0535f80fa4afa926c03325561b8c92652c989ea4b229aec03710891f5e3b287d6a6b7185431d53598c2a47729abc0b304164d560af8754852f17a401a861500ba1db43b591a30d22207c0f8882f23c64ab4160839b052a0a5c138c7d50f6e09c2906d20d041d4d4e0198457260107ae16e81eaa677182499d53518be6) (ReplayFast.packedGroup 6 0x307c02a867297eb06d40d991af184a17a434e922f0d4e30fc6188c3517cb118c95f43218c022fd45f2832097eb06d40d991af0c021a744238d1c97cb17a49a491a71ad90c869a493670d3a1e8c0318061065e19b4190864d1b9d016666e80590009183e307862f0c56353a307ce250c66351a190cbf50c5a18c471242f380c610a202cc0590eda0cbc8b688411836477202ccbe50c1e179c02c916d107a1a748ee8d6d245e183430a82f317ea30c46e78dd71a664cfc19092f118c52fd60da8bf51a9e38946239365267e31ca5fac43717ea48546f78cc697eb37bc66942f39b1e365490a8d9880b300dc2f384030fce10348fa84e519c2023c045818500b201840d88d4b250631ea02cc08b00c6023c0c78185036606d40f1822705e6322c02c8e1885e706c4a1c814f05e6332a5f6c1b30362014c0a64be58c1e2f8c5fa8be50c2a2fb41138be926921e8c3f58c1a97cb00f42f381b3036218ec176883d17ca45b48d1840d23ea4df42728c1317d20bcc02981528c1f179c0d981b10c1e18ec176883d108245b48d1832f26c62f8c5f2803d26fa10348fa8be909ca304c02982f902a5183e306860f0c2238843b68dd326c6305a710d16d183538661fe802c9ba74d8c6074c1b8c2a184c308860f0c1a374c70c8c0f182f305c90a8c1a9c3349a470c8e211c5a48547174e198bfe386493d8e249c3317fc35a87031c52354c6edc64d2405374e1fe8bfd1bae376c93487031ba5382e1fd83fd08f537be0c7808e9b77179c2f48d5900ae341a6b6c6110c7531b60ff827c9887018c61ec1990119230e0d981b525011e7e37294a30d79142e62c84ab1ae103266ae84a11ac1030e22b8d64800b337467b80c906ee0e2414188c3000a142c050856d0abe012c0238505018609a461e849515fa310c648879f257e322a621c4f119dd30f60258ce4926f02cc066479f887a2bca285c00517cd030e5f1804b0092011ca4b86a31876030c3878c488187307c6128c2f06ee157c1c2856d18860c0c2858936800b308c00286a319e5001613488c3019200bc1bb8389050606c41c28c3d03d207642f793150f361e8c1978d6d1c1600141fa806326e6022422084471b3e37bc02a8303191e0b8c5318ad1018604643a840059ada021c0178005087203fc9af8dba800b17bc98a87a3065e1e7c3ba826926e64cfc00280cd092231b46328dbf08ca4d7a705cc3d0bde4c543d1832f1186032401781b52342382c9b9933f00c6018463193651a65382e6b685ef262a1e8c197802f1b76018c220844b0112368c02a8c911c0e064c38a8d869b770ddc13483890506374c0f483770abe0e142b68dc308ae366c02a83031916141c17184f315a535b62f793150f460cbc3cf877504d200bc33080cd000a02cc9b9808908721c3c3898e07089606646c0935f18b5350e6a18dbf08ba370a6a1c4470896377a693c70f1b7530f613480c9005e0ddc1c48283036606d461e8d27235e014c0fc82351a8635b424a8d7d1a5e321c0c9806101121dac34880910e0a36da6b6c1b114d62b442af856d1ada04a42828afc9adb321c3228af308ae32426a1c55f036215b4285866115a229ac57e8c9b8d8e04a464d4d27810e08ec38a8d268dc7102c371808a987b230c61e8d19836a4d9261ec08701f5302e693870f1a4124de27a82e315a51f1e8d187c691f70c7c92348c38d3233e2064c1b3036a23ec06481e1293e00b4461893704d2346249bc38903620dfc61e8e1918160aac6a18291126e032c4644c0b84561a7470548c399ee0ddc1c48283036a06cc06481e1005a527c0f488fb06fe526c1558c0a819323ec1bb8389050606cc1bf81b51ada525c64a94990556078c01680c91186346634c8c3e91871254a5540c9a92e06c44618c3d1a320324a4e5499a92e06cc0da94992952302c70c8d19052200ec6a181e3293a00b2605d499036a03c40d981b52942078c01683fb181552ae1fd86991b5d52a6a4c81b5187e0a4c0788c1ca92f52a4a4b8c3ca95309941348d18a9435284149828f1a8d52862b885670abe15b462a8291235149860da80f09adb0ddc1c482831ada498461548fb86ee0e2414188fb1ada30aca4f92619a0e09ac0d981b5192a124424a8d611ab20fec01681e30b96498420b549f985635b40d981b503c246bc0168d5907fa12542f6803d1aba527c4d6840b015a1fb45f887712941527e21f84411ad208dc5f84de79a5e0a3c62f48fb91f60ddc1c48283293e06cc0da8de704ce09a461281e1005a52a43528c34a95309a41fe8c31036a06cc1338c25235e30bc61394a900de188407b8be3006e1104a5354a98bae17441c4837f23d1529e0da80f105124c7270ed2010115379e1bb8389050623ec3308c949b970e5c6d5c3bb07b932560d981b5121e24440164c6d98da12442468c2e98db30d424a8d9e981724440758c5f092a307248bc6ed0a5923ee1bb83890506527c0d9856706fe06d461e8d4311f600b40f085d30bb234641328c6d1b5632546e58de71212107c60589170f52468c9a493151c1617cc70e86890dda528e38787409bcf0ddc1c482831bce243a930c46f08e208fa6f3c1e1015a08fc23784b91bcd32568cc846708ca08fa636c37707120a0c6a181e11a3230f413285d326fa1e6c4878691091e379c6058dcb23324684056823e981706d4310806f18d9))) (q (q (ReplayFast.packedGroup 6 0x2112a56c691041d52ae018933f0166527ea4f876aa9530a3c0c6830d26f2480410554a3836606d40f18083005947fe2fa804323fe47aaa4fc1db0d22083c10585bb02be1d42a4ec4a319d103c600880f0a93701ec07854999ac237ac9298d36a92f373ca38ccc71a8e01646fd53658b120e943955363a3ae4a0688983dca4e335a42268d5ca4c32c9c92ec4a523bb128c6e74b278ae2159c2af856d18ca46a42508c6282570c5c593400f801e04aa8b3c62d24d520e6225883880b3063c28a87ee800b01640568004814f010c2fa916726f9001602c809f036606d400285c90b9600b2002c00500b20e240d98377036a477401685d7014e08dc92e40a7836a06cc8ee802d0bae0014053866ca3c334742558c52814f06d40d991dd005a0ff4461800500b2029c0658cdd07120ddc13e822923c249c46cd92611b5e03dc37b51e187120dfc8f083fd1b8e383c07b84ab18d549c61fe838906fe49c415580f7294224cc21f8be4a4e3230c930c38906fe478607b82a924d54776002838906ee07842ec925c819718040258471082d029e02c80cb03c60014053864d071206cc1bb81b5045209f404f802d0b9219b28b3d167081546fe2fb86689bcf1a9c66e40a799ba379c0538c3b235f1a7461f40a799ba01640658de70452478405391bf235e32528dfccdd00b2032c0f192711bce0ddc1c4822904fa4784053800523ba46fa053c1e3036606d41fe8635005a029c8cc51e19bd61a746f151dda3c2477424780a115e610ec2288dc6a3bb47746cd51bf836606d4940802ca35f09942508d1c9bcf032c118805899f333b4674885d894233e2065c0cb1b32032c42e80591bce33a4233935e9bcf337402c8ced235e0ddc1c4827d10ba4d8c9308c2319ca33cc2289470992b15c42b3855f0ada30c41328ff281970e248d78ced00b23374002837f0552325406594a125c224d493b93490f461fac9b291bf1bcd4d96300804b015a105a93bcc6b051e34fa49acd03051e314a065cc9506fe0e241548377235e09f40d8927711f223140658934a507340c9248d16a4ef217402c81b3036a498404f802ca4e306cc0da83fb009600b264ac85d00b230c404f88c3015a466242ecced26ca49c41bf838926ca0aa49418377235e09f4676805919ba2174a4b9277091e3254a4c826501422bca64ad49b1929525e1bf8389055221740d981b50096230c01685d9292e1a34a50549b84ca52662518c52a92f02b4497485d836606d421d92770096230c01685d90d1a528447c826510b94d969418377071246bc13e8ced00b233746118d9926c64d94a3884450876369aa38c09f036606d4a38802ca6cb06cc0da804b005a4d94a38c0ad1212099466a5365888a110c6fa5363800a19341bb8389235e09f46a54d9987120dfc6cc528386ee0e248d7827d000a4a062e485d70cd949de2518c5ea4e3128c60e51af99da06d40d981e100b201240169261184606d40d981e1009200b48d78ce5091e10ec05689aca4c30ff4674525d84fa19b2923c38906ee4a6c115827ca3c3478461851f98bee49ea8f0c4a1187d47762508daea34f00c40455189a312368c2298ddea313115c22e8d9e9c5f09f43374e2d9afa06646d14e29811648049294e2580c249c49294e21811e065469d432188ae37d202cc059064233ca70ccd471a66382e2558c5486430c8407d4def87ba374e8e790f49b330aac9304c2f806200dc617432186ee0e246cc827d064206d41c4837f01e208ac1554d998cde00126cad1e1019933861a282fe8643001432683211a963382612c035006230926a5c5f70cd5338602c8cf29997014ca38432180b20c846794c9b80c647e49394bed8a1e0bca190c623000a19341bb838904fa332c2b3837f17da0c842b68623036a06cc1bb838904fa46bc002860303c219342af83850e1e140c35e85df00321c3c1c4913b19352fb631180050c9a0ddc1c4827d0c06332c0da81b3235e07842af83850ada1c34382850319c200b464d82ff17da1a240d686ed0dde060a64dc1b30362054c32289b1129a326c46c4ce18c46078400c9276999706d40d991af08724afc6008bfd17f210f46024c019802110422b8dc29803366c2258da280b300141c481b306ee06d402c8c01199646bc13e8c12999710e495f8ccb19a7118422c8da299972ff421f8bf8983f118422f8dde9803016466e8c0108c2303a60dc69d1b5d305e1c4837f036a03c48c492408def12ac62f40598dee337402c8c0f8d3a37ea5fac05d18cd2f9634e8dce8def001402c8be5181e305c37b81b5036646bc6d185e703c218e46e183fd0c5a4afc016921517ea014c7018d87192218440c9925d011d1bde326860303c2159c1bf8dc307fa18b42ef91770d121bdc3a04c1780b2303c0da81b3235e368c5f28059186e00c4a524c0f80b2303c61b4c138c02211a607cbe500b2337468993670d3a018402e8dfb1a7634646334c01981e2fa634e8cdc97cb01646024be38c564852190c7410d11016666e81b3036a01641908be317f246bc5f493490d3a468c607883d036a06cc8d78be90bd248bc3538bfd17ca3002190c32119c92fd6002860303c219341c2856d1c1611ec31685df242a1c4435e432199ba00141c481b306ee06c40da91af04fa0c8461285e9006a2fd441e884123460cbc0f8808f05a606140c781951842) (ReplayFast.packedGroup 6 0x9ec04591ff1a0e24d4607482f9ac220bc69b48258fce379c064821f19ee20945f2cc131a6e01845f24c1387120dfc8b380f505512f9630a8be4905f319470e882e97cb33dc1c4837f22ce529c15448258fce379c06483fd043e20946948061182601345f28c7e982706cc0d881b5005a03740f0825923fe341a412cbf52942209402e808b181f1dac34891e31bc52fd606f88258d3a20925f2d24d1ac91f9e10f80c907fa528c027804d010633dc3f38c7f18ee1a7464c8d19189601748ff88fb84b219ba3f3c0c907fa528c10f804f1bce23ec3b6916d23464b243f38be519ee344c6ff8be9903e17fc12c884697cb303c6b248fb8106022c047805d032a2fd468c8be9104b15c42b3855f0ada46a407a8dea8fe3018466c460f9a1a321c301827b040a0bbc12140c9843e021c67b80c90c1e23ec0178037006a00cc60f87f1096a06c40da80dd04f6343423e91308fe333dc0d881b5104a037413d8d0d18ee180420d85011a261fc4690928323f620c247dc6a711f6304c031808b0eda468c8b68cf70c9a03040d881b501ba096413d881f17ca34343008668982733dc0d881b51b7e03d406e8c6304b209ec02e8d0f01161e7440f48fb99ee193406b804f009a01440608c130eda022c047806300c2017c0c28d9b1916343c6998cb50bce4ddc47d8d80982733dc8d18c13190e34342f481f10cda0b8c2ff8db2982745b45f28c8b0fce370a5f2c0630c26022c3b591ed189210a2307ccf7036206d46ae80630c1e022c3b6832f234621045f280dd1b7648ba5f2ccf704b209ec40f8d068c1f06c40da860e8193087c0648c2117ca33dc0d881b500c6184c045876d0ed645b48d191ed08521a7461d8c13103e314e12c80dc9893179c3538c2b081530ee0608051009e36bc68e85e726521a9c615c481266520960d881b5104a037407a8c2384f63d32610ccf7005e00d434e8c12983f15c40d885670abe15b40da850b1fe5304e0d881b50a163472412c1b1036a142c62940c98192087a307c02f0c1d03266ae8d710956032462c460f806a341c285c27b01b9032607a80c8843f001410f807b0a16183c6f18d288c1f001410f807b0a1633dc60f860f104a304c01891af1855304e002805b01161dac34891e30cfe001403d8079292d2096002805b1ad230ec69f8e0f006238a2285cc1f19ee142c307cc131bea308c6e3450b843e33dc326800500f201ec60f805b104a142c6188d33196a00c4045876b0d22478c92182892966375a285c00500b6307c10f807b00f233dc32688250c1e142c3158c1da42a3122307ccf70c9a00c4045876b0d2247b43078ca923c60a24a598ccf193632f2307c61319ee193441192a90c1e478c14494b31c05183e33a8cf70c1e353c90a8d52904b371c61d8d3f198200c43108825011638543b594ad2965142e61d8c21184e311c2268824843f307c10f8c1d1b8e318c6ae8c3119ee308c99f876b0d22492469980050a162f92611c43908b246946cd4c1d843e307c002805b18d61134639807f183a00c4045876b23da35dc62c8c230d3a31ba611c07f189a19d46114d77800a01fc67b84ab1846142c6634c238c2633dc30192a924f637ea60ec613089a30746108c230ed647b49548c3698e7184c226800500b633dc1c4837f055231cc0188c2b183a309c41784ab0f5e30fc3f9864d085252cc61b8513188d31ce1bf838905520014226805b19ee15c42b3855f0ada022c3b586911aee316462a9253235219346d394b318e5369e64d8c669aef1134002805b01161dac348837f07120aa467b84ab1b4e35c432694b31aee326c6b24da7889a33dc9248e190c9a1a343078c9b1a7532562f3840a98d7001402d8d69187631ac0188df501161dac3488c95198201fc69f8d178c4220a264acc6b000a307c0438157010a33dc2558e0f0a1718bc32691e6843f307c002805b19ee0e241bf8c251826022c3b691a30a16087c10b82a88a17371c6ae8c95103e343a10fc005010e08fc10f805b19ee307c6098d171b4e47842859367235d369e9358cf69a2f0014043823f043e01fc02d8c2519ee307c609808b0ed647b43b691a3003e35a468b8c3b18d633049be93730956208c6d385f31c1e38549678e129827481c9388df51b8e11646cd8c1317c937d6226844b1be9142e2858d5c983f00140438083183e08fa8bac463224d32b630d9253041e0a6462c4c1f86fe001403e838901060aa402d8cf7183e459c6bd8cad1ae235646948c591ad230ac22c931e995b32b48ba8c6f0d3a31aa8bacc230ed61a446f1882f265a383a6f1cd3f0d3a351a6bdc463234932b621c91a519a60c861908da6983f00146568d7b183e378c22e8df49af701f4040808300b635ec61d8cc118d634fc93b94aa9af7016c041808100fa1a9c65ccc65197230d469b8c23006202cc147949e98474cfc6114cad86fe001403e838901060aa40408cf71a5231646b48c2b195a3584018845f26424cfc6b8876b0c9a18b434892431aee1a2c39b8d7a9b1f45d43954ca58e2a35ea3f8c60107f6344c23081e30ae206cc2b3855f0ada06d402a94a3005a3fcc03f8613194a063c28a92a90fe2206c8d6841a98b7363c2558c5aa4bb2c9c92e84ab1bd552e60798004a96f159c2af85aaa96b06cc0da85d70bb200b2a59c62b0d1952c62e6866aa95b0a24a5654af832a)) (q (ReplayFast.packedGroup 6 0x3e40568c5119da0a5c01683fd29390a5e66e8c5106fe078ca45892f051e336210fc1830351032600880450009030e310806f0d224832041c0430bea47aa017ccf7005e032410f80831802030c6a1421f843e001403e8297010e03fa14bc3fd005e528c67b80830192030c14b8d2f08ae34ea14bc08319ba03241fe802f2946087c002808100fa33dc1bf83890552186406182970c4e10e4190805b0ace15b41c2870d0a6210ba1c2c38508ae36bc7168e24870b32f4a548d868643317c22b8c66843f032421c8cf722620ff401794a30106021c0d881b501ba09ec11d871519ca115c70340c999ba00bc67b8083071206cc0d8837f036a03240618297043e0ff4a51846926360aa48b394a1125e00b402d808106421ad406e432186fe0e2415494a1125a24c41c2808b0eda1dac3488321195a309c62a8ca91aa6187c38a832716410c862b885670abe15b461f8d4723524d5c66340c98192087e10f8ce881930324017808319ee0ff4a51927d0a16183c3f88ce507fa528c0da81b3005a078419081b1006e022c3b6916d294e16d420580dd04b247fc25c8f4c86430c84697460f87fa00bca51860f00c2017462a460f86fe0ff401794a307120aa466e81b50366142c01681e1296a03240418cf724fa189c346860e864306c40da83211a05142e064808319ee49f41fe802f294633741c481b106fe06d402d807d05521864285860e8c33189c935460f8c1e1a7c6cf9499006e3872307c1b1036a34746d7832198a647fa064c02f19ba087c00280c900b600846df94a3010201f465c40c9800a021c064807d01fd0326002805b043e33740418cf718620324018808b0ed61a4402d8dcf24a634cc03d9260843f00bc0418cf700c6087c01882970642309461a8235186e30b40cc808f0ed647b492f8c470c4a128460e8c3e8643087c01a8cd519ee00bc0d881b50a150a5e01a8037036206d40618c2f0a16343210fc063005e020c67b81b1036a0a5c190821f018603d406e825904f647848ff86f6843f0c8414b841d19ba00bc041821f24ba08ac0f180c1036606d403d802d07f62174031808b0ed647b43b6916d1bd6367c7a68619265217d46158428843f018c307821f1b3201e4045876b0d2247b4a4c84290942351c9b78cc6843f10745939261043e34da35ac25904f633948ff8cd4852f001467b8083052e1ad403c807b003e17dc31180210c9a177c031808b0ed647b4348868d0d120a249ba8ca910461b946a746b58c4619341c4837f248e47a230fc0b326a90a5e031808b0ed61a440028cdd0106187c14b807f0d6a16d430c8c3f26e608ac8f046b580c6022c3b591ed08521ad466385151bf51ad62558c4d0a2a319a30fc06301161dac8f68691000a01ec03c860f0852187c9298ca90a2a34ea30fc00500f601e4a38460f8c3218846a34297883a3864a5093748193007c01085f70c9a188c2ef86890ace0dfc1c2856d0f3d030e2379126805f00440028051005e35640618011000a01340178c7f009e341c0288d59010632946aa875f1ac900be0088005009e0134028802f0106032414b83210c1e187c11786b500c6316c41486f70ede478237bc6f71b5d20a60088005009a32642558c4a8edf1f9c0c9876f0f451ad66cd8c8b1a1e20946c0461f80220014064832101ea33e2307c011000a01446004321810647e467b4297852e032467b80830bee49ec0088d331a8e36647054297819200440028051010633dc1038061180247e46cc94a1052e1dac3489253041e18846e74297805e022a10fc061040e022c3b5869124a64774a4c40c98022001404180870192081c14b80610c4e013c0268051005e005c008801919ee17dc8c4821f064231dc04591ff0ed60964348925325363262190c05123120184027802f19ee022c3b6876b22da1a44929832126a6344c6fd91ff04b24a6a190c04f19ee17d48fc8d1c843f46240308cf7190e34346d1821f255638949a8876b1b5e36cc348864d0bbe1ad46db861f1052529c62f40c9810600448d080830022001402780c906420144017860f045e20bc0ca808f0eda45b48d1885b1afa4cdc684485b80220014028804f005e216c68692c91815216e3f393271a4e36ca417cda31a26361c412c5f526ed1f9e2fa93128c1f020c008800501920c840268c910c1e08bc641460f80220014027804d18ee014464385f5191e00bc0418cf70332023c3b691a323d6096494d8011000a013434f8c98864303240088005009e0134028802f1a5e31ec68185f51c421db48b693011a750a5e0088005009e06cc2b3856d237208ec1b2870d069e05e4298421f832a368a064c01110b6020e67b821f010610e48988cd30106087c67b843922620c82041ccf3043e021c67b81b1036a03241fe8de7010600bc01b80350066528c30780dd104a308a041cde70192087c67b87e701060a5c5f2808319ee0ff4a518d1900a201340278c5f190e343402e8da3011606543b6935123462fa46d94297843e03243f383fd052e528c0288c1b1ab10a5e10f80c91bce1f9c67b8297104a37ac34e8d60852f35646978bf500c20a5c04548258c024ce214bcd592942303a041ccf7018206c40da801100b6020c03e80dd105e09ec8ba8d0d011634bc14b8c5e8fcf032410f8cf7071206c41bf81b50fce2094008805b00fa0aa48b380dd04b2) (q (ReplayFast.packedGroup 6 0xc6c9f181d087cf0f341f352c98d9e177a95dc40107f6140a95bc04f009a0bea958c3bd27b532f63428cbca55700440a6528d87920742941c3c917d149f61e481d2a4ef05f47845275a2264762938c3a7241d49a63a792638cde3f82930c6bf279549762fe85f90601493633a80df0559080e9158862828b05141018300854b1cdc1525231a4621c9a923c6d90e6948fe16286d10d9a088a3f4c7230fd10a961528328a4574414915923d8cea510a915c3c1222244140e9831501be1f5412382ae862b0f0c397831503a133ce3908cf28f030e541ef419d8f261e040ce49c7938e272c01652158da6163c90a4dbf879236fa914c3d32861488617d860705fd487635f871ca42b052488c520d877a0f7a903d12b07bd1e1e895912283371e1c3c0819aa3f71d9c43d51e986b631428f3d13d07b94796127827ea3bb160c8ee51e3822e06ba8f0c583072e477609081baa39305bca0951c58ba2175c34451c387920b14194919523731b5c0ab923e9bd737ac5de4ec7874a44b2758cec706223ac28d7c4df0dce1b3435e51ad879248f4a2151a98cf63f92710c3c91c4146561628326a313218c8828c469d733d6c75c82991ef545761488fe2a26701cc0bc505186124142897c38304f9442e1e48c4702ce48f2174c2e9071d41461df830f052a4872716c117035538a63988c1310e9389616286ef065137ae599867d0e9e37aa710c24f0552455c06f867522150806100877e9c3b0f348804e19a20e511a70ad051209a1a548274e13887218ea03ac07525dd32e61ea8cb89c1f13cc3944cd38b1e334a705c58509221caa6f3c2c51b3e1f643908de69c0f0edc19c83dc9c0748243644dff87321ca26fdc6ff0e8937d60ab81d09bd71a3c7f24de7858a1f641e887230445378e36981430601377e3778d129baf1a1c8e14cb98d0e1a1465c4dcf8da207ec1804dc782e210ac2994dc382ae0c9a6dfd111220a1cbc9c481d09b77079c6814d9b877a366a6dbd443232a074a6d9d1510edd36be1cc90f89b4f1c8c129838e9b3f0eb410086d105f9366e431886f1b332fa46564d878cc609241364d818d2e1caa6becd43225935de10086d1060135c688981d09ac3136491b4d5d8b121caa6acd1170e5535560d982c7225d354e2c483a51aa606ea320c6410da21c6215fc2bf03d20bea6a9d1512245353e09981450059351e1c182aa9a8744f41ef4d3f899e20a269dc0af02ae06aa69bd1b51a671f7c697d11123ad34a62e1928c850b18bc0f186b50bbe094c1c78285009a52d2693c1f30601095e1c183750712095a690c16714b934761c1837505f9346651d815b1735344e10a832882bb057478446bd85921af2490c91d1242177a687c6631601343616486cd239134262c285891559341e37692b69a070b1c0164cb9875a44bc8a382c90bbd1bf637e8cb899f3014423f4257a28e095c1c74cf787720edc5944cf385920e3a676d28123b133a688983d88837014420d4ce18cc23f8266cc5812265334e0a481ca999f0bbc1404cc7a22e33061cc8c8e997b1a1c2ef4cb98df2177a65ac3b7227d32b63b483dc9953448c08b86bf0a1132963d392ac99370eec0e94c998ed20f7a616c3af185932460b381d0991f1984a1d4c8b83f60912111c5df0de6088c1944c878cc63f82641c6450e3931fe1dd83de8de71ba437985de98f70ebc1f14c7783e6091227fc56909fd31ce1d293bc98df00fc9a8461f887e187a635c0612951319e1cc948c8f130e843c44c3d80c230f2621c44b1885319602192fc98c717d49824c1d8da630725f3c58f17cd0a5e2f9829698bf0f4ca224c5b813251b262cc4d928b531561d793d298a70e748ae4c51875a4f42626c46125e507ae01f81ea989701b497f404180824c02624c06724c5135e1fc84d68ea707743a9424d83ba093260fc3a1183d311e1e193a28edf0e943b74c3f80864ca261dc06f26e930e62c0940c986f115c9344c3580824b220d0c1a1287130c6039937a985f0ec49c84c2d8b1e4ea2411c06d10451ece3d991e498570eac0e346e58c061b922afc6050abd309e23992b080af015c9154c23879244448828c22984b50148e290f498471cbc0e886d702ae14c2610c579098a168260fc58729253076162814919c1306e431886f222244143b481d328860a4c8da4c13874a16243c2911703764f3c8914c0f8b0204841d281ba981708549144bf58b2a0f4c3a04be9a22244140e883110e612f9e0a486d30a0d2f9606c943e964f056487849358dde0caa498c57d0b3d217625f885c925f30e461b8572925b0df41b8827e801f02cc01c800e9187056c0e8485d8a82168a42dc5a1238e20ac33a91112442211606f81d2905f0f449c34829890215fc2aa47f187060dcc0f9827e8eff0eb43bf479f875a0d6c0f9877fa75a4f423b7c58903791bae37592748def1a0c59c46e5809e09ec10246b58bfe376a30fc0370bce211430985e7245e00dc41e883b22da47b4206853d05e5186601a85e91089183e03091e28ae345b48d192ba8abf0154972450b88e61dfa234c0430bea10321c2c62d0d110a5e17181f0819300448cc402f805e2f9c06480712971032667b8297012a10e40648005118603e48989199070a370c6df844f1b350e161c28da30886367a1c2c43d0876377a190cce519de10f46744297819206cc0da8095000a) (ReplayFast.packedGroup 6 0xb7c8494e5da0da419c22b8e5caadb01dc8d0556ba22e4d926bec3991af955a63c2882d21e9559e2c58502aacb394c21e8e54a9b30eaca6c52ab8ad2156c2814e61803a4aaa71cce390332115c8354e399cde398421e81911cf620dc71c55638882063485988371e7d3ffe7ff843d1ff51ece1c982bb0cc61ecaab0c159078253d2a47c58b22314a86a4786690e464a82aafcec723fa0742aaecc5323fa230aaadc2bb0f014f261628343279155661d492ecaaaf0e6415d866327ea1e02aaad1cf0b45554e19a83daaaa3189c217541598721b1ca0a554f87920752712c3451c4955361b28c82a8b7163ca2d4c17a6be305a621c03518854b261e092c8a66f0d3499b4d098af6342260ec3af18390a5e01f8296a9130e74a44554b871200bc32c83770505216e1e4885aa8bb0e64a2e51e780f2412a6c7c57b1b1d04de2088137005917e61cb91e6859f06cc16742018bf20802aa4c6f50a59306e1dc8c1aaa8f399c2288e84aa8b447c17d554387461ca2949c17325255506a0f8a66aa7f089438c553baa7626cc29c89b09ab30e646ac4de386ba378aa9ec01b00220372a9dc53f0a8a275a8f3d1e703794c1e0979306aa734544a0f55378776230aa9ac7850ede03041d682830706304a881cc130ede0e0c8815533852649f2a98d4f70b4154be31a85deaa5b1f841ed552b8ad2156c283552986f60dc417e5527827606baa92c3bd23a53a8e24a8ea2aa47043c0a6551583c25452a90c3bd238d547e0cc91b299a70ebc669551d892a26b209bc4dd026d546e22c9084aa3305e42975517872e06f2a88d511211a1104856551583ca09faa89d5111cce10fc7395511889a116483b520d87324832a87c1570a65543632c802ea60f1384983550ba34a104c3ab860506014fae1e18bb3a7d60c72522ca45148615045d94a458a8e14e45225509877a481aa83c3af1b760bfc17e81e11a9d54161cc8daaaa07055ca7a54ff83c253fa163c417002e177a09bc2c7026d54062e585d90ce14c1e163930684e709cc0e754ff83c608eaa7ed0a52182113473e54fb8c02104a20dc60108351be61e986f9287953e60b394f4a9ef1e3c0e854f584e6074296ec71f058a4b72a79c07900f64652681d1471a060e3aa78c077020553be149828f1ecd53b689583e0a40f0e649038dfea9d70eec839c5a10f1e074a809d02b20260a4483954e9877651f2a73c7ff0b4536de8829111049e0f446db54e58b1e30baa71d2fd23fa3242a70c01d0022054a964c16703a91b2e36592c8a9bf02a40815471878a230a8bed17d035d35761d28785222e1dbc6ae80c128e1453ea238735a29e323a14dc67d05820f0c15b94bb049221d43c887bf0e6a074418b829aa9bb453c39554738bfe51cc3344d2182de08841964d199a42346262cc58f18b1536e046879d23d553662c781c8a9af0d3c10a92b5105d535603f9186a7870eac9e14d2182b234826e7c35b1b9d534e2c78504a9a3036c09c81c2a7130f3c9c4433183ce00a400f817b066107e61ac81f9014608ea18dc2c107820c6aa67c36503594cde0b593368fcb1f9462354cd8da64f22a65c16726594d460ac9350a993056478b52478786491a9e8c11f27a11f6e1e8932084bf0e6c12f82df05aa1f6aa63cb1b066a2ca2a62d1052561530e1cc872a8dcf1b9c26f852ca983396472d84491ca952fe14583188d7718c435d54bd87820f245cf54bb84920e6c1b754b9869e302aa5ac01300460542a59c68f0c6d52b688b8c8ea3730f4410a83c9181646e419454aba22e1c9c16cc7b906de0b6413654a984920e8c3dc836f05aa361aa53d15324f5343e3308d0ea947444c977530183ee09f2896d3012259528613e864d0c0619a2a4fc11f02963b92a4ecf791ef61a547bb54998dda4942a4bc6ef0e89524e1d4948d8e924ed2a45c3a9278551c632c8280a8db1bfc928545790e21f82150c3cd07520a82a22c3c919d950f61668328a87708541e88e20a87308541e89156a2830ef48a0521b8786486c18e54318a0a141c3678416a82732b4399540d8d463f62202c6d908090b3e39082cf071d4fb62e985d90d114f8e88891051b6d0b96363858102460b929e9c34f075250f290ed21d22454f460918ab0a79f048c77d53cb873e323a9ded2fd22a230e2656c3a519594ede19d91e718a532b643a887d263e32b29d6c1e103c608f29d4c6f50e354e8e33d867f169d4e462e1868aa7130ea41f542b3a222441493e944301be0aca9c3c34f06514dee13187d4856719d41594dfb87a637ea9bbc6270bbd4dd61b9832aa6df4414a235357842a20bc15682a587060a929aac64504854d4e1e88215068e4d4c3cb887b0e5e510c36b867528ad4d4e1a383c924fa074406f8157267f4cfc4174d47839e055ca2f8c0b0e6e351a9a8c3c10f96444418c81cd040e037c154533f8706302a99cc335173d4c7e1d2931ea66f0b2c6055333877e19f49db532d87864fb23edc7db10de1c9a994c2210551136e36584daa64344448828dbf070636da150c24f10e221d43c88db6853b0a841b5829ca63f1e1488b912d05c2448a989c6cf0d9632f2982c5f90da94c061719122a5ff1b3c38e52fd873a160c09481baa5e71f84977c3b707b921c61d285890f0a445c4384db7879236da648c3c1192121c63b788710e554b963128700a59f1e140dd431b82ce))))) (q (q (q (ReplayFast.packedGroup 6 0x12ce390871f09661c0261ac3fd0e461c8438f81e10c1a184485985df1aa234c430387011a9a12ce2878d3d09de06442a742ed845208cc66f8f6b107a45b4176860d0c2a30d485142ed9a56337c34887210e3e12cc1769249041e4ab4144830718fa3614318852b0e0136168f6869124a64ab4183820f05121c8438f8d850e0218ac67d4d858e461c7c287842921c531f61838d2b0d22494c8f6823318fa365c6c88df31b06497c6c44c7d9a561a4492991ed012231d47138df31bb24a7c90542ed896608a46958cdf23da0bb469a906b18fa1c8c38f915a98fb354492f8d3c85db08a41198d2d19be3dac41f881b107a45b41c083871b0a0ca461a85c322ea31f41768d3108ce14d427293810a1e34f40cb854e85db0bb469e517580e643260cf9184986b08a41fe80490e461c842ae856b03c242cc2ef8d310c0e07ec6a68c35219231f26c2c3fd0e4615bc1c685650aba078431888370d7642cc69e846b0c06181c6988d391a8a10246a644b3896610dc6c250e3a17e37426c2c2291b0912ce11484b31b0b33ac0378cda896708a41198cdf09663614871506b8d3a35226c2c0f71b0a41aa6f9c23307fa08dc391872103c218b4a0d85de9b0b03dc6f986a71b0937ce18786a71be5438e2598229046634ac66f869119b6492463a830f18b912ce1c38381045208cc1948d2b19be1a44391838b0e3e12cc15490e322ea492414890d118e145d6391871f18ae0a4c8688d48a1c702b459044b3845234ac34884b3041a336a868c62d0d2512ce1148cdb015a08a41198cdf05220e1c1c0832901be107438f8b91288e21e43b286a7096534ae1198229046e078441d90d11ad634ac6ab90e31af2359c30a92cb1aea1c8c9ac8d5b24b2209c6b7862b019635cc34d8d62a1c7185431d92590bce35bc6ad90b30196359c6b1928521c31a6c6af862d1ae5434611b8229046620ec7b58cf4a193067c08592dea17f18ac34950b38e461c840f083fb0c12177a204c5eb09de12342044fff85121a4a7b5c0490e461c840f08f6b07fa3ffc30485df0c5a1a8c34e86a71c3645d46f64fff87fa1c8c39081e11ffe177c306862d25a6422e34e8db09fff180c3038fff0c2a1a8c6a24fff8d464b2c70f4f6b9ffe3dac859908b217e36749ac8dc4a17f3adc391871f0d1218ac6dc92851b4942ce6c18eb71afd428e30986151a69422e69a8eb71a613dae391872103c20fec30485df0c563dac3518d45019641ae3538d389ed741ac7b586a30d4e422c9428dcd01963702845cfdf019637ca7b5cd971ada178c3538f6aa0d71a8c3538f3a9fff3ffc80cc69d1ba13ffe34e86a31c363adc6d880cb1ff71a9c6f64f6b9b1a032c6c24f3b9bf2032c6f04f378d2249246a484ab1a6931a669e8d67249231a279ac5e70bca36d276cc62118921e9c0414ed584ce47aa00dc01b090d3b4e26286611b1d3ade2f3843f245d3a5e1d581c29d0713bc2f886c89c9f144c30e86e09c730eec8e94cb98746198c6c7484f8e3e32e23e8c57b20e51eae1d488708f3b1f843f1870d8f0a445c3ff815582aa448a0cec15923b20cdc0ce4625806e17b4206433d84ce536a001c70900060cf41188f6a867b1eac21c95770e1a1c2419e8e39212e558c747433d8e121eac19e85b9aafa55fc73d433d8e121c14abb87ab000655f4741833d2636393401b84572116438c811937904561db480491a3264d0cf685190191cde420c115931b1ff63b4c01a93790f3a4c9a001c7090f563e9c38487052aee1eac38680030fa210e422b843d067a20dc8558e7b217e08dc2f884ef1ffe560c02182df264e1e6c3d0869110a21b242dc8c4901ee3b5219ec7090e0a55dc3d5870d00061f4422b8625067a08dc72646258e121c14abb87ab0e1a000c3e8843d08ae42fc868956d1d2d0cf638487052aee1eac38680030fa210f427786251ffe3cdc16f833c8c4b1c2438295770f561c3400187d109de17c422b862500860b7c993833d0f361e8479d869110a24c6c3648eb71e5616e462446258e1210e431284331c9d1f461038439212e438c86487d12afa3a3c85988372636560484547d1846e402482b8043264e1e6c34887d1106e42cc3108c490fa703dc76c47d1a64e1e6c3488f3f10420c3403590b32366082c98d828f2b09000e21c84b51d0642ac11b8231086a20dc28787d30006425c871900920ae3cfc021830d00d64c9c3cd869124a6082c870828f26be3b62001c44f21463fec8358f350fa20c3403581910ef6000c8d947d3a032113c811433d83220c3419e87d10fa61a442db47d38fa61f4442786912ae11eae21c92a70f5610e431280c88f57309c3d555859db2064475b47ab8f561c247e7844b1f6d1eae3848e4c8eeb312449b87750f5555d602a8416a15755d48559083089e42caac1d057208610f481d558188ae00dc811905718d63cfaabfd08308ae42ca845ced908ae3b4a741d08b1cde3a3c2278e82a11755fc22e8457211555fe84b8453219155f6abe8e8f0882425aabec43d089639baabad575212e10ec8645575883a110caba4fff9ffe40229b6c30726d955ee01a808aaaf30184045520b8c42482aabbc7090e1a3e52abad08b087a42aaab9c2df04ce07b2835d06b21463fec79a901903220c3416f833caae31b242dc9310aadf400483890db00864c9a904d20903e141b620f8e72a0cf) (ReplayFast.packedGroup 6 0x1854391872103c20ff42fe8c070c6e18b465590b30bbe0a245fd8607041e466c2778c148c6f0bb40368c1117e61a7449945fd85da01b44998c07087211548d28bfa85e30bb403682f117f6182449986150e4617f492c8669181917f6176806d05e22fec21c91a485e301b41768bf3126618542f38eb70c762ffc21c869d0d263042176c9330bfa18dc3d4916d05e2310449982f11e6a24cc31b869110764d0417642f192660bb422686370d2220ec3d7832f0bfa0bc45f792a31ae92fbe2fe89330c6e1ebc197869110760bb422682f100c2469c3518bf7106231145f786e51c3d2fde499922f0bca3802178c6090e420bc436a85010e22313470442ed8c6e1a4441d87af065e1ea48b689330bfa0bb45fb8c60989b31346504bf797ee42ca176c2ed18c331046308d5b1ace30dc6ba4c619e6a4d6c23084590d3a31f2620c72105e2181c36a84e50e2236f435dc5e708b249b2176c4b518c2310435d871105d9318630a8e132349313e3518dcc97ef2fdc35390e097ef358c6e0862d186918de03089330c6e118422c844d17ed0bb617683851bb931062f28df11af637525fbcd6724a631f231bc9330bfa18dc62087111b7a00dc5fb4c41926618dc6208c4f00c217f4499863719be2104197883b23da494c9248615255a0c1c30782891b6231846389243196601e46558d9d2416143c8d8808b00663222655c7230e3e4342638cdb10e461c7c85f8db8989f24cc31b8c4110820cbc01b957898833cd49ad4bf78bce1c8417886070daa1394206916126b518de31b8cde8d77182439082f10daa14046408c4d1acd18de030893324a618dc35d8ffa97df182439182f103e619c470f46bb97de24ca31bc93324920184929863710820cbc8d386bb17df183c4d9c28920911aee63880f5188118de0309253216618241fd89330bfa08d4391856f071a15942ae81e10c6e18ac35d8dd11bfa20c43838e228c6f42cc31b862d136518de8598d7b0c6d26ce859860f05121c7ca5946938e460e2c1c0871f0c5a4d7c1548692926717f411a8cf48c7f332c38c45fd8bfa32ac67a45fd8c7a07842fe8bf717de18fc03687230e4242cc2ef89331b3a00dc10689b30e1237724d9cd351bb248443d7832f187a3712499c56507021c7c1c3856b189e110465b8329126619144de896f0db214b44d949339aa235e41c583810c8a32fc1558e27052224ca65bcc4f088215742b587090e0a191428189b11c1213bc7184c4f989e36e43848dbc989f34c490887af0fe649cc6d24bef995601b40f08c090bfa18f48598bfb17ee1c8c39085df17e62fbc391871f196e32ec6274cb7880608325fbc7230e420ff49bb463f8c7e35fc8598cab0c7a362a31fccb71b0618fc6c5806d17ee187c6c4463f80da2fdc65b8d83088234b41c583810e3e07842fe8d57198618fc31182ab1b220a4433d8b3c9987355c696872307161c841c0871f0bbe32fc1558d91052219ec4a04cbf8e3e471265dc38b070219d414882ab0c8a24ca65bc7230e4207841fe8cab1b1617f49bb4cab80da18e412143858e461c7c1c24c7d9b8a36946fe862d2165315e2248c06989f1a24608483788b24d0a411c5e726b91df69b887ae8a6b11846e244b39bee1134603420d841a301c6e284411b4908361068bfb08963672106c43d08ae2ffa036c229046601b421c820d0a6a12cc9ca838707020c9c39085650e3e15ac29787010c561df480c8d5e8efb112441144b38a6a08340368233045208dc41b90a3087210242598dc52676360c69a8cb71bb2145c3be8c8d0a021c6241bc53500da10e42b2856b0a62493a318c69d19f514d629a806d087218c441b83fd041a08cc11b87230e42078438c86070bbe18b462784551045313e8458d5a8a6b18c410690b30c5a14d4411cd670d3a37f229ac38b0c6242cc316806d087201243048535046620dc106823706f2116c62780cb250e0a0c4114c4f9ac630d634e8dec904746ec102463180da18c410646f18de214b2318c40919d612ce22484451ace1a8c79d4409881210fc2248da48813371422a8d9c85db1a74715420d846e33d2036c23700da0bb41068dc885db01b411b8d2b0d2208cc6c582291a8235ac1768cc323da1c7c037862118764994905925318920a241838c7d0a1e495c708420d846e08a4119806d1ad60ff469586911b1635041768cc30e4615bc1c685650aba07842048e110c360a4410684b3061e1aec70b44b39c2235ac30186991c19102621b8df285db1c8c38f806b26220c34929860d04163ffc708406d9a561a4411982290e460e0438f838719be3dac41e916d05da0c9c0368615249212cc39085650e3e15ac6588c4f197e01c44118cd1081232dc297806f0e02494c3158cc888131c8c2b7838d0aca15740f083fd0c621aec85986030c0e32cc6628ccd081232ec2359240904732fc2b2856b0dae0c3c9428531041a32dc14892d9199112ce03593112486083c9298d911b2e0a2485f406d84520e1c1c0823305da0c9c6958cdf23da1c8438f8cab0966428c69a806d104610a46a8850f0e0218ac79b8d4918ae128407b8d3889670bb41148cab046634b41c38381064e34ac66f8f6b107e206c42985650ad612cc3188d511a7a14c428b831125aa02bc5c644b3986a0ff4391872103c242cc2ef8d310c0e35342598d5106221abc37085171a79)) (q (ReplayFast.packedGroup 6 0xfec6028e671ce610ec73e4c0587fa0fec602844708a641da602c3fd07f6421422090a491bf0ff41fd8c01180917f61e09530894b0ff4200954888f313c47794321894e175c2e48cc30642163433488df0cc212e47de43219986129c2d88321195633e466d85fd0bae17441fe83fb0b5611dc34485930e1211e467d84a11fc511e62eb85d10d120ff47d884a51d7611e433d88f499f7128c2508ebf1f9211e428988e88bfb175c2e883fd07f63ee47d485ab08ee1a242c98fbf0e123f0428985fc88f30fec1fe847708f200ac00c80ab01e6210c38792ba99f30c842eb85d111b2163466d89bd19f633e4344867b1f7d33ee66d89bd0bae17441fe86890cf63ec267cc32119b626f425184a12219330e2648321094e32ac46c858d19b626f42eb85d119860ffc34491a89987132419084a7195623642c68cdb137a175c2e886890cf633ea655c1b111b21324a5b432187fa0fec6558cf90642330a67cc3fd19d610fc6528cf49987330c1ff83fd194a31821ffc3ff080216942d38572998732ac1fe8fb7087a3f3a655ccc307fa0fec69844a7894e0ff41fd8ca519563e5c7ce84491f3532ae2538ca5195610f421f8fc49957129c1fe8ca51f5a11547d54ca587fa33e46528fb70e1e000c38a8fb31f6a3eac7c286af08ae390411b8f4b05be32aa652ccf9087a32947e747a78f4e4c9a652ccf9087a1104001870f0e2a39147e58fcd1f12187411b82311e9e3d84021806f061e32949934cf987fa0fec7d38f970e1e000c38a8fa31f4a3e6c7c186af0c3a112c71f82311eba01bc1878cf9255934c67cb84431f3533e63d6881d1c9d32ee65d83fd07f633e473184431cc933e6227843d1ce132ee22b8cba999334f47634cbf858a0eb4a0149c1aa72307a455c1dd03be0dba3eec2b923691cee2c487dd26c91aa642586a8894f1cec45589c113ba129c1d285890056008400c8027138e120467c8c8e915734c465f84c91f7234d44e081b70056006465f83fd07f6132423c80ab029a129c6988021199222ac2d58eed0b26062c0bd8f0c9a6b27040db802b003232fc1fe83fb099211e4055814d08ee129c6988d35199222ac2d88eed032e1c547c34d359f72169c7e74cf990c621b43b38ec709d61ed24e0ccf9138132a60f9828093830fec39d8cbf074a162401580210032009c4e38c8f10da1d9c76381170a121b4c4b08c530b2222da48bc3fd0802245a39dc73b094e27044168785222e1dbc24a9364938334c42c485a08e7734c42c485a1094e0fec4168d3519522702253cd31198616241fd84a7195220b42d08d48894f129c6988cc31ac627722c8c3fd07f61914057847a894f13942538d31198616240db83fb0b22356c2d0882d0f0a445c763912309e636946d19138894f34c42c48d5b0b4220ac4168785222e3b1c8918d6f09da13cc3da85d70ba20ff41fd909720ee129c848873b0d1135be1fd8d310b12356c2d0882d1952358e6a089c09ab734c46618d489a830e947694cc39a82330c1fd85a50b4e339c67291389a9b1d9c08b8ec69a930e942c4802b0042006401393f1138d35061fd8f989a6334c465f43eb874e0faa69cc3bd07b934c625a83fb07fa191423b449189223e7a654c785222e32a47634cbf9a6226e42c48d39197e20b42d084b7135934f68a893649a730fec7cd8d39105a1e1488b876f2a3a4d9269ccd31126226e269ac785222e3b1c27a91229a6326b467c89b10bae17241fd86690cc23f1c6648f9e99f30fec200858b19f21414695c6bf022e354a67cc3fb0802559a66dc71f0b2a44e2668c0c1199736cc9b24cc989de13c46a94cc387f63e9a65fd1170f0a0fec8918ec70d7e045c2798509136132ee1fe83fb08ba112c83a4045808a33e219ec5ef067932de82a851d1e4932ce3268651055d32ae2f9804324123a0a650c05f006a06340464c979e02064c8384c958746198c2bd872a9913123c0534c6198c23f147dc84451f5532066408f0b0a2e3ed2640c5150a263c5263ec4a31d8131c62f78ed498c331847dd84491f51318622d84431f59315e32693910cd13136021840c988318cc38c4c11874a44fc9b24c099abe35e42898d6697f70a443074bf780c24c725f7d2cd23e926ce391838b07021c7c344868f0c5e0aa2411cda10d4e36a2405cc970d463202303c0630066064c04645fd8cf627aa29acc5717fd0bc6226853485db37146fb84451e7501b6176822b00da0bc46e48d5f0bfa4062178c2ed0456078431a82f10c0633d440587230e3e181a405cd6f0e461c7c34a86891ae51aee3518de88c0f1a8c34e86891c350bc6391872107fa54ba036c06d05e20bb41158c0917e61c8c38f869d257a3042178c2f105da08ac67a45fd8e461c7c95e42f185da1c8c3908613089a0bc41fd8609240617f439192590c0e1a743348e1a8c0f1c8c3348d6e8bfb0bb417890b30c6620ec8f68cf124e633fa178c44d00c60bb411385fd1afe3adc01b82f08bfb17f422686130c0e00dc30f882303263adc41e883b22da47b435d8c9505e615fc405493385f21b92303c5fd1b6a181c1768d5b0e421c7c3518dad0d3a36c48e28dda8d271c8438f8633064a1c022fecce7089a018c01b92a305e32104197808a85db336c176806d05e220ec3488bf30bfa2ffc0379253182226cc61d46378dca04122fec2ed00da24cc178883b0d22) (ReplayFast.packedGroup 6 0x17242ed83e105765394490459185a6175c2e485db13ba1b54363859089f713ec40ecc8f139513ee4b08999116e268c25388ef10de1da448b898109f630744ee44fb92c221bc3b489a3133222dc48b8981058a0d14434880d10c6441425388ef09f620741a28021126a237c82544fb8b020ebc04885d70b920bfc33484210d7e3c0c27d874f11be27924ccc4a711de02442eb85c902762f943358d0f1de5207695889f08b2319a42108fdc89eb056476f44f184920adc63944a587fa00ac0108401094a5462048c4f1015a02444dc44f1903a22dc08b83fd07f602444dc847b0b2223bc4cc89dd0246258427a85d70b920fec33484211cd613c4743499987f61004a6944f5903a22dc0ca859111de10045f389dd1332175c2e483fb0cd2108486d84f5211d266640e88b7032a045c2eb85c90e2619a42108c968b23207445b811707f6164408f85090da625824c6c33f25d524961d38924926b0b141e9893492df1104723495386c643ba3f8c7f118a1253689e81ba924b0b1419f82fe922f0e6470348d5896e475230ec35b1a4d16464ee8121116d11e610f83210b22268c2bd847907f6100425388d528b6266461c886d0ffe43d44d145918b22187246cc4a711e9220e7e58f8905be3d3a33bc57b105643d230ec36308f20b4c19080910b920ff42ed89b90c3a30ac4d886d50d8e3e447e5953b11be4a4c4de896f07922fa44318c388c3b024430e44798122164430e8091043e16444c6894d185604ec4d88091135a175c2e483fb0cd219847cf84791f8d087e10f8399064219dc4b08ed312a519de2c8832101220fec20089b9094e19dc46c945b0af6220c4d88911905a243688b8c3891d315ec87a421f843e129c048859111b1087e1ae8677005600842008be70276243447486bf18aa0b1410f490d864202443e989b891d319dc2bd8dff10da1ffc2c88883aa76167a440c3d31c4919de04883fd252619dc2c8896e8cef19dc190881d812216444dc47d38156549a33bc0910cee1f4c19a859112991f4e2bd83990f8f374c97747ad8ffe43d23d3c74f0e2d19de2bd8399094e19dc3958dff0d7e0d74048859111b251d40f9890d0cce26b233bc3fd2526237c048886310de1da433b87a70f5a16444de47ad876e2fa23d3d10522220ff494988df130e503c36b85330dbb055c8784677a5de0f741de89868c8f2744a0f89248c3b129c46c45f18b2614b22dcc6610cc62442274ccb720790fc625388e8857b099415e937c841b0f348fb409181220fc4224820d07f632947ce43f187f608341fe8f96841b024421e845507fa32947d6409187f63e6c1fd864701220834274823907e208dc2dc823107fa10ec021901b00de42ac001870f218e1e9c86243f1a0d210ec8374091812208342f882372012191c36e83f10122083433b83fb212e437430e87d28dbb024410685f10462408a1f8d057012308342f88239046208dc32383fb0e1e1c24048903320563fbc806905320aa010c03787a6812317c4384870f041a08e411882370cee191c1fd83f10c4201bc3d680910f52468c36e8ff920d2424c2f795728dbb08342f8823104721c243238677046e1c3c1f886210dba01bc04887a923460fec3d687c701ee3b0a3e3c267010502462eb85d124a6083c14487c701221a3480947c78bae174434690de8f5b423c8008fdf20e2436c02187a78f4e024236ec6470cee08342f88237046208e4387870907e218841fd8c490f52468c36e956f211d1b763238677041a17c411b823104721c3c38483f10c4231243d491a307f612ac36e85ef04ce07b430e906720d11b763238677041a17c411b823104721744387870907e2188462487ad103a175c7f89005200e0c3c80186af0dba1cb4344461d84ce3b621f8c3f107f6405c7f6901d203e40840ec85f500863b54357861d0f36196c41a45f187f619dc3238fc5087e423c35185f08ef31d3c7e746778bae172433442bd8f8e0af2324c3d326ad191e1fe8faa8be3413421f90328b730ff41fd877889d313a4842843f218113a6222843b21190ffe81984412079083666183fb07fa0ffc274820d0bae172422584570be239742dc80030e1e420483f86470cd2108483d46478d5e115c22583fd07f614fc2a28647202a08ac7fb80350be64c9c16f8e028be30fec1fe83ff09d21c542dc44e9aa22112c230845720f10ffe1fe83fb07fe2ff4a898bf91d09108633089ca87ff0ffc10685d70b920ff421084e9087a14fc4e586690cc239da274c3fd20da10861ff83fd17fa39cc74585f1122e19dc4eb84e911061084396820d13ca15dc4408c05096a0fec1fe95131d0a0fc42dc8003239a1d24746882b105a267435792350f6a445c1cc86490e55220e4f585d70ba232aa33bc5d117fa0ff47458e7307fe175c2008c011d1a14b42cb86891d121abc30e85f107e219ec4418677246930065fe83fb07fa544c0018e84922f17245fe83fb07fa544c74285d70802140c2ab86691d0e245c001852c97fb0ff41ff843d1c812fe638785b8922f19844e248df8b2e245a1ffc3fb1c7d08361fd83fd041a237c65d83ff087a112c5fc8cda87ff237c65d83fb07fa08341ff8bfd19b50ffe46f8cbb07f60ff41068c0108ae0ffc84148df87f60ff410688df180a336e1ff85b899870ff41fd8f9b1f5611047224cab8d1219ec7444c0587fa))) (q (q (ReplayFast.packedGroup 6 0x33c42778b6b087a467c67543819a021c3c034812b07020de41f285650aba1c7c1c3856b0e120cac2988c270a0614d42028b6716a22d745b18b610db214ec7024405886a101430845358ad61594298838707020cac6ab8caf1ace14d46bc461180da0e2c1bc82bb0c2209fc56a44058ad61c3c2ae850300da0e2c1bc871f1812184413f82bb15962b3c56c8ad3080a2b42308c723237d182e19c944482570b4c38782e1008e15742b587090256067c0858151184e140a095c70f07020de41f285650aba1c7c3a785ab046201b4095860b19ad04ae2b585650a620e1c1c0832b196203dc095460b85be33f229ac3110a2e2d5a170c06d0a6a342c69182e118f114d66c982df05c63212241caa916e24ef45e443858c7a4a72178c06d1a4a0b7464f412b87160e041548d9718ba36246ab8d2d0a2e0a3c095406980d223d20ecc06308964a42034c06900da237c0ec8087047d076666f81d9070a18c20ecccdf0c16076429a8409096a032c62784490d463cec20441d999be01a430588df1a021c4438588230d7620ec34881d91832354492480f718e90766474806d0d7620f441d91a303b234449a480f9186507668f6869103b203dc63441d980da144c9058d0501f24d2461440698c1612d4680806d0e1608b435c82f117d630645ff81d90bd218441fa85350e2248bc60a8c07107a20ec357851323da214c93786e10db610a41e180690d02120c9d742f18d720bc4680870b00da335c67f8ceb19e217a493992551ad92586030957a928301b466b48f591be33d2474c06d047d208e03685e90bca348a35dd35b0c7618446a8460b99be237c30588230d7637943528e0c8d77208c35386ba9047208c39186010cd5208e036838b06f209f489889a28c17237c67a860b0d4e30d46d08823180623ec0368f4d00861c8c40f87a30cd21fac2ff8df1186e3782411c82300da0e2c1bc8e2e904703cc4d9460b91be208c46f8d010c161a8c3528de48c1737a470684510e220064706806d0e461c843058e1f11d2183430a85df03c63512474c06d1a36010c5f78df891bf1c5468048d98cfe19ec5a648c98676217245ec01907a2093c16287d91aaa06d4aa592b7005a53cc994485b87060dd417d47fb8032035476247ad819e052a301c0190c06376a2ebc0152489172600c86f9197911e68878ab6803311e400c4537a88e441c8eb44a5901a1fea200c7ad10d90fee96d882c87e30e4c19d83dc803300644eb40218b2a1cfa00cc019004100ae2bc8c248043008401589a9064315ec612401987f6155c25288e9105644441f883fb0aae0064252802b004216642eb85c90cd20c8429b80d926110fee2bd8c2507f50fc6200953707e10fee015859907f62362338c4bf0c8f19eca9043fb985e0c862eb85c90ce200843a789b0803300ac474882b105a441488b83210af6006495889408033511c1cc86471bfe1cac00c86bf0cb21e7a190cc0511b106fe1cb8d38804f0e940df402187f625ac46f8027004230041908bf912c10c861fd80270bae172406c866906c64bea013c3fb0752175c2e4802701b219a497c8c54804f23244f28c970642009c46f85a11056444442d91d711e9216e4f28c970642009c46f85a1105a1e14415911107f6216c45e91d92912261c87f896691eb4414a0289409193279464b8321004e237c2d0882b220a0fec47a944710b6232264bc3210af6009a62ac3fb0bae172406c894700323a5c3348cce92c323644b08e1924f93016a2389608ba315f461243fd87960ff2010c3fb0752452c1fd85d1004255648c34c01879a455a5fec3a922952fe606f896b12c253bc75c4be781b209f22dcc1590bf90ff619f932487f70c842dc84cb07fa0fec32280ad08f527c61e488c293d73a847a5826b1f5d1d869f1918e8cdb1d8439545b98bae172433689e50b723ef24f2c321097e009a4d1c38b134527762c084cf024650524ebc321004d27466749536931b0e9c4c649cba9ba510a4e2c0c1020126f6247848d1d4d26e61dd955a936316e47f049ad9f323a8c7de49a380da09fa4c9c0ab020525ee1b38c8e87430e8413481bc8f1319943c4496b8bae174446f8688928f0eac1f248df864200ac01348a78156132a443d4a319212176a9b91131b551e3e3c795368bb70d3ca2f402b8056267423c88df0a6f14dc1cc839f128d14de76988a71325129e25f85da8803129c443402b88f226740158021080200ac0108345126a237c0bd440182f221741fe84010b2e1bb429b48b1a22646d244ac57b2ac1217625f88948f1f1e3c42e48958af61684415911112d622c4648889492d747644bd83bb12d526763a485b292f74764461897a933352b43f0498187323b4a490c3cf1241258625388c892431d24a1145db8a82176ca9b48a7877615ec4e288a711df15040ad94f4900320042cd48b7a39e0f7240ed1111921176e3c7859c89f70f4c1a586ef26ea4ed2210c3c52ab9087e25c8481272502463638ef6803300ac00c83b101b253940a881c2804f02442eb85d10b92176c25388ef004e0e641cf83a31346258449080d90cd210847798ccf25f5009e2eb85c90056008400c8027043e271c3348421191e3f84431874909f5164625c941889f7441425388ef075627c49df94271301087e4d184fb0b22087c45b833b13321f8488b881c9333129c47785d70ba2) (ReplayFast.packedGroup 6 0x16a616f8d52858f162c2ec85d30b9617742c984d90b52141426482c6919b078c6068c050e8e23342c193bd128a258c1dd88df2abe0ccc5e4815702b6250c2868956919b232c46888f118720e4c19d83bb0b021b1ca8494452aae0ae443188cd117e36dc4624c05981a172c2ee84e50daa00a400b814b180a232c3638f04980b30544a291e10f061e1488887e12a6e255c60291d9128530161dd86cb180a258c19981be982b1b1c2e585dd09ca1b547824c0d911e4ef44424c098242048c465451d99023eac7e6851d1e1d301e0b9850c980b078c6fa850c9807078c0f38c9103a2370c4a14bff90f64f6a5fcc39d276d2fd6233852c97d7165ca4c4bc997920cdc19a88969793223c19c89448423005c01481e703c20bf417d86d3029900062f4935b042220f400092f69767078c0f386f506512dae1dd8d7113712d8647e8889023e22fa5aec1911c892d5e56a8f5304ca3de256ac26b04d23d1a565c4a11c810c6e19a831a93cb0f4412782af03620ec41c782cb059a180c06980db0059275e25c93cc8147028c0fa823a9367189c95249b1855e0e1c15449a9a50207424c3c5810eb125ae697878292cf199c47a494d856a47c24a4c7470f5925062a0859e8813102461c492f86c2251a47ac39927ea0f7a301c24f0552450c301827c91d30d740d4474b8b2a1d2c1e7874091bf0e5c4a681be909f045c3c28ec6909b44448784827877a208e1c98589276d202e05481ae8f5b1634a2046fd899216c213ac27504f20e3a370d3270d5e1e6c42986e08def165434746f386220c3480846eb9e520c3c78f40a58972212204dc0a5013600b2371c03708a6018437145cf8172013400c42238b9a0d1416285cf0b86088a365c6ef17e91aee03e84308d6b15dc2cf469390c621b4888876703a6003e763800f0edd1a062c992b28b3b53dc2ce466d8c9e197605d84868033006488d42c780320b1a09bc019026d18ce00c95068c6300646dd461f803245f2308c0191a05178600c8d4e8bbf00643654571803248fa2b7c0191979159600c93128abb0064427428580320a1212bc01904ad153600c8de68a6b006437e440580321baa1c3c0191bb50e1600c86b484470064111438180321bca192c01922fd0bce00c93fe85e300648bc42ed8032484a170c01924050b0e00c85de805b00640164219a332173424341f18b2e1bb439f41ed8af619b2095c4cf0b025052034c04b0829016e20286b9003207b429a82ed080a078c095863900d201b4391856f0e4215942ae856b03e23fcc30982f10586086431985df104e1784170922f107647b495482f30852329c5f5805b064a432210cc0190ad615bc03685650aba3fcc17881e30e461c8438f852d179a1c6430292030bbe347c10c86f6858710140f681f10ad615bc03685650aba3fcc1788069025614d4176863906f20e1c16186d70a5a2db4aa287188587006420281ed03e215ac2b7806d0aca15747f982f10256184c1fa80690a6a0bb40f182070e461c841bc871f070e349431985df104e178430082fd245e346c4a48b7116da20ec29786f502ae08945a991e507862b3c5d9865d058620d2178c06d0a1e144c28a8d250d26329a0f8c01900d204ac202853505da078c03687230e420de42b2871f070e15ac2f483810c0a447c2ef82fb0c1a18cc31d852d107a468c1788b7116da07c410e803f16a61b6464f42f1803204ac2f48069080a0bb4390872303c614d41c086050bbe183431d883f103620ec8f6883d234601b41c38379223e0bec36a84e50ad61594319852d0d7e07b438f82f1070a497c2898001179a153440f82190af6550c59c8409a6de218a1c2cd8305ba3232178c2f11b2d0e0600c812b00d2101429a81e30c721c8c39083810c0231042ef438180d204ac2f4840503da0bb431c83811b1a373470f8613245e0b7c41e883b234647b438c81f12552000466284290a1e1a4a1c0c06d070e0de403482fd025617a420281ed0a6a0bb41c2838105c2184c9178055107a20ec42091a323da0cbc0f792a919c600640f182df188631146668c1500fe042c0cf87ad00590e16036838706f201a417e82ed0cc6268c56741ed8a6a0bb4095806900da15bc2b2855d0ad634546c485e908123714917883d2346477c649911f1c020e1499381ed007624bc8988d6704ce37e229ac2ed080a04ac03485351b4a1ae40368d150bd21c846e28c63245e0b4c1c2883d22da468c6268c3f0106139436a85ff0cca37e229ac2ed025601a468084091282339c67185e9109a14d4308861f1baa15c402185e90e4245b48d18c4d187e020c0f884e505a61b542ff86651b9918462f4872117fe3054631922f05a620f48b691a3189a30fc04184e50daa17fc3338c0c8a6b14d46754571907a35b43818dd88a6b1d7c42685e90e42184c631922f05a620f441d916d23da313495484e50a6a327436a85ff101514d665184b38216067c023857088131ae420242ed880a04ac204812b080a14d435c86391b8a12cc17686a31acd14d6230844908b61ae45ff8dc1019637343518d5e88131ae420444ef866a4bba202c12b0c7201a4036823c870b362416f8e008703375416f8d82825733d4095872100d21c8c00c94ff070904ae67a80691a0201b41bc838702561c3c17e412b9a0201a467a8381184e01cc387812b0ad615742818ce719fa)) (q (ReplayFast.packedGroup 6 0x380c14b489186a6024447c82bb11651b861a988590052005c0a5801f03c21c5438781791dce48cc7a48f9105c6223a30bc3530052005c0a585d90ba6078c0f08307069e4eb43878709190a0cb44be86f30d16328c7728f7b0a1e3db47a38f7d1efe00fc30b86e0911714041a985d90b96078c1ad8211275a53fc1b886450cd622447b68f811ef21c248db8663111522462ec85cb042219ac1c8837106a6174c0f181e50de60aa415580f30d1222041a981e111221d1c45988fd96ae265475348b39112222c484891c91230d4c0f08eab1f2a2d5c445450186a6005c00f81e1004a14041ad93ad0c661c3c38295011f021bcc6428f951eb23f84133888a91070784441450186a602440f08501116624744ae833b11220d3c441cf6d1e92099c441489186a602444ae88b306762242441c5d9275a352c7c645018a0223e42bd88fd110622244ef94c310de1da44dc49df8cce228a4cacad513bd220e19d85d90b96078c0f0866b11064eb411f834f015a265448449df9d36099c74e490992022424977854b098e5552441c1e10c8a26944ef8f6d1e92099c484854b1105277e0f087151eb23e047e782670a9624224d2cfe10e2a3e3247ec8fd2a02265633182bb1ef10b9616082e492fb078c0f383d3270d14061a98501275a1c3c3828f811f2a1bcc64288588a031c4438981e303c208fc28080f91fb23e043538fc28a03172c2ee86d509ca078494785011eb23aac7ec8f811f9e3e9c1328c64927b15ec6ff47878f0e0f72495d27d249a510a493c117291d243e6d587df0fc244443c291e123b225d247cc393072a23f2448c95d12fa22cc1dd839319d913d62a386b485bb13d416e88a889eb302427a895490b32f2442c488b920a222419c890090b3250c4b4833b11211c9e1d18ed28de71bcc47c82bb12551bce15b82b912090d4e0f381e10e4e0dc4445835705fa21641a946eb921e1bcc3758f208de70c5c379900a921f40b43798f2891c30e8c33184c71b1d22fe34180eb286d222e39383cd07960f3c1da890f1116258c4918983127a0e7c12482c106de1e449cc91d91171222e4878727117e4e641e583cd1252007c01481792992222a45fd447121e1c9c1e5887b0f2e22fc4708942917f21d488b8727079622fc480941f12e122fe43d879710ea1c9c1da82c1297622fa487c727079a0f3c493892311fa23e41cf944710ea445c647890e924f17642e5866b0ba61c9c90b8995079a0f3c4d28963124e198ca3b49a58e4e0f341e583cf076a26941d18983127a0b0464a824923e526962ec85cb0cd6174c3939217079a0f2c4d2866328ee24a24d2d429192926561638727079a0f2c1e7891d13da25f449c829b12b923869cc91d9111d22fe8ec939911111c9e1b0872706f20f921a9c353275922163318661121d1c9e1b0872707ca0e441d383ab110a23f49d683ed117e078c0f381e10e9a1d24384891d12460ca448083c30b12325c43a882d119b1ccc34b85a0910b198c393c02f228e22141d383610bb2078c0f281e1275a0fb4393870f1a9603cc7bc8f8d1ea63d947ee82a91d7a0b7c1478926910b078c0f0836104751c9e2ec8d4b03c23a9c7c683ed1ea62d5c38788fd05be3f721f0c1e503ce0ea4a8a950d071d0b76447812911090b1e9cb809082471324911409198ea005c0148123128a225c048858b284226949f6867b058e4f640a588d1023e327a163c5d90b96241433586631fb5024644b89450b96005c01485dd0daa054404889948247048c2c69421058e0e6463a85d90b964f6433582dd1112329449142dd8b1a50841cc82bb0cc63f8416e8fdd0e4e1c444378f8d0ed20cec90688b885bb198c0f08f5305760b7c1f087e1222e3272163c1230b1a0e649ec88fd28420aec614412398ea172c00b80290bba052c16386d5181a048c465895502422332091c2dd024613d608f88e085bb007c0148ef70d8e277c3a386cb02f213d44ba42c78b1650840148c75002e052c1cc93ed193e0b1c60c82dd18aa305444288f1194b0cec8a24c15823e305262ac39911963154614858910ea1a8c6ac42dd83c23f4c16e8ca49833162c63a8ca70e2a1c3c4479119194648ca163c58b2842139463a82c71831329e2e9801f03c21c5438787092232220c8bb8ca3190248cc45642dd9fb20b747a84ca58cf6258a16ec2dd05c63e2c3888fd4993f162ca1093ed1df63bd46528c9f1de132960f08ee30b1631d40f187150e1e1c2477391191dee2f2465182df065a250a651c01f005205ea64fc5d90b961a543348ef28123048c0484c29928a43e44b14c0d98ea3034454473f8bb2174c3a08c290e7d32761cc8c8f21f227324c7c9452796263a2d4cf591f2a0b742d44c978f0a445c98f912d1e91313619a8c4c992717642e583b1191b19a4a8a4c8583c6079c7fe4c7986ca202a63ac36518c531a66d5833318c702a4a7f4c5d815206b262ad2b112c5313e2c59420989b35749794c45a22e1e141cf931f225a3fd24efc8e1104e277a464c393119131061a78c358c8a1c62472c3bd11c930ce1dd88e498530f5434648e5987244ac1f842c78052005c0a5801f11ca047c4aa8945058e0e5c0bd89572a6e056c88887df1852258c0df81971e7d30a64a286cb12862f2497748e59196238446882c7072623244724c19911e221444b8c1591720eec602ccad2809) (q (ReplayFast.packedGroup 6 0x3004288871f27d905363648c75029908466ac87e0829b07940f087070a0207841cb814d1b5635743f0414d866607840f2870707ae005c01493ad29fe084442c814b190a0534382887f984e1422108c333075a0842432c3d5071d174e00b801f005200942fc85d30afa271a427c39718991ce62ec85cb0cd11c1e1d88be68d631ac46d546c986a61c1a000c84f1fca0dc4000885106a5000642781e31ece0dc400f802900020f541e987391fc61b2418783171f1e3c4c1b281788d930ed44b4892905720e641ef87e1222e323c4b840018e9e0b1c000809111a20d6c3644001858e16341f1835b05a607847aa81e31ece079c7c782fd0e1e1c0c7e98fc91fc60c3c000843908aa447c7d0484f909e1cf49f648518bb2172c646484f86e217642e58c8d0f1707847ac8f810bb2172c33583531fc2099c383c26112091b7601d8d9523d51a4e4688945002e00a4a4f88968ba7161c2fc43e187c20d4a288c3cd07c112263c2882d1841107e2ca87428767231433e88f086630e5c2c381ba83af19f48d6415d82ba25120b0c5010afa057420f815d029a14041cb81e303c2058419883bb0766301c45c8c970fc2075a1d9c3bb09b20e5c00b802906660d441ee8787029622e43ef86bf2232155c611433197d60f4c0ab8bb306660b761dd89a882c3078c0f381610dde0f4c1988351065105860b088b906a2318a0b0c15d0a020eec048839707ae07840eb87e102c20d443a78c4483af32b4399857d072e0f741ef931f105a1a7c2d041618afa1f843f18785222e1ffca44876f0b42382c451415d829a1394048850112ba0ecc0ae882b105a44443c2911721e624f408b86bf0d26255c0b09537111d058643f81d7030a0eec0e990f100ca0584007415d8766139424482dd0d7e354c0ae893c8913078c00b8029022e052c87983510f06301c888910512ae0eec8788c031262145c1e9872f12c50b761d9857d072e0b740de87830f1a4444437869326ca255c49885a1129e43c424485110f690b761cb85d30f1a21bc16e469389b2446437a85570dba14c22e9c3b309ca0e5c87982dd02bb21fc0f181d710c644440ae818506a2301c4ab83bb03a643c403281610d250576431911110de223c0ae818921e10ece1eb8943076631d442c43b3929e0e5c4cc92ee85bb15f42d08e0b129d0536280814d076625542e982dd111e43cc3c2882d09e9174e1cb879d18d10ece014801702a64ef41d9857d1152107e1dd8bf887674ef40f1836507664c7c19a8791105a25d460389d3126214fc8788d3b135d0ece1cb8dab072e078464b87e0829b0244280895d277a2762048c501029a0ecc20f83d7012208441b883ad0e0e0f5c04887470f420eec2e9470787ae02440f082b1109e1c1a39fc6bf124d0ece1eb83b28e0f27344e089228bbb44d415d94ec883f05341eb809106ba14041eb80910b26107c1dd83d70d920dc41d687a10ba707843c585dc883f1d1c376873e864f0eb436443038776555a159c2490cfe219489a415d872e1da46d5414d82ba165428083d7002e00a40f381e101221d1c91482b30e820c9c20f83330e0e4e6c0a68303075a0eec2c48397121e174a20fc029003e05743a385952452060c19383d7012217642e58211075a19ac20f45d3aaae222220fc5d3002e007c01481e1004a4e6c2d8814d01ba13249199177113a22b4444841f13d50c9e0ae87470b2a0f5c0488029003e48a40c1835d18b90ace1eb809106e20acc1ae86c885670dc41eb80910e8e165400b802903ce078410882b30e0e0c0c9cd814c85671d1c2ca873e82bb0c9c1eb809102ba0ccc1598211075a0dc428081e1109f1e2c3d0c1e303ca1bcc9f682aa8f171624a84920d0d7e1f844278300864f0f5c048815d06660acc108837103c6007c01481e711720ce419389828567057419983d70122140415983bb0bbb1624aab878b0d910ace280815d077a0ccc1eb8091003e00a42ee818303520ccc364837103c6079408b8ec70f0644145f482b3288e24a2364c1e703c20bee17e8d2b05f517761de8589072e078c0f391c30bba0dc436b8e288bbb078c0f381e10d91057628085dd02b91e2e1d689228bbb0e5c1dd85dd0f16055c4d445dd87ae02441ae85dc8f1707841eb809106ba0e5c0f191952a521afc3c346c9865a0ca40ab837103a20bec3c88117259d17762e985dd0e023e4c7c483d70122007c0f086c913ce144c8bb8f8482bb0f5c04885d303c6007c01485dd03ce0574380834504220dc4193c17b064d1b261de83970b121e2a0aec3d701220d6c014801f07ae0244364817f0a020e5c0f08211075a05744bc89e70b120edc3c5c78724c2237a0aec78b1306057445c478b877a0e5c1ee87df220a311c48086e18cc63042364c1e3068a328c19646b18fbe4444882892a8c2f0ce4676450198ea0f5c280809104c20eb41ad82108a030e644758ed311b50ece1ad809085c702443a7426198ea140400b802903c20094445814b04c23d647c08efb16c2099406e8eaa84c3140444581e303c20a5c13082e3275a08fc1a780ad11210b8e30b86e084c309847be42978e1e1c449d642618a020d4c014801702963b9416e84e516c233740f08f4719be23e42f982e3052e232c3d088510d92540435883b31ef22d5c8a382610ede0ed43c548b39e8e3df47bf8f751dca17cc35784f305c6) (ReplayFast.packedGroup 6 0x1a4440d832f249222447608ea926be173c47c8c810a9d01667c980671ed208b472580351efe01640198fcd03423c5402f818f26ce0cf42f4405980b201760338f6880b308b4725844d08dd00ce0198f7e807f1ae47b44033806601647eb803f08e21ea201fc05d234a3d5a019c03f1d8201640198fb51fae01ec044807080f71ea47eb40339c9601ec77c803300b23f5ca578fcc80f701647eb805d1eae1a747f186090bc61faa038c4632481017601f8ec100b201740f58fdf1c963f5c0388fb5089a1a9c0318fc126ce03d4754407180763da47eb80a70c6a0a9c935405d9fae023406587a8807f017401f8e4b08ce11c4038403f80ba10e403d8f5700b23f5c77c803f267a11cc3b68fdf2346180440f8259108e029a239c05903d71a8c7eb405d80f63d5c02c8fd708e6392c02e86a31fbe44c4754936703d61a7422680111fc64afc7da4473809607aa237c6b91f6907ae35191271fbd02363518fde811318b4053407b80b23f5c8d2807b0fae3ed203dc6090d4612ac44440599df201647608f7f00f63ed42858e4b00664cbc7b4803b1eae46ac0408f1518d608d47c9407b9efe3be403d8fc1266a11bc7548c27234a392c7ab80891f9901ee02c8c7c80e33ed42518fc080b33be402c807900e201f403d8f151c963ed47b48033092501667e691ab1f6a07ac7ab82371c9608ac7b48ef9032a00cc03080590fde112c78a850f011a1dac3488c3b26da4992232c6d30e2d07ae77c80671ed23dfc2328fc1266a4c6c7548fb51f9a1b8c044c265007e06540318c6f01123f9c3b691a303d61c4c7c944659df2019c7b48f7f007e17ec7e6860f087211cc2328e4b1f6a065403184a1067a22267f187eba4f63f7a307cfcd1efe183c371c2311c95183e25a803f010e11740ca8105011e44c43b68fdf234631c2249c0591f99022e0cc8fcc80cf3dfc01dc03b1f6a022c72580671f4a142c7eb87a90116392c01d8fb500ce3e94285849280cf019c3078fc080cf019c760808b1c9600ec7da869f1fc64d7c23689088c1f019c760808b1c9600ec7da931b09270b647eb80a78d3a3f8a033c08b1c9600ec7da807700ce3f0435392971fad019e0458e4b00ce03e4754406780ce17d40458e4b00763ed4132937d01661e6c36e8691091e494c7e082d91fc5022e0458fa508d2029c7eb808b1f4a17d401a806100763ed42498ec126363f0444486e323fe3f8c246825925363f7a053c08b1f4a00ec7da86a30c1e1a747ef828922ce3f8a045c06100763ed40538fd70116494c9248fe31d824d7c3ebc4630f531a9c7e0408b806a1ea434891a301164d2463884390bd33aa48988fde814f00d4030803b1f6a119405385e91d820a3c99e876d0ed6468c3488c71041e3f7c2da9131262a3aa22f4c03b1f6a4d7c4448fe2814f3f3422e80a71f81124e147849318e2020c7ef82590c1e17a47eb460f80c211643078691011517a694d8fe308d22222249c7a3065e4cf4234c4571f99029e01d8fb52636142c99a80fa8077029c01d8e4b08963f32061c6a50e55029e0538e4b0077030c01d8fc0814f029c310806f006a124c7e084691d52154c5fb85ef11120a247ef92e11fc5124e01a80a70c4201bc2508fe312c2188c3b6876b23461a44638820f1fbe0a249354469806a029c99a8fa50bea11a43cd8c7123d6122e47d8fde88d318843488c491239029e0378fd70bd2248c0538e4b0d4e154c4878fc0814f3f5c491869d01863f0449393490f361e8c351869123da1fac7ef92492416032c7d280a708d2124c24589d7099e1f5a491c9231fad249e7eb890f124711247e6490f9d5201bc4878e4b01161a4468b891d81ea3b02045c0350ed6022a487c5e925a21a4407992491d8124263538fd68187128c76080c301e63aa2061c4a11fc61a9c7eb86230d4a3f7c7f5864d0e1e030c7f3879b266100ee31080f901ee3aa476082650076312476c87a91f4a468c613881f1fad22264b09201111124069548f1491f306540c78ef90b9e3c52478c6e9059a0caa475c64325fd236e2c284810aa9000e38b80030e3905fe00a801102fd232e0d982f32a9523164548df49173093c41748b78cc2332a10fc5850cc2087c39548ad815606b2447c597111d22a61cc87912222445c3ef882b29860f7c35285a091470e5c3ef87e122221e14878818b03750a961e982a48ae30d142b8427580da09d244ec3cd125d13ee3a484fa912301848d3488f82e651b22e9c2b70ba513fe2b084fe91171bbc4be488980c2494a427c351180d0f9e1d483e6900f0d1449a425786fa095a3e2c07d182d1b2e3a386ca86f30de44d142d988d64b02135c39b05b1097e135825e8e730a6482846c9856e52a22b8c3d10ae1174e1d18d868a9b0d142a6455380764dca27fc56d09fd08062fb82008a030d74a66438b86a24ea212bc38b04ad12c61e7874905610da61dc855309621f14403836919310b1e45b859e851734bc4154161875a0b1a0a6c6c9111605320aec1e503ce1c7c1e7838e829b053436481e503c21ce4a8a828121f60e441d8888f02ba0304280809102c20ee42e980c103c607843b787830f1a21bc89182d705be1f541458f4482c3024428081e11272213c0b08928829b1b240a688890e72223e0f081e50e0e234414090fb01821dbc3c6886f131d222644486c891170ea4428488983c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x400b8f7903ca07843838884802f0004024802903ca078438385d90b96078c00b823f0cd61bcc1ea814d05522d5c07986631d4d005e63a80010052024411c80a7029a07940f087070092005c00f80250e1e220c445863310b1029e0f281e10e0e1e2a048c00103ca078438381e304760ccc2ec85cb0cd622144d24029800201240f381e100520b8c1d7835b052e0bf2014c5cb0bb20004649866b0092007c0148261120a198c83086f30f4231d41e8889702f225a40ac8f428093324c1a9400180920d4c05383a904b20304a8a8659005e05740a68cdf07c214440008ccb0765012602480910162079c14b91e904c102460248c750122005c01481e1029602c414b874f04c2222c12c8859029a3db438588b2816302c47c0404991a231d42ec85cb03c203944688259029a01243494091812204240b08850821323442ec85cb03c20396482866b0cc62d5c66540b185760532053c1e503c24a541a9408f897e363a046c7471fc1022e25f867f01d60da4a754089a3b2444c8764083899248e203dc37f0ace1d0a038c9bd1d3d019e05986dc80c719846084061935a26f4248405f8746507c33393ba80b315ec9e38c3880ab0eb496e404986b60c9a021c3d5083d010669983de807f15ec47a40378bbe00da01dc0530a1100de2c78325223100ce0ff86308063090c024823c803300647eb80311f4a00cc22a8fcc80673dfc7e680191fae1a747f1808d003200c4019803f08f600ec7b48fa51c9600dc3269167054e3b0499e876d22da30dc9578fe6807700c47d280191fae179c9ad80331c9600c47d280191fae3f3401d8f5703c2018441d88410d220cbc924883711223b0447c8ea8806700647eb80311f4a00cc02a8f6880673dfc01f80191fae00cc3098fb508d61ea2019cf7f00623e9400c8fd70bce010c34e86a71fc63f0416c803300623e9400c8fd70bce20f48b6840d09ca20ec8f6803f08d63f347da8bef00824aa47f38ef91e2a067c259810b0f4a3d5a021c0311f4a010c1148f56807f00fc7bf8841065e20ec348805f1f6a00c47d280591c9600dc00c8fd7267a3b049af92411fc618d45fd8f6880bf00c47d280591c9600dc00c94a51fad00fe0188fa500323f5c2f3922f0c7600fc7da405d8d72090a01fc0191fae185401f405980323f5c02e8fb50c2601647b480311f4a3f34114822d1eae3e4c3af8eb71df220f441d84b323da240202ec03f00b300c47d280191fae01567bf80551d82179c924869110764d6a02acf7f00aa03dc7e040559212006600c8e4b00aa01647b4401980be01547b480311f4a00dc03180190f5e0cbc053401980aa3da40188fa5006e006403387ec803301747ab80551ed201840188fa5006e00647da807b1e2a02047e691a1186e3f047f380830b6a17b410780711fbd020e0188fa508160104246848f1df23f7c4998ea880f700647da80551ed201840188fa5006e0c3498885b70416186c20582891fc64b847ef848d1f824c6c7bf8c6b1d81006602a8f6900623e9401b80190fea019e3b880a6803301547b49265061230ec144882100ba3d5c905801900ce3f7a00cc06100623e9401b81db0bda189420584cf0afe120400c88090eda1d8c61e852280e30a24033c0551ed24b848ae8f7e8033120478a81e100623e941f984cf080e15fc40487630a46010477c806700a61d5405880e500323b02033c4d1021220a202ec05500b9018e01884691f4901560188fa50462392c23480671df200c47d2822b1eae17d41188e4b045e3e4c7bf81e300aa3ed403185531d5201ec3b691a300e101ee0188fa5006e4cf4650808880e300c47d2822b1eae3dfc1188e4b006e31c4245808280ab00c47d282311c9600dc1178f9304563d5c038876d23464c9c02a407180ce3be40188fa50462392c01b822f1f263dfc1158f5703c64cf46508ec11e2a4c6c2e78fc119123aa2033c0311f4a08c47258037045e3e4c1158f5703261f9c3d1832f26f23b040338fb526363f04229882480cf1104303405f9f261c547f540559fce1c3c7f540318062392c02a8fd700be08c47b4405f80aa3f5c0188e4b00b308dc7bf803b1ead01560188e4b00b211c402f4033a45e3ed2018c0671fae015478a80311f6a02048d540318066019c7eb80711eae08d47c980551e2a08ac7b4810b1f9a06640f0844b00f63b0403c85cf1d5200c404787ef0ed6143c3489265060e060a03dc0711eae019c7eb822b1ed23f3422582351f2606647bf877d1a2d01560338fd71f9a01c47ab82351f2601547da883904563da202ac03300ce3f5c02a931880e3017401980671fae3f3402a93191f6a157c7f38071045e3e4a038c5f3006a310c16f934e80cf00cc02c843900e23da40338fb50c26157c7f38fcd00f63d5c30c88310332063c41d8f931e2a47b403f831f17da46c203dc07100f63da2038c07100b210e404589611ead022e02c843911223aa4019808b05de1b947ef86a31efd022e02c8f9300e210e4045808e80e3185402c843900e200ca053cc3d1f99022678a85cf1d8101ee03382271f263f347da861300b210e40198199011e01c6197855f10824b2c7f3406780b2118c02fcfc10d4e3dfa02cc059066618e4019911f0e310166019911f1fce17947c980591eae078499d84e50466089c7e68f7f1c963da4230935b0d3a20ec41f88411fc6) (ReplayFast.packedGroup 6 0x269c627899682d30c2c16f8169092223cc24988731175124e00389bb06a627a42a1858902b60f82248c5952741123e1fc83f507ee12b4a40851e84c30fe41fa826082d3488c25a8169137d0b7e185848f05be51244f042df8e9a30ac1d5800707ea0fdc3d685b1117626ec25a854305be20543b284af01d64e9449f448f86160d4ca2489e886170c2c1938467800e119c4c5430b8e9a16c425a830a891b16141f0430b87ea0fdc185448b8afe126425284f888c70f14231446787ea0fdc25e830a86a7122c193846706a5122e1938467134e119c006c327000e262c1f983f907ee50842ba899109860032233c59308ce1d34a3c446787e6001c233874d1f9e3e9ca1791c1082a3f6402584611c99119e246848b000e119c46b448d8972122e3a6800707e63f3c7d3942f08261d5c4df86051df613cc7f443e187f20fd41f04473a22e1e14763873f22450dae2c99250864f102c003836b0b1a4f64a10839908e60c9c4e74473937649fc4854327897a0c9a238c5170e5d11be02d8572864f0fd41fb8326880b1624202446b885e10c42e18011082d0986130934c881712e41f983f708150c261fa83f709720c249ed446987f20fdc9d38c4688cf0fcc1fb832e88c703ac1bf436b86d6001c2318661073226ac1dd83f907ea0fdc25e87770eb21f8c40183df0d3212b2231c3f907ee517220fcc8f298a218a206c2b9073212e433f884888170e642c2866127dd101e162834318bd10161de839911be1cfc3c343e389724eba1f0c261102214821c0c4c910bd0dfe1fa83f72326074a193c30925610c2ea0283098cf62012003c4c9000e16c2179c3f907ee15543cc81d0810719ec8d640078e9a001c3a3830b06fe020c479836907760c22041c37f07320fe41fb858d05e6261c1308585137e0c9c0ad808313850c9e1dd89a906720cec19342f387761e443f081d12a0a06440c683f307ea0bca1bfc9a706a70d4c130858513210d4e43a9404864f254460e897286170fe41fb8589074a1ed43ac87830fbe218c3c88ec723ba314c39491d9022e1afc185832502b606246d58997291e266a192d28d03a20eec4d3430b822e0c2c9468965124a2612185c3f307ea062c0c382f39f363eac2338e44858716342d5424d8b0a198447a41238cb24592003c00707f20fdc264885f024626444d38585064905a61f983f907ee1614006c7b50fee4f92003c0070b620fcc1fa8fb708c63e9a004c0ab034d001e1dd8399058610e42cc85bf0b761d1c179850f0aa2206440b877b10a6001c45d86db00321c2c004879103a2055c4564009a22e323c4e74007873214dc1dd800d0012001c2de867b256249fc8a091ad10ea09340b4830b06dd0bce3a382c3073210e42cc800d000e0c9c1798551115e239c4f488170cf6513c3bd9141235a256419a816885e70bcc2c289cf114a443c06f84c913250bce1dd83f907ee1d6443a879103a2055c28b940f05e622ea193c3bb07320fe41fb8589064e1ed43ac87830fbe21d43c88ec71b56074408b833302ae145c0d4940f11750c9e1dd830913d10bc61fc83f706490b0e16182f107c20c9c1a9837f289e0f8c1c089d487c716341f983f907ee1604404880d09f213dc08b86c707c625641d89239284223fc25a86ab12c90dfe1fc83f711c61604a2e866111b90d4e1a9812311a50d4e2c684c9247216c43a6899a864f0d4c2c5832711ce460ca10891913d2198c15d86ab28a212d41bf435389920d4a1f0c2c307c20eec2c483f907ee15543cc878d03a61dbc06f80c1099202ac07e43e189920e942c483f907ee488c4c893fb191d0ece05581aa87031634041437fa476270a1b5c58906d3161446e43538b160fe41fb8353185616bc91d88e713d216241924353a476266a19ec66126c90b0e17882c3115d0cbe330873a864f0fcc1fa8fab1f36118c91d42c38dfa1d3444c82c311760f24193830987f20fdc2aa877728ba1da443d920d0d321cca161c74705620f54161888c85e30bc41fc83f507ee0c24290816711261b2c45d8325064f1614452430987f20fdc40887630eb221dc2ba9421280a22ea178c2f106110c961e4877717fd0c261fc83f507ee20243b1852102ae0bce05594ce85e30fe41fa85752842132405585b10b5615842c485850b020bc4290876310ee50144e742f182ae059c0d683510e22233c91b897685c7425440442df87f20fd40ad852085870b0c07583f907ea0fdc3ac85890b0a16c425a84af11ba1d9443c94470f5a273a161c0eb07ea0fdc40184af052f12d42d8426387a2085415586b107060ccc8dc426187ee0fe43ac425d87a25162116c3a51b1d01c61cc8cb51bfd01860308070845304b40ed42018c7a07cc87d82010efe094c366802c844f0dac131825d1a8606f2111c3b1039100fe3f187ff0fbe44141de857b119a00fa107c3d522ad082e354886a83ff0ae487c40378e8e0082000c001006d07ae00088ca83cf00042e7409b8002026a0f2c00113c9078e000822283c3000445e41db80021fea0d0c0010b9104de0008136833f000430f4161800217820aec0010ae10536000856e821300042b240e580021532058c0010a69029e0008404812300041c0406b80020bca024c00105e100b600082c280530004016402580d6499a00fc5132085005e0c581971e4100060f2800103c21c1c2ec85cb0cd6)) (q (ReplayFast.packedGroup 6 0xb9619b82e48aab151c5ee4553842a0d34a1e40db81b600a22a8c67f2459153e1a2930c8a9b15e4338453b872607fa29ac67f13ad148e1e8942c8a3f0e6498f8daa8a230e740de450b8b8e4b1a246c3bd091912ce1d894d08947128c25944f98af61684409941e89ef1e1488144f38cc2198c57f44df877a0edc5ce41158e4246f2007c1150051001e003800e89a3001c3ae44c3800e1d42005c007001512ce00385c0894b001c41a44a3800e1d6a030c061135912768eb8b3089330f040ac81212abd124e1d18cd889231624629426ba22e09ac8f7448f87320ee41ec87e10cc6092413587b2891b0ee45a64469879e1d24a194463858a304a166c21508c509d68a1827d0c060b3413a44638c92037c6a3442b8e924e62205c6c70f650ff634184b727610fe61e58347128d0fde3c8879306de1f3ca5f43f58cfe03ac8eb919113ad0bee1d681f3058a0bea1f9c24f287220bc33a80df13ad0fa61ca927e807f0ae401f87dc87cf0ae41dc91d2845b0e9411695250d325482045c2b90115010615c804087c30a2c61043a180ca0dfe07083498f0a445c1a44353878a12fc07587d0811f198c1d1808e860716241814349800e0e942c48ec7037a323c0838039262d0c561e49111220a0c543ea4325858a0d048dc430b8b121e0c43183a126c90c264158c2085e300fc90642df86e236fa111c79110ea1cbc94686d702ae0ff20cec2f10059001e0ce800682931b4c49240078292162400382df1342088c4f7814907ee0fe43bb887b281e1b5c2aa87990f6a1f7c0df8309064a49f449d831101be535c4bf43098292001c16f89a1072e088c4f783bd07f20fdc3da87770aaa1f7c43d879907be54cc39942df800e088c4f7814907f20fdc2c482df0eee218c43d9427226a25fc9e9891e85e70e5c0b389a885e3137c35e429f8cc20ae447a4223800e088c1bf89a0844705242c4800707f20fdc258874913c61ed43ac87830f2232448eb897f12760d2c1f3891f183e27220b4c67f078a0a7a0a4c007033a23b40b483f907ee05244ed85810446278c29d853d136e22d43da886305e227bc2348c3912fe257c1a887d285e3001c0ce88ed0292276c0b4822313c614f445a892113420fdc1fc85810f6a218ca6186611391088e003819d0292276c2c0816907f20fdc11188b505e227bc25889a107760e644c382f30fc206441ee42f1833a001c0a489db0b020bc2111c007033a05244ed858107f20fdc111946312bd088e003819d043a23b20e5c3b101b2072a0a4c19d000e27240a488ed0b1e4a6420589a0829305240608007033a23b41f983f907ee03644e4848f09190526003819d11da163c0a49169134105261dd819d000e2724003819d11da163c0a486670446247a0a4c19d000e1614476814912be04f445a821184220fc2171c57b06050a5e1b290ee84c30e7c7694071866a01c210ec13b260e50fc0ed81710126069a0cec57b07f20fdc3da867682d30c2c0b4857b04c105a6185829702d2001c4f1819d06661cb41f983f5043a22d418489db05c6257c9838be5287e343c33781db1f3e3ebc215950a8613001c6158778843b001c0ce821d12be0cec19b89a112fe14dc9a9893a843b06741998007075e48548d789db0b020c244d083bd0672555c4bf891f0dea0b1406c913b1952367c32892b5043a00b2184c333000e483c4e4893b078e0c220cec007033a268487b9504833b001c0ce88b518560d4c1aa8f88833b001c1f983f907ee06741a48e9713920fa406080d909190d2690c819d800e045c1a489db0292257c0ce897f068e3e221a4c3f907ee160498783f307f2160427c430b82d2001c18583e10692278c25889a087c3001c1a4837f881627221b4c2b91a6d0c2e003834913dd0a5e14b83c9052e001c47683f507ee19ec39988790eca12fc256429782d2239c47982970962234a14bc8f30776001c47683f507ee12fc23185a306fe231c415883301be0f548b78769095a26e433a917b118105a60b4800711da0c2c1b4816982d20f848c19469052e123e003857b0b0a272214bc0c1000e0fcc1fc83f7052d123648f86670f6a1fdc24e446788ce122e05481a488cf05ac0b781da87d3001c1f489db0afe27221f4c5770af226fa1f0c169000e0fcc1fc83f707c244a4a1f8be50aea030414bc7b50fee0c2c48f829713910f861a48353800e276c171895e86930fdc1fc857b25d10b8e1f983f907ee160436382e282d3001c0b488b50af6001c18588b4864f0eaca46430b87f20fdc974426187ea0fdc33d84bf100212b20b4c15b04c205a214bc667093909862bd83e082d3056c003848d139100361a29324800f0d24003826106160a5c0068169064e23cc2c693852532030408b89cf07e60fe41fb848a864f001c14b84670019001e130830b064e05a400383490a7626ec3d688d684c309841a4c353001a0c2c4f491cb0cea0a5c0b483f907ea0fdc4c388030959098618583e9091e1244130815b11750986006830b07d2123c2488167130a0f2c0ab81690b060c9c1a4937f06e60984195449182d2160c1f0448f82d2160c00682610e950fa60068169000e14ec29e89bb113e0fa4365894b29c625b2233d1cb091e1d2a193c74d00190a5e006874d052d098636b8260801b0c9c0068467134d123e33a86d7091d0b7e1fc83f70f6905a60b483270616) (ReplayFast.packedGroup 6 0x13e43d247ed90e227e22edc1570bb51f461d880d9228619a43afc3b1049e03649804147849e1c1a09ac147026a045607680ef005100366108579105a445c2df8115098a1f443af800d022a1f4400583b1049e03648a19301105644448ec91050cd2193468387ec822b308408a800b10561fde88890f102ae1bd42ed427587a206c41d8824f01b209d48bd42a5869e08540569354822b00343e8800b005630844169117097e06c42bc84f9022a1f9c57883af068a4b74a3582a51a0d04561e881b10762093c06c811522864c0432c89b10e56037c1b390728fdf0ec412780d922864c04334864d28711f9e27c876b84c22b32006c7d1001600343fb8c21077620ac416883322221e143b491d921e20fc40ab876b0fce1fbc3fdc9b914c91fbe37a87ef26191fde61087f70e4e299a3fbc82d222e0cf23f7c333068a36ac1ca8a628fd70d140f0400d8fa2002c0068c210dda002c68386750b2e20ac2bc84bf052500360068c208c770e5c3f5863b1b561e0c0c8884c801b15e4415882d106644443c2876923b21fbc878876b001a19c454a47ef905644448ec91050af200343f6d4051711003637a800c8fd743cc1cb863b032e36aa006c3d1105620b441991111b6e1e143b487eb077643c41f881570ed6003454547eb8f0a2a7c6298871075a2d9a3f3c3bb07e21f5e4dc8a628fa3002c44e87d08fa70eaca6c922703b51f460058d4109621f44184911123b21f4c1a587db0e4e29ca3e9c72714c91f4625883cd049e38743e8826115151f469f183088f4705641e086028a970cfc93844c18982152a3aacc5315a1002e3aa800b06420d4c3d147c9962e314c53d47a389622d123aac4b7001612c43aa85790b4220b4415910522221e8c3ce91d9280a2caa3d1c00b0962445c1e5834b128e1e8c3e887c88f470f2c1b983a91b7e1e8a3e8c2c51b7e1e8c27b8a80852745bc24084ad083a14b426687b480eb3dcc14980748f930cf41308a748f671ae4a87407581be01d47b947ada57e14b203ac28f00e917fe2ff86308f5354f407d47a5867a27ca112c2250a591e8e540878915911e86ab08b2a8f3b309451043fb83120fea179c3c105e508061ad82008f173c7478d463b8afa228a17ac6a50c7501b617a806c8aa70f442a94787875a502a35ac5390d6915ae29e89dc88d30e9c23441e387a2078a27fc56b09fd0ace15b82b28eff0e5c3c3477d874a1e723bdc3bb29e907861d681e08ef30e641634771817e00a23acc57d072e0b1a39ac3390e69191e25b84bb1741180e08f955e801712fc28787590c061dc42bd800b0ef215ec3234779877615ec2d088330ed20fc4415911123b220b488b8b4516562c7416284f91bfe541456486bf06663142005ca21077a5484a7585a1105620b44199111222e1da40e8806500151dc630187590edb2cb40158b348c07022c301476b872e43cc0c48daa8c071d6430185790a6e2ec23acc75907761dac2bd85a1105620b44199111222e1da40e881570eda2c9c1f88cc11646201c58b476d8af616844169117198228723b5c08b0eb315ec3ac8b2d14321684415911123b22c7c769826106ce2c4c0e88157100d1d8e1308a248ebf15ec2d0882b22221d6c41691170ea247643aed41f15b51d6e52091d917051d662bd860280eb040c7df80751ebd1d562bc8603878a180a01dd1a500751d4652084f914111d2e1d684f68e7f0ccc27b4735872e4bba389c39512991c36035913a8dfb0e9439a46d1a35e1b44016468b80ae11ea27bd11727aa13da110c64d0c461a2a106c35f04850796106822103c91bce0c68f388b9749ac2e546f18b2e37ea372ca572ac22e5a371c69d1f7d1b760f986db90b644ea36ac251017d1b3602580470a09172e2e5868c8d7b01cc03b87c88a5f1dbc4fa4225844a14ba35bc283260219a2357c62d0de118ce822903108ae395a2ffc5ff0c65157e0d7855f08f51aa6995852c830306047198e3d032e3912349c5c325c505563c891110f0a445c41581548c9319248234667879a093c1d49165260232cc33446498c76432c34e90ce8c771a6435190cc8c6b06cc8ce4633a71e0a02318c1f30c4b347489d461f9dfe40ac0c48f248c371c2423d46198ab2160c9e0852c8c2b1adc982450d844205dc286460f945e18261308a568c0f45c4384862929aa14ca2cec46108aa39922a5c54b0b3917d61d285f48c0703ac83945f590ea1c3443d45f389ea45ac607428b851643d22f6c4bf29cd0b8617092b48bd308c40d645e589b214b404092508bc719c45404401880230e22f0c4c30ee5177e298852d02e24afa2ecc04b224d173e2e785d9087e25ba2eccfad08b239022e7cf971f3a113471f45cb84a60a0a2e4c71f049e21922e0c5c30daa1c622dfc661298516f6141828100a60bb22ddc0bd090d16de3f187ff184116d694986b9109d16be1de882b1b3220ca2bfc57f18b1160e2ac930a8aff4f846b042e9849e09f2036c06d05d115ce2b88a3d066a28ba2b8c33906762d6a277c34f047502661ac81f3013251ba0b6c39309dd036e0b8816c81a7034c06d400ba20a1cbc88890f1127a530ca8286af0bd64a0c005456f975630e45af4567898e4732273c17127ad125e02c886310d61ff424084e7092d05b60b6802887fb0f1407583fc8acb05b409681a8813700a404d94548ac309f414085f72719))) (q (q (ReplayFast.packedGroup 6 0x7940a48123007e01540058c1d100e15ec0ab800d175a2f442a3877a83cb00fc0a48123075e52320a4c57b0016015401f812302920c9c006c941105a445c415911102460154a9b800d091209ca0a4c327175a2dcc2bd83bb1ba60fc2091c055001615ec0918149128220ac88881e52a6e2a62139cc9515d108462118425094507962bd800b00aa048c0a48941105a1e146299117105644440f293650cc60c2c1d6953715d10036a9b800d16590796a9b8b5e82932eb41fd8aaa824715ec0058055007e052409181e5001a152c53d41e5858a0cfc1d38941182620b2091c57b0016015401f8149128220b488b878511de00341b387c903ca06f40608c950e56048c3aa41e5807e015464a949314d505262bd8aab0be62f442ed8b73067e1d243778464807f0154005803f17ae05243c78bb08293002c02a803f17ae05242a0857b0dc905260058055007e2f5c2bd8941105a445c64a8b03075215ec4a0882d222e20ac888854102b6230c006827306ce2d1406f872b0cb221c41bc81e5155d00fe2bd821100aa002c1e48149175a0e6401f95570c2e2d0457f943b17250526005805502920fe45c9817d2ac205642fe8547235a1a5c5e88f1129ca19ba0a4c57b04220522246c3ad061505262bd805500162aac1d285f307f62f445d6846318a63b1c5b9811702920d5c0be923288c71e0c3c2878d220a20b443794431b021682185c34508c50bfe8898712844f0eac9d24055930212dc246822700aa15e4005830b075e129c2a0859f105a445c26082c5068a201c440807f20960bfc35f8724898315e426f430b8af20c2c2a0859f105a445c47783672a82445c3c28579037a382c3f644b7896e1236113848d0981137eab0875c898312fc3f344a78e4e2bb2246c99d00a907f60fe814c86172a6c4e08aec844f089c25384b70982002c06c8cd3148a0c2c8b185792ac21232260c227094e12dc1d685790016130418584bf0a82168c41685412ac221c454644c18af2130418544b788d20152253c2270016137c18585790a825584401448d801a2c7a185c579096e0c2a113c055044e123438f87ea891b089c0b0848d0016129c2bc84c18a82167c41691170af20cf40068a76894f350454d448da1fe089e25387ef044d12262468274844f002c26082270af215042cf84891059123606f94948913445c24642278af2122411344c1a9260152253c0550016137c26084a689bf522c02a44a7a926129a260c57904c2003458944a787c22cc2246d3cb1009089e54d8c5316c5015628f850d044e15e4005848d00aa129c5ce8b0d06720e5426f8ced173901562bc84c1077623bc06c8cd300a913061dd85710af213042a0877889832df4a728c3317b9123628f850d044e15e400585550a9a123425382c5161a13043f187ff183a13d45ee44c1872a15e41dd83dd0666302c152815709822f32246c5550af2129c2bc8b0d169a12341ca859a8a9b002c113850d0af2129c5be83bb0a99166e15a84c523a515562bc84a7077615345be816181b20d040f9913b10b609440b0809504364ff22a6c5b707e1147e00582270a1a15e425383fb156914362a682278016089c015850d177615042bc84c50b3620b4240851f23aa2bc228fd4e5176e133c4c3450d801622742bc83f9098a14342a0800d0f4114362dc8b9c861716e45c24227801600ac11385790a82167c416911712f623ba113c57917762ad4610882b105a44443c291d918a62e7487f8b7c84230f2447740558aaa55845ce400d878a23ba005c57b0422015425f800d10122904005822713fa06c41dd94eb0b42037c41987692ab628343af8275280e28d42ae816d1451089e02a800d1012290400590f5011e20b44198a0d0ed221c41d6851f14510846006805514ae01540068809102229020f1c3bd02ba0e646cd8315044e4d920aec7df06161e020a2c2a514950396072838d0fd5015633b8055001a002c1088399028a0eec2bd863a828b05141dd857b0732057419d8dee82bb555c56841458dea0f440d883af068a078c16291af0a9e14343f4802d02ea0574910814500520bf412a806c8423002c02a8677001a093c06c83b1050619643f783bb0af6319c108833922762d523adc3bb0c2d19de005800d1012015440a875b222219da40ac7ef1019204e2bd9561170518ee25f90f523a620cc15d8769122e2b7a2edd5692911015602a800b001a204c1fd8aaf07761bb42bd83991152185c87885db15210fee1cb857d077618ec2cf82c707f653d2409c055102315ec33840559012003454c857d001617cc5d585d11762165c376880d0bca093c87a81eb102220b402a878518a62d7a408ca990eb61e443c2887118a60eb45af480d811e2ba2404c57b001a20242588c2514ad2026005800d064222742588aaf0af643d4415882d22221e148ec9489172e2ddc1a583a708c51d563aa8a6a900b0cf4541480384c22d423f6c5790b4220b488b84f9067a299a3d2d409283d1d461cf9409191d003600687a5096212fc3f685790b4220b488b85bf0ea11fb60058579001a1e9425f85a1105a445c2588d070d0a1f4440183ad0b7e1fb2401c4bf096215e42d0882d222e16fc3b147a58f4a00342bc802b1492308441691170b7d2006060913a8f4b00343d2800b1c3a183a3d2c4bf184220ac005882d222e0f349f1824f125e) (ReplayFast.packedGroup 6 0x1dee0068a1907323b4c50e4779992a1a64352952115910a7614e8b1e8ebf059c2fe471d8576298214ec9b915750826104829c8df33b4c50645418a8214e452d4501813e04121fbc35d01524482164c4bf07cd0a3e1ae86d30a024f2438e871705924b920e6c15907ee0734147828d0f99174e1cd8249078a4e7c2e9425f87360f1412f425d87762742088c21507a20d3c37786f929ae517c12e9387029a03b407781110c8600c401440018b2e341c37686870bca00023aec1670db24faa0d1c3c52789057612b82aa813b16240ae8c1126f617e2007c09d0346003a138c271073e52aa138c7bf04e115461dd91b50fbe1f8488881d30742074216ac5892aad09c6075855084db0d440d5425f8492198c13682d504be09c23aac1d103a61d460718065069109b63db82d7246209b2386c59d0e191d0600a8011030516763a0859d06351d06227845b08ba39a2392ceef1dbe063c71947139cfe53f42248e708e1b551c73e40f1802603c237ec10b24091b960b7816b00d50c4e03f81ac85470f24124868301d60dbc18982a28db703b4a434131859604c49ee40fd896a03f233bc0a92249199e1a8927884e30adc138463b98b6094428c4617971e059c5e542ff85fe475a04cc3d51aaa02622f9c35d0152549a2edc399066a09aca9645bf82ae2daa097c359025d16e61d884b301b2070c297812d022904be04c812f0f0d16de3309400878f0f1c0b386d9248e486c43c836d2771168e1de87e48b370b0419a94ca84df09bc35681e928cd161e14b84ca8ae702a41b2867b0a3e46b22b8c67d0572418a29ac53523164f2a2aad469027a119a2a6c35d01521532051c215266e22e41a680a28aa70f4ca4b454d840231da0fec3510dde348405494d7042a4cdc11d855304ba03b40fe8028814703bc07680a30051026612780988a971914265454781d614d2297c0a901f5147e0ab81ac8a3304bc09f80288a1b055c716409981321c32283c34d267d077e99c8b7e83bb07740ef87d489eb19eca1b44df82ce27da260c3a5074627ca25bd189283d0f8e240867b07c5087e1cc821e895f19f44e544a3878e19f424084b909450c4e189954e894f05f479544a381d64eba244c5910ffa21ac9b244658b16141a212d4572a09108e3cc88da880b07cc89d86311a56216a0e4c3af18f604cc0ed81c887e7161421140b181621d121f7c33505e50cfe2c39516864f1a7c7e9431ba10e430422b8e7e828f466492094f0820f18b435c82ac8087010c0a38a550cc2041c3378a11138228047bc82b7113a287a083c31b0086051c52a80d9113a287c0838a5f06c2251c1be914f22760e7c516431b80860ea40a38a5514020cf44319105020e297c9df94271475041e0218749028e29543309263028e295433080430636089c9c48a1f020e19f452f431b828e2954500831b07f6297a18dc1471402295419e8661199603044318ce106360fd450f431ba2de44440a38043075229542c2824f0cce4c0406f8669090212e434284af0f6a073c1f7851914b9078e6438a0c828f4e5c02141079fc2315c7f24043880a010c52a832710c621bc8b78769020e1f7450f89b907e62842083c7dd143e16143308a3b076e05b4aab8a2d142207cc1d6824f028e09f46688a00808710140f1833f0d96010a003c107000d010e51a83b700862834aab8b6b0b02055c0b38a5117d6294a021c39927b227f42c480430e56196418d836914390c6e9ec89fd146a0f542ca874728d61d0452986d719220bcc18d8791066654d4514433f83c61b2c19f4423856a0ee44b3433f83c610142c28399191e010e43787690fba21b43b38399137254141998043142e281419f816d13ea14bc50a81bb018207cc08b86da8087218c8888043140e32443a3946b141d010e9ec839910de1da4a82886d0ece218c88884230376045c1ea83330b2a1d1ca3580430e821a140538d77084a4ef419a88eb146d10965118c911455108e4fb8c910e8e51ac4ff441f8e8e51aa202c1e3148e10144fc8a410b0a0e9419e886d0ece06ec43587fd10c6198408b848109724fa43da8403099a13ac96b8a42880b290433093d90cde023201bc6ed006d078e0f1840514be292452b83bb0b0a555c9ec8a12880b078c2028a4714824f643d28a08880b078c1398a5527b20fa4506433f943e4f6450241e383c60cfc5248a5714060cf44e0886310de284c88887690fba28841dd884511710cfe0f1833f148227e419e89c110c628248828db7288e286219fc3bd04e627f42c49557141a0e640ff943b143909ce1cc841e83c7078c139833f147a27dc5188661067a27046658c1b140e03048b18a16867f0cfc50189c10cc20fd45098ccb1442093c400433f867e27e41fdc6fd280909ce13983c907f627dc5188c0514450fee19f875114490cfe2c283991b3616fa193ccc1148d09ce5248a03077615cc03141e394aa290452b89fd146a16240f183a5221628346cd8a53298637fc32c86bf04e61e7c5144273a77a0cd42028a5083cb198c535405587760e6430b400d83ca15ec01f800d00aa250441591110a8254dc40941e58af600fc006805500162e4c5d6839906721f1a01fc14908d200fa0a4c00d001605f401f805503ca1504139815b029223244094273912a2d520f2cb9316e60e7c0ac833705ba2eb40a4c7491e2d048e2bd94c2801b)) (q (ReplayFast.packedGroup 6 0xcd404e412b8a7204aa0fcc2b90e390556169828e823b0b7c185403985a600e414740c387860f8a01cc16307ee00e2003c86310da44443b381d12222074c0ee8006816f0d641628215266e47240fc802901da0954417403982c617cc01c40658cc22c0a01cc039011e15ec0b1806514e64524533839905e20c9453285af1b36030c2d040658072023c2bd8163074a047403280b7045a2c2205bc3bb074a15ec2fa877d0a8a02dca8283df105a0ccc2d086a50d3e4d94399815f01562bea08ec039011e15ec0b19149184a2bc201cc08f0af6058c01c914914ce0eec45490f102ae0d744038a65192229bc8d78d07029a02a43218c8a8073023c2bd82d302c606141d280390776019408e8913115243c40e99569000d04760b1835d07760e940aa877d0a72151487883df02ae02dc41685a108c62bdc35280ab02be4d9205bc3a50f0a445c70781ba80cb0eec1d2859f29d253d441680650f0a22ac3c781bc8073023c0b1803922922bac1ae85390a8a2bb41438ae680730e94047857b02c6167c415882d101e1e1488b81bb037a1ca43958117007217ac8a4890315d6137c32d80b3023a1b042768aed15b6261c40380b7055d137e1ae91af0dda341c3438685029a1b4492e8718898302ac3d3815f282112be397928d12561b5c3d94469975a14e45d5446386ba1bb468382870a661a1c21981ac855f055c1088520850f46bc3768d070c820532111c2af05521a1411580a70e3107b617b828682c7058c169828f01ca11a40b182d3051e00341d6824f0af612fc2d0882b105a44440f680d9227507b688b800b044607b48788c9108c6137a234c2d31c3a0a3a231c33d1469088e43889fe83db15344fc88710f21058e0b1800d0af614341dd83992aae1be20b1c46902c630b423182d3051e0f341ab800d0a82442c0f682c51b7e20ac35a84ae83db13dc3938a0682c70034234800b02c613e42628a5682c70e9c26081ed141e27cc8858163140d07b6169828f079a32543318863222e07b4888910504464a343978517245628e23acc00d001613dc151473faa6e444c4dc4463801a002c2318a52810b025410b808489f30034509800d09f2295a398c4472159007e82b801f20c9178e70a85e30d321a7486945e3a1b21a8c86a4567849e0eb463644238846068a2a0ca570a822354509454d992228c2286ca091972131452044f7946a442c52b44af801a308452844638e4e283a1aad307027650fc06780d503b6036c04981a48623079c0d642a3801a294a112d171044905561d28154853b511c43a887910f61f043cb82a2851f0d4c01f415f90c621b4888876703a2143476341238cc60e8c25740e18afa0f14a7a947d0b3e0194070882d222e048a093c3030aa1048e89a8348807f048c01f812702be2c4c1d4828f25da2c449cc910b0e922c72147c12302be2c4c3bd8b1882bf048c4c08b16824f048c55c83a31da62c5a091c03f0246049c2bd8c2502bd058e185822282bf057c5f28a81074a0a720afc35d02be0c440b183f7051e2b0a188c35d02be058c1e483a50af60c442318ec7022e0d548779111157e20ac2b3431186ba057c0b1828f87920e942bd913508c6218c7639111022e0d520b1cac911c244d459e886d1a9a43ba0afc16302760a3c25f815e851f2b243938b4482c7023c530415f8af616844159111251a055c474412788d2048e01f812702be1db41dd812317ca058c1cc83ad0af616643a7831109ee0a3c5a4822d85e208b434f86a5139513de27b878c8247057c3b68399053a00fc093815f0eda0e646cd81230cb2153214eced31689058e0b18be507320eb42bd85990e9e1e74188873f0bea1df4185853907be20b42d084f7053a2d3227bc38b0c8a16d2188c57b0bc5058e5f28163075a0d7439f85f50efa1514a8284f70f2243c41888731167a02a43228c7682c70e642bd8a810b5e366c17885a10d4a048a0afc03f024e058c3cf87790eb2057c5924759807e049c0b1875907760e642bd8ed3115232445a047598dda00fc09381630f3e1d623bcc79f0ef21e723cfc3bb0af62314403479d87321e367698b228ef30eec2bd87790f1a14e4a7c478d87323b4c5a047798dda0c1c3acc3bb0af60d7445490f102ae14cc8b885e181524ff20b1cbe514ee0e947698b2c81670f042bd859f29ea51f441681630f0a0d24059876e824f15ec01f835d0b32049c3b683bb0bc21b4c3a78c830006555c55f45e1807e049c2f044678276119ca1f45e18eda0eec1cc857b0f1a17843ce85390d6a474441691170ef2048a2f0c57b07761e341cc821d0eb217d43be83df05c62b24116829d8d3e510a093c57b0bc20eec09380a9118a5212093c5e1077615ec3c681270f3a0a7429c9503100d1e76aab8ac4824f178410e8407024d1e36aab8ac2824f0eec1cc857b2aae3b4c47b8a61024e2aea2f0c08f1579057e0f98de2824f43d42be83bb105620b4888878521e2074c879951700ca057c09385e08eb31e342f1429d8a721ad4a7a883302ce0a7239fc3ad077615ec2cf87590e7e20b2003c065000e06ea3c7c0b30691146628c81ae86ab0d540e8815709151e362be857714f9178649b80b30bc11d7e262875e853b1da414e4787984a2cd23bdc4b106422c720a4c577184900fe01f8149142900fe01f877a8f03065c0c8955e807f00fc2bd84690f39) (q (ReplayFast.packedGroup 6 0xb8c32385a1105a445c3c28003074a448c3958ec70ede1afc32c8117018214248d2828085c712fc045857d0b4220ac416883322221e143b490f121e6372c0ab81170666122a16bcd4117610b2606084b502090a2e1458b34852b12fc8e386830f0d0a3e15c855082ab1cdc2ef412b8afa1d8203ac07520e5040625480e901c61ed4268851b0d66135a07fc34303c1026635c85ce8117022c00185990202026405480d9020a132c05480d901f655641b192fb035a1a4c03c918726a9026607f809905c6022c2158579013204041478a8081ff000c0459559152202a4001808b01320d8c095857b073e0a5433e81551396196497d80d701a22aac06d80fe852b10ac55741558cfa0b04999875d052a50da095c10114f50266045842b0132040401f812b09462a2a095c00301160ea41b183e506f64e640548c510e1e31da04cc0990203000c5fe808a81330554543408b8006026406c8c2f17ca16e41d881c3230615642ab8575022e022c23882610255022e04c800301b230bc2ba91830b720c442cc808b098a53ac06f81008117022c2008b3e81330264164826115310b2604c800315060b2454c8579098a308441687f91da619841b3907301be05541d6824f280e00bc2ae859101824c02164c09906422a7a146c57b07760e4ca758e390b420a34416883306de445c3b48dff05ae36aa04cc0990af60e4c1ac82c904c229ea1acc003097e53ac2d080df10661da40b688b904c22a4204cc981150e0c4400183590e3e02621acc57b0ce22aba188c08b007d04ae2b78b2d1756218c0959111220a2eb4a238bb10dda14c4184c15703450b8e9e582cd90c645bc2a342a387324fe2080c0fb114e040212ac58127cd074e1a781d2840b0e4c27b408581de02120eac00b0545071e1ac85e0835312fc021414981ae159a070c3ab241d023e2bd804280b300fc58d400d830a003201cc3d50599003e2ab86188007052400180ab001e023c01c8059038e0c24888928d02ae03fa02cc059001e023c61581a9184a2c0a001c00f01c2166400184c509961d247e14003811e003c02c8c2b035229ac57984c70b4220b488b91230d7e0d8c00141c784c22b62070c08f001e0164615866f0352166425f84cb0b423ef4415806522220f248e3927d0cea037c070866104a906a62be857914d50526215800e81c30f348c0914a80071d2400140b3845618fa038d15304090166047805900722b4c007839f00e22bf41d583631242483c584914f158501c6047805914da00e4569839f0af6003c0598321161212c458280710a7e06a2059c00f06c6023c02c857b122603842cf80b3158620ac57093990fb61d245844059811e01640e38149001e0d8c1d5920f03aa15dc147c39f0b6d07562048ac0838f023c02c800f029224842bb8b0300ca30e42628496829300e4007892115b20eac1b1920f15a203f61fe803e80b3023c0a493bd001e071c258808f02920d8c07e8a6f00b204ac263811721de29a20e3c08f02924ef453994091871052601c800f029210ac56c416b862206ba09ec1f918f2055c08b955e81fb14e461c8863220a10ac1d9407181560d8c03890ef035a045c0ab816b02a601340dd87830f0a444441681cf0b42037c07e40ff86c606b2038c36321de02aca7081ad0216060a007c00f00e22ba401c876a80e31c9c0384093879251f428b910880e300e400780ff00e2024c2838b82812700241e08b5f05820e6c2b788630faa092459681f9009231e40b8822880e3003c07f803916be2eb40388b8309be0d445d584690256016408b90ef0c8d01c600780ff007201c409e8c7880e32eb40b38b5f078215ec5d5856f08d2133c431886d00b21ddc888849f03a9003e4c0809301fe0b8c01c8ad10af6071c055800f15fa1b1c038866715bd071e01c82e315a203fc1478af309f22bf2049c981012506a61f18af4812700e41cc82e301fe2b4457f83c307c62b7c26f8afc801f04f462c800f251e104406780da801f04f426c81c7251e06a40d38373019e024c007428f827a1364147928e8a0f05cc33b44f9987215142f6886c801304f462c928f00a2033c2bf80db001113de1db955289bf0d442aa43e392221ad2163c3bd058d074e1ea8dde81ff137c0e983e30afa03fc06f84bf20e632e41e083c515b607f455e44ed807e4bf459744df83a60f8c2be80ff01be12fc65c907307922bc225dc10b02a50f8e0e983e283f302a4a6741d383a603fc06f81f884ab2b0425d8af283f315f425f94ea826305ac09841d381fe037c1dd81d30f2e21ec88887df00721f5c1c9816d07be07e412a89b903fa299212ac3bb07be07e412a8263137229ca131d4430cea098a16fc639035702a4a48409d876e027207fc2df01fe00e40d58789101906ae3b58ae882df0d440b781aa85bf0f8c07fc2df072e15f42cc90f5105620b441991110f0a1da487890f32a2e36ac0ab80fe85bf00e41718a6b14c60b7c61043b3a80a2ad207fc333022e03041d984cb015203fa16fc393077620ac41991110ed243c40b682df07bd12ee1e280eb097641ca238c28b007d118e888910508e24a321f1c08f14cd02761cb82c101390f0e19a888685bf055c16f430b856e05a2178c785138a144216fc1f90a0e1fea157d3db15150a3e09e858f246e1414367928684ab2a5453283e9151908b621b861a813b) (ReplayFast.packedGroup 6 0x2be2051c35b18ed01861528273014650e403091f9050208dc082406184e650e4125837300c21a4c0e9918c80c309cca1c80a311724d7c06f8215050207dc8d281f5069a06846308061221e2f120fac2730146041400188b9049e50e4139913b04960ea41d880a3050207dc8d2804326be085411981a100c231845508bc51742209c5b440a384e650e445c821501ee028c0fa826d0501028e00188b92872028c02180f704e6092c1d88373049e44ec1a794b90ce60602139c8b9042a09cc13b80f309dd09cea1c88b9049e0f4407781eb00d60b2c2e4838f22a649ec1bc426da4f617dc11f424b849e52848a142098df6375a016c7210e4600b20b4c3d526c1057e0f983ad227618ec973412586e24be208dc0e700062ccc0758b650a6a2eba073c00300ea05a40738a8916f62d646488791222e0cf45ba40e782d201d4073800307322acc1e18a9281cf000c03a81690776039c19983350152057c19e8b9481cf039c12c83bb0169039e00183bb019a0cd41818ae4819b1b8405ac5890732372c2fc877f18221f7c3f086c30d8a196c33087bd03ba1e14763811b024a0b6c3ea80b5019a1dcc2618753094a039c15c8679041105a6001807502d209b20fec7df0fc244443aa41cf8ea207420b4c1cf03fa000c0e7807502d2092c1b48a7e849709641dd83d30dde0d4418383990e5a162413982b90fba23d490387df0fc2196432d86610cbe1b0c0ee8785263e1dbc763902d0182046c09282db0faa091c1258283019a0dcc3b9832910a6130c25291730dbe109c814427380060eec1a880a902be0cf45a14169800609cc53f816914e109ce00183bb0b12555c0208ac684d7000c57286d91615073e001807504d609cc0e78b7e84e70eec1398cad27b6000c5f083ef173d09ce0018ab3156e166c549426b800609ac136ca890606010456b80a300b109ae001874f04d609b455b847901be0fa445c8a7084db0eec2c48cad2aae028c00193db161d09ae00183bb27461a3c83182b914fe504c5a7426180062ca417f8ae4839f000c5bd910b16b101d60e794210b161b2c03a41cf839e0c0c1f48a8b0cc60aec1ca83bb04c22aba0b4c3bb0cc60aec124816904d61efa130ccc1081a12e42c2886b15024fdc42583350d5a0b7c54a4223a70210c492794e1034d073e0e781e3877604f20eac007198101d663c807503f1073e0e78aab0766331c43a41cf839e07540f18a6b155e166c0518a9083c71614660866110c621ac88287fd256229cc2c88c79015207e405180c10e82042c08a80fa83ab07545578a7b288e21ec3cb830903f1075620682731501073e1dd8a871982218c88282ae837301f496c404187760e5c02040db8e1a167406d831b08a6423206dc45f2a35034e1d882ed01a609f204dc0db0052026c29981ad085a10ca0d4c0031bd505be663879082c70edc2054145a79615ba098c6630cc22bf2095c66f1ef10406331866115d103f68829111079249f494694430e5e077408040a78762450a049c303051d023e0e5813504e9022e1a39425277d01d63a084ba807f0cb4478832b070a0dcc1c182eb04fd00ae9278431001b01f407d400ba6d2140a001c003001a002c01581d502c60984515402b807e00ac006800302c601d451483e314a21d2404589fd29ca19bc0f1408b801a000c03a808f00560d4c50e81a90b4232e441687ab141901d60018163007e00ac006826118423b4c415836722220744648815709f6288a01fc003001600340b1803f026228aa01fc00302c60034047802b007e0f3403a8a29145e1d7c6108a2310560d2c9904075801a000c304802b007e2274006800304c217444fe403f8006058c006803f145203f4517403f801a000c3048003001a029c015803f00ea022c1fc87588117000c00683fd014d00fe001800d011e0ff4450867d288e048c8d6887502ca0dfc049402b801a000c0b1802b0ec62902015c0030056058c0068981145100ae001800d007e00ac1c98131078609840888a34807f0034001808b011e058c01f8a29073204aa045c003001a029c0d4828c8057000c00681630c1e000c006808b00562902045c08b0006058c005800d011e00ac5148a530eb20e4c0b7882b0b3e14fc0a2416f88c61f6c19982c68117000c006816f0006058c006808b0056287429d8a2882df295c1f08a20826309840ea412b898a0f9a053c2611439022e52083fd143101d64fe89f507fa280a001c003014e0ea41b183e5076a022c2be80750156254c0d6811702ae07443c891110f0a20ac0dc82c90b4101d6053800307520d8c1f283b50b32452caac808b0afa132c25f85a120e601d441680df05e200fa053c08b0afa0b8c25f85a1105a445c0538003026221c41d6833d0add029e18880ab000604c412782e3011615f425f85a1105a1e1488b88711aba3b1c891837104f2045c35f812b2a56142416b840f06ca19149aa82230e320a9c32b80a6826304c425f808b05c615f42d0882b105a44443c2832082630d6414a84bf011602ac171857d00061684415882d22221e1488b8ec70ede448c08b80c10d7e54ac2848411051604c40b785fd1922055c5f5849c82df0d4c58f4131826209b40b7815700520bb40e780df017d0a56171808b0afa0f24396829486b30b8c045857d0c8e1684415882d22221e141888321a3ae13b2188c08b0afa))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac00341498b12048c1d040bf899208f2019c1490e3e0f546aa8115049e0aa41d680bf042e07ac019459f870a270416f459187320e8c16f44c189820c841cb829489830e4c1ce82c8862f0c5c759445f87821f54123935082bb0f540a6815c880b4a4c42786f5111e130435c42fd80d610120cec3af03620b1496e86ff0de24ad431786550da2067417e435f86e64efa083c10708650d2e2c8859f08be1684739434786be202a0f2c66503c908f62db80ab011703cc081407186ce507c1ac403180e2022c0184071868e0fb2018c347042a0d2c87f83cd07ca45341ba942d0e1208f401880708c77416434b905a86970d2c31d463fa35a09ca31dc3d1241e0dcc689461f86ce0a544e08358802f187c00b8ee103223bf230dca97154623945544619a57216b230bc339067611c2308c32108020b94218460f85da07d419d837e8c134ef417882e508f1143624e850d07f90d36090834c8bfb0e141ac833508d117e619082c9277a10022fac90d0801153e3a784d10d1e153a2f6c2b90a220ae414585e18b120e643958cc90bc221bc08b87690fba1cd424585eb868232fa2f0c58907321cac664886f023e1da43ee80588ba3047c664420b84164d922e4ccc1054913ae2c28cc110d61ff433084b927d212044368767066213aca2e45b78156132408243a18cfa511c8d6910d074221d22d7cf2d1cbe063c83745a18b3e1114742459f8b22117c22d84431ce9117e22f845d0e6116761648385080219840908cc88b3722043a7459984fa015424545918e2653f4230844b214d0f661dd839907b21f8488b8cc106d20a322bfcfd31c924bd47d8457d9f9239240c78f128af738d478781991e1115e67898fc903223e3a2bbc559260502c61e980b0832b0eec6be418b83323c3a0c3c7250316061c0ca8f0e831739140c58e3489131984244451f8a3e068a00ed19f2656007400881ad034e0d740a945738cf619fc5a2456f86d22cda242c3bb078a09f2128c67b0cfe2cd205fc25101a202fc24286b68acf162c2ca80370dda4f7c2f2868109924afa2aec11719911556a278042840b073410244bf857212fc145882300b115461d982b9093915362a682df0572127a2a7d0630a9a127c139857105bd153615b82bb04f91516a1384308a8319ec163453fa1761a8c85b43ff87fe559472c43ff87fe115c225902e8a37530428d903d08c240fa28dc44b089a4132233d0c308963a021b5ca7927b22afa135c7472735078e135894903c60b5a135c6cb02fa0eec3a3839904d62b8c503815b10ba0dac16b87811e7d09ae365817d0e8e5324021416f898a3f8208ec11d05ae0e640ff826b2a0a0ccc28d846700860c945628ac102de27c228dc36b07ce442c175436ba89e05f4337804306722b8c56f815b0a3509ae1cc81ff077a1f7c3f09111220a445c0e8940f1982055c36b8ac10a9e09aca278aff02b6010a08ec53f0a820e640ff83bd023a0f7c192813d06d6281208ec345058a1f7c08e87e08a8324540498325158914fe1cc83bd0a7e2b8c305813d141d14fe1de8daf221604f4503836b82b654dc8d687910d3255aa16ed1d905d50b5e1b582dd13e60b5c3a3857314e505ae0ab867681e703cc0b542dd85ae0b74533874d06d729ac3378ce085bb0b5c29f8a6f05ba29cc3a3854106d629b216ec54d05ba298a29fc53f119229cc2a68a6286d750bc16b42dd86760e4c1dd82d711920fc416e8a6f0fbe055c882872f0dae0dac4728a6c8a830614272854514e615042a6c39903fe1d6c530832514c9151616b853f14de107c1b48a60840b49d4102454194c6053c9e7453f85ae16543a3922914ca54dc19c91110fbe5412249c493069914ee26889ca8a73134439945218b8652c2032c66300c9143624582e500b10fce2318549081107ee075805882bf1b940af419d83f606721c7c2d705160fcc1644033875a0e3c308803301ae143214fc2a50516342414f451b8cc23c4217ac2f50c921a7c35390e48a231984146450d86e644ba27dc39927ed13e68eb827c89ef0b2413e896b1d8d13be1e18c910861077e2ca921f0b55000e00181de89db000c9e844d78006185a268c0032745010e001804283b3000c0ec44cf80063462263c003297913160018d0e8987000ca6344bf800633da25dc003173512a6001891a894b000c508449f80062b1a24ec003143d125e0018bda8917000c594447980062a4a238c00316b111a60018b9488c7000c5c7443180062e1a216c003173d109e0018bc68823000c5e9440f80062962204c003173110060018bb487fb000c5a343ef80062f7a1f3c00316150f8e0018bca87c3000c55943c980062f521e1c00317710ed60018be08767000c523439b8006267a1c2c003175d0dfe0018ba686f3000c4ad436780062b5a1acc00316e90d4e0018a2c869b000c5bc432b80062dea190c00316c90c6e0018b7e8623000c52e4309800628ea17fc00314bd0bc60018a0085db000c52642eb80062b92171c00316010b7e0018aee85b7000c58342d7800629c2164c00315390b1e0018ab6855f000c55342a580062ab214ac00315110a3e0018ab0851b000c5a1428b800629fa141c003169509f60018b3284f3000c5de427780062f6213ac003169d09ce0018b0e84db000c5e74233800626d20fbc003178507d60018b6e83a7000c59d41a18006) (ReplayFast.packedGroup 6 0x6ec136814903a6180c1e681a08377062402083c102ee0bb404680750b120f3c15883e32aba06861f581f48313023403a858902ee0bb4119803103a60f140a4826d0312476c1f1955d131a07d20c4c08d00ea08cc01881d3029206220bbc177273106263a4826c82ef1d243a6808d00ea062489a88630cc6332c1d28177008209b41b183152506096c7b6418981a206820bbc74d01a2068404680750e9209b489a8863220a511c01881d2827b14842858700811b02340fb8177011a00e41bf8e1d011a07dc0fa813d02ef0fd40e9413d80720dfc1d593bf00820e7c11383cd0e924f2c101826c811b02343a6808d00722e8401c93d915ce507c4319105280a1d1c5d440ff89b24a82072d40d1f0102369ec866f1fc219843318af2807304f4072808d00ea03fc66089c10cc221bc01c8ccb19921da406081170fba541413183330dba2c5207fc0e50add023609e80ff27b219bc01c8663011905d61dd82d503c104f60ba80e506d22cf2072c0ff027a03942ca83bb2aae09ac17d413d82ea0eec07282bb049a2f1201cc0ff027a00e2072c17503762bec07f93d900ea0eec0ba818901ca120c5b8847310461f84527816d02ed039607f93d900ea05d41d680e5084a010419c812f149d06ee07f82fd036e4f6401cc0ff007206ec3f0426384c603fa17ec2fd0fc201d407f813d01fe00cc19886cb0082245c0b68a26866300cc07f83d707f90bf603a82fd07760cc217ed11705fa00cc6608b6886634c7c05a42fd827a03fa0e7c3bb039e326a131c16d04c50bee2c08585177d078e1a082fa82eb0fa40ba8397077a19ec95888751156443c3a891ac82eb03fc03a93d9073243e49588875222e078a07fc3d700b605d41dd836905fa074c020833100ea0b540d080ff0b410cc617e804106d2074c1dd81750b720684aab858109be109a17ec307077605d41b481d305fa01d42dc81a116d6555c1f4815709ae16041368beb084d0bf61dd817505aa068417e8335025e07d217ec3bb05aa068405a8425075a07d20bbc5b5008105d6198826d05da0d0c1dd817507c6230c88887df02220cfa0bac175084e1364198826d06861bfc2cb86f117d605dc3d6417586860cc413683bb05da160461981f5100e0d140ce817502ee555c03a82fd03410d0e176805500810cc61de82ed0732182c020833107c6232446181f522220c943ef833f8fba074a198c39905da182c02083d70a6e074c19883250c1d0cc629b81d307320ef41ee87df2222441425742e18e2e185438d42af974234fc5d2419b8a7a04840cd91dc83130abc5d4826d03122f12157d39704d90626660818910de01d43b493d90071062609e8cc107f60624431881d1799061e0c3804283ff158c2d641fd83fa0bc41a98129081d07f6276834d0529047632a82e080eb01d454b9397055d01d603a81fd055e01040c4811c80eb0cc455481fd00820e64157859303fe29e403a84d918461f7ca1d803880eb0cc455481fd00820e640ff8a7900ea27ec1de83d71546186c2c08a852aae0394534407583fa010428382af03fa01040c4807486630abc0fe82638d9601020fec39903fa2aa46cd8cc1154107f655083b70b0a3304126955710de0ae4534876914f205b40198a8483c7330415d8af280730e643ee950513722afc1998a6915e619bc66086611fc2218c888910503c60104131803915f5078e19a89170aaa2b3a09ec3bb0732078c09e83de83c70c0c48381e1877607f209ec30305722afc0db83992a0a0ccc0f088750f2204f4020811d04c62bec01c91da827b0eec48b813d1415078618181bba22e3304579411d823a01d60dd83bb00ea078416b82bb049a2a820f0c30302ca0ae405b8abe83772a941818af68313010408e805b27b201d41a180ff03120da453c418985f601020b2c3bb073244541ef87df0fc244440ee878503a21dbc0b2878e823b016c1dd81890376078c3ee950513720fc41b5833303c22b3c365811d15f507869ec81e11509078e3ef87e12222445ca9b8cc1178106ee4fd93d9141626e43ef86cb220a5014527418987760b540c4889b1416024c50d86cb2876293a0c4c3bb05aa208c0c487910fc254dca828af716da0ccc17d41898776208c16a805b07321e143b780c10312217457b8b6d2a961f641b48b3883130eec41182d50666062457b874b16d906262c483990f0a06ec0c48117222e4d9466083bb10460b54a9b91110fbe0f7c34c91ad06622bec0f18ace866317ac5b4404188c614e45c0833f146601045c692c32a6e23245b5879116a62b749ec81f31aba2a3a020c4050a722e0423183311722107c0208b20880b118c29c8b81080a2a3a29cd39708c50cfe5c58463067e10164a4833117210cfe54789c1067e2e4423183d715ba0fd4590803307fb107c073433f87f62a3a198cb8b08c60ef488793db07d219ec06f887510fa2b748d687850ed24f6454781bf06620cfc0c480c10a5e28ca0b5c539093a0eec169816b07fa0d441eb84df01ce1014145416b8a7212741dd8c3910c644440b581d08b4316d4073453987760e7c19d88c9050630cc6d583fd0fbe444488281d102ae2fac29c827489d709f46e5828a847b161414640d186c60ea490780a92ab2022c106917101a208f426540d1820a040c068949a847b157ca9f81ac81171914265808b020908463258210800f)) (q (ReplayFast.packedGroup 6 0x1c437683650aca026c067804880e301c43e880e3073204cc09d875b08e104ee1dd805505d6102c204413381c60d4c252840f02c60c22071c61701c50496a0e824480e318441d940019a0e1a142cb86ed001249442f2911d0001015e088803e80830cec9b1403f8082165c37681250e8a00fc1d880d9185e172c2ac86ae807f003c0208071007e015c1dd82590266016426180b505150496007804100e204fc01f805709621bb4092813b0bfa0f6415c828c824b02a41b280d9024a0414a398c350995050e2c08589051d04fe007804100e200fc02b84b1001204ec099828c827733044378769081a130c275403f8dda0f4c378817306a2223c2da803f188101c602b800f096201c4099c36900ad01c624e811d0b31015e258827d001e12c419080eb0a6a0e12020c4b1008209f416f8249078a003c190854d0cc609c2020c00f096204ec02b807106ce129419d804105d61534099407180ae04ec00783bb056a092409f83070cc6176c1a9861700e104fe0078057027e11c4184833b04c104fe1dd800f073204ec15a86f1026619d41ef87df0fc21ef436481fb2459015e258854d01520d940c2800f0dda04fc1b3850700ae0cd4175413f827604fc15a800f0286097c24741438152199c238413f8276092415a80a906ca061400783990b2e1bb41838057066a04fc0048303052904fe1b2813f22e208943738533251615642b6817105c2461c30385c0827f02a41b2823b0926198c0f493ba80af40ac8168e5103b240a48b8823b26aa015c01c8457204d04ee007811d0986127c1cc83bb096208f42a6866327ed04ce007811d00e30eec258859107b61f8488b800f00e212c42c883db0fc2445c660848f05c504760b5805881331f0c0d1400f86b6003a02fc2dd0949003e099809900be00dc08e800f096215342a882b9197e1662099c09900be00dc08e813307760e641ef87e1222e04ea099c19d026504ee3ef91110fc20e641dd815503ba44d40e74133877604ca02fc00f235e017c6838dcf0299017e01b84b104fa003c1e2813b05920ebc1c2813f0a9a017a09fc0d90db9017e16f8591283e0924431805f057e1f5209dc4b1006e04741d9800f0b3e06dc30e86d30b390476007941681570f7c3ef87e1222207740e7400f806e12c43768117001e0a1c08e813b260e02ac6e38485027e050c0aac3690515050e6a986bf186904fe09d827d059203ac159851f05be1e441d6806b222e4f542de411d806e003c2588287022e050c27b8037001e12c40a186ed00320a1c3208439022e46bc287871f0e5a055409f830711020f4c99282c50436047436f8645188221548dd86bf05ee0be40f6828522da1bf46a98ce519aa0e3c61f4155806e003c14384b10de204fa0a1c037001e12c40ce828700da04fc1d9843102b2068c3ca87650a8e0e1209fc06d057234dc0364133808609341ec833908d1003e00780998b2e082468386850da246bc0a686ed0c861c62036c5990939003e03680370996045c25886ed026646ec3ab8099033a036c0078095039104ce01b817700da010c2658039097a045c2cb84b10dda04fc04c819d0266181c0a192f5265606642d741438a6644cc9fe866f098a119c854413fa4a213643544099808616741dd829f1d8e0e5c3c287e107be17b42a6406d80da04fc0a181770dda02642038607006e00e425886430152071c20c854d097a18ca04cc719223e02a406d406d80721bb4036871905f2447c0548099048101b601b8177028604ec203859709621bb4303870f00da1d14a9491a50072071c054854d003a0ffa036c40702ee181c98385970e7a0554311868d0ad215b432a81a100da08ea0bbc037096207c4a3582b102ee0c362a68f8085fb0bf41878eb5061a3b42187c30f062d0bf67588ec8806f00dc3a386ed273a0abc1c091370b050bee2a4803885eb13a428a85131e510bb679184e90a2e41020bcc10b02f21bd482542af8b261862136d1fd09f1098e17a864904c618ea135d21f2471098e324869b0d42417a119c115055906be0d781810085080e087811303ed061e730818683ef069c0c340bd8cda121c05e80fa81d3080c11980e8833307dc0cc86f281b7036c23f803884671a9c3714227840a3de47de86a71fa1081610286a10d463dca102cf770d4a3eea101cf77064e3eea0fbce7d032238da0fac56909c21b5401440078be60b5c16981850b120eec1eb8591098a0b8c003936483c30d143a788070a1e166c03f904b1dca3db40cb8f7483a705f42678f40837705f42678f268343027c04a80f701f21dc20c4d173254a0aa20bbc1f306f624b46cf927a8293047c0908ad281c70c2419a8352811b11f41a5803880eb173c01c404185820eec19d8393040900e601c814906fe038c5d48177174a159c0a4803902ee2e941bf80e3175216543a386ed03e201042ef85592841010601c814906fe038c5d486cb00822e8c0468075093228fa0bbc0390292038c5d4837f0d9601040a4803919221e4488b8177011a01d41d283c127e61afc33081672abe045c3fc87990a1e162425c93e9055e100c2848ba282ef00e40a48ba081d33dcc34d8f7a81c7023403a8589074a052401c8989280a443c33d887501d2038c8d689cb0cc60d220a4d3970292023403a874904da0fec0fb4149831201041e0817705da0564119808d00ea) (ReplayFast.packedGroup 6 0x97673b80d5215d0926aa88208843f3a44869816b2169069638a80da82731d0409c81a4841339347d381331f6d07fe0ff8e871cd6068c74841ff83fe423c06a909883ff06dc01c90d283e344443ef8c7e83cb079473b8e8701ce39aa0f2c1e5211e05ac83d41e5807204cc85741e3a3421c2429641e185ee42620cac1e505ad05260a482d68313391c1438e4482ef05dc819904503323962067c0cf03e104fe16e813f1f3a035c7d6413f831204fc7cb4165931a026c7c081e30a99012604d858917f201220afc1e306350426166833c8127024c0b28109022209f4403835102ae057c04c82de8213059404980010236026c2c485f9070a0cf425c866109020cbc4318cc908061ed408b84cd0a12141408485570aa50596088809300020d4408d880702ca057c2a641658236026c05bc39718fe0c0c3f081650e960f9a049c111016e010c04d83330002024c0aa83bb05aa078c2a683e703c23e020aac27d07860f144618791222e1d2c89a82de812702dc021809b02aa026c19d8379012601620aac3b3064209b424840b7816e026c00085890286177408e82b902ca0654188811f0655050e1d9827d064210841e140b78136000405b83b304fa0f0ca388791222e44d424682de816f0e941dd85dd07ba1f84246854d094a09741f3409b813602dc16b81ff075a0b240a181f305d205520ffc09b05920a541048001058e501443a91170b91050e04d82c90182087c15240b7813602dc164874f05763e0205bc09b059200041f080b70e7e0bc205bc1ff052a050c23c8249016e0a2a124c1ff052a050c23c880702ae02620ffc09b05920aec12c8663041200040ff420985a6026c16483e1014e232417841ff81361d3c2a0906122be418a0a1c09b059207fc19a829506720bc4199866305760e5405483f702861cac43587bb10960824145824701de03b428c42478152537c07d84b5018209ba104c663072a0fdc0a1820883ff198c04d82c905760edc68484fa813709c4145824908f2026c14a914905e205641e683eb0e920b1c2a091ac8137026c0ff82d7048e0bc421582c70cf6198c68489ca848f092423c82c104e20a2c1e083cd013607fc0c2833702b247643c887930f2e0dbc3e7887b048e0c6410382ab0cea510c1b082c70e9200040be8f3284e316cc138829501360b5c12484790e920a6c1634271874e0d5c1f283cf058e026c16b81ff04920a7423c409b81a20bc41d48249051e026c70e83570516075ca2582c68137092406882f108f20a54160839f066e09c4145809b06c23db2138c27129160b1a138c24908f20f0406882f1051e0f3414a8337058247643c987cf0632081c7104249849200c4145424985f24f4c16b8249056e198c1e2827085f343fc14a42f78346039c85a40e381c60acc1d942e7851e0564173842d07f611a2173c1850002133a170c0d90ac10a3e0ac847883fb07f4178840f277a0d4a0fec1fd051e0b84238849905290b860fe8609051f0a3c6648661082104362ea810d1b4d0b767d48f9902523eea16dce59026640ca15fc16b01ce394a0eac1d5039b073409481a320790af61b89288856b3dd42898f70815f02bcaa683650e3606b421b855e8567038c218833706410ac61b28244853f164caa442939d2a068c7374287834638fa142ce4101ce38fa0bbc28502ee003c72942859cae00e481842618096105c2e1843283e33e740f88fc484bf493c35d81028133026418542558cfa0f1a112c5930b1616b426c948f0a0a18143888703035e2fd4112424d8bca4662120ce3d1f12063c7844225882e447c36681ae843742a4073908884131cac43187bd061507fe1d283a305ad07ee16d83ef0746453c20841ed83da3eb47e280e71f39033e067818903463ee2067cf9b019e3e620f8c00f1f7507b60f6816303463e5a0f6cfab02523e6a0eec58b286107662ad81fe83ab40d481f80e7209907368198163205d072600083e6838f10e4214403988ae00e20dbc4590071068e22a8038833b12f401c419988a600e20c4c451007105de22e803882e7150c01c4171889a00e20b5c44b0071058e2248038829b111c01c413f888a00e209dc443007104ce2208038825310fc01c40e7887a00e206bc43b007103562308038819f116c01c40cda32e0622053c3d701cd029606b8500811f163c047409d81b2029a04dc3bf0399018e2c681c5008e210a02bc49123f6501201fc5fb2ae900de01c83ff2382146a000c0370001003e2278038800300fc08884b1001e0004260803f07aa015c03183bb01c60f743ef9111013611c48ec835281370eec1ee87df03ba026c184882308f1026e16087df08be05d41784063864210c41d987a30591015e0c284b1001e0004260803f1a0e19d42cb86ed1a12015c27292b3083a01c41dd806306b2075414a4063877634240318469054a17f404e80b480e30c841c284b909024f2c8c584ac80af000468484b1001e130401f8d070cea0a2402b832108620e1420082c9028a0b0425c8481014a198436381290e76122443482bd05cd015e0008d09007e341c33a800f0b2e12c437680570bfa018e660886309720a4a02bc3bb01520d94000800f0092015c147847923c6095202bc3bb019901261ac80630529000601f8d070d0a003c2588057000201c404d80d50091026e007803f00ae12c468386850002))) (q (q (ReplayFast.packedGroup 6 0x1914321874f0002010c21a84cf02fa038c2a6815d07aa005c01640e38dd60b5425d402d8e12142c26d82db0331005e07a82390e12019c0e480a90e9e00040be84cf008606c404a863d0c8a190c1b98383002e076c016850b19e6038c0ac8f30805b0574168854d19a61bac1f98f24802f0e0c1b9802d0c6a0b3c00b815d0a990726054832d07f21d3c1e98001037b0ca4165924a80cf1c2407a823900ce020c1e5835f0651020e049874e80cf03d4054804301ea08dc11c87090e1e02a40e5809b039e020c17381d7039206f40338cc9022e047c180836680cf030407a823704721c2438780a90396026c0e7808305ce075c34c86a50bde19840f7863f00ce1e6c000874905fa1a4421a815905be03dc1668fa8837b16241d28ccb037a1a643c187850c7e44443f080010e92324448b83c283af1e2c78c408381360bac184830308620b9c3a480830859073e37582eb0612198c2ae8016839701cc8c2830110fe07f20e4c26504ce332a0dfc7151ed905ce3a7811d0ae2007a0b6c74f052a06a415c811c829b164413986b105bd049e04d80030002053424f82df0952049a0accf211d3209a4797864502e60f9a0a6d13510c6444418184ee825f0e9419b82c105ee1242084c31b03ae016207ac1c901ea04bc38a830d025e03d419981090cb2053404d936510c6444427c83bb182105362fb823502b1042608480d9046a0a02084c71502123f847c082b90a21042604d827d02120e1207ac12f02da08d40df8281125a093c15480f50e2a05320e4c361025d06fe09781bf06ca0d3c1ad8361094a0d9c00182df119207220dfc12f02da198c7f08715025d05b62fb816d037e49ec10741bf8a42142c0ae416d8bee06fc94d866b0ca251340b641bf837e0d8400141bf90ce50e20bbc4cb020905b62918002825f08ec097816d04f6152c082416d8cde04ba0acc66904a61c1a097c12f047505367c08fe10d4a3f0a09ec001000504d617582b7091504be32291a50c8a18f42a58103248205340bb86a5053503be00180e305ce000493b40eb851e0afc01c8e548187539405540b58dd250f2055c3b305d20f0a036c637047d01862c7917b026a072a02ac627028d007e001836904ea0f4410a806104e6007c1a085bf2329007e1cc82ff07760b741ee885d0fbe1fdc1da400981b202a4082400380120e643a78003052a134415c8275047a14444e54003803e1d3c0048055098e01b400180ab013616e405a86630cde418205ac0c304e502ae1cc83030155000e0048055098e0aec07582730b7204bc04d831b000602d2075c009057601b400f8055098e030e1cc940510ea21ec43e88ab0f2e1da4a8281cf02da0ccc04d83550b720d9a036c00907320154263842d280a43e415d82eb0b7204bc04d8cad08e1007e3a780090732015400f842d00da43e404ec2bb013a0baa036c42d0d1e15c4245401f8e9e0024036801f052a134415c8283286e09d200fc05500da002404e80c3003e13d4139401f801201b402a809d01861d3c15d86631d9e41840778521027a45dc00f40c3876a030c1e4406d8012015406f806d076a03ac141809d07ce1aac25a94de813b16e409780a680db00241cc8055098e027403682b9057605646238875222e323c146800900aa06fc053812f066106fe2dc82e282b309d413982f30b72026a04ec00900aa442c001816701d609d40978b6b04e501b61cc85a3054609da004c00904f2026c1fd838480130154036809d0012100204ec06d00aa09e410e832118720cec431406d80aa09e421883c3117e09f42dc82df096e0e1202ac05504f219ec02a83b302b246b413c405f8eb60baa02ac39906720ae415d805500da0c5c43a887b10fa445c3cb876900be06fc04e865905e106fe04d8871037e0eb4071405584f210b402a82fe8677441418b415982b210c219cc74f1f010cd626784a685471614151433185d609cc88583e6865f501413c42f980960be2193c0d5207d0c6606f839d05824cb436c8c4727d621d41038739222e0aa489a849e862f4ac42a242419c6a2d7412043158476090c02994528317021c120818d03150c469a382810c0249ea14ac68f05290c3e06a803921390a4e1498e8e8617454c131400ba54e002c28442f980a2041217bc45f0f0501061dc804085eb410c094903a8123094c04892b485e31cac2ba8c2e85db0cec1b342dd85ba010a174c4010ad60c8216ec33b06350b6e17d8173092d0b5e819846b20790b5617a82ec829b05347de42d382d6058c0738e3b1eee309c7b742ab84620aaa10dc29d25ea0b4c10d800f027641ea169d0c3211e035c857429d85a611d411b82d901f203dc1188f7911fa0b2414e42d385b202b40f0c2d305ee07840b1907a85a7423c8698129215d0b3619c92651ebd0b267cf80e71f5d0b1e81d904301ce415a152c49504d200f43ba429da11e40048578ed71db24072142c2851c8a3e6c0998faa850b0a1401c816b1f2d0a6e14d90851cca05ac83a429b853600e409990a4853739c40738e7c852b1344831428f85b640f2145c5930a4a05a4a3c87a882d3169c2374021804205a46944287aa5244020ccc4c51e7905360cc80d7029a39aa0ccd07b033239da0f8d537073207c2138c0ad011909be03a9127043d09b66778ce50072062212ed09120fa05ac736421f843e09740b181711d0d) (ReplayFast.packedGroup 6 0xa401e82b90b3100f601e80170012001c0c280c2807b005c0038185013612fc2c481428053001c0c2817d099e3c1a00bc35b0012005c0f98c770052030406c80f90136081466540358116001a006c077001900cea238276805300241d685ff05010026019809b0012167c014803106c200d43a483ec806b00cc00382e70136131426381d12ad61e42019c033113a00a2019c4c524d2000400484c524d20e1416f8585090212e42c88c8f10d61ff424d80c501824fa401e886d0eee218c337839b0786518426a84d30802334c019825b006a179c34e821100e100d62628029000e061400b811103a500ce2628029000e061408881ba805300a40048007006609f42a780010786056c04c4033805200cc331804f04ea017c01a809a80bf0e8c3318007226a16246658cc910c6031c08c812101f9013e00383cf0e92215c1f5809b0ba2016201ac029006600d49e18274806b1e94146403380520adc262812a8053127c1fa82e2801300240038185000200a40278009000200a401986630002001c4dc8b6b0fbe1f840ab815b0f72445c403828323de174c195402980660eec0148007093e0f9c45888c2806700240888007030a00cc01a804f899e2daa01ac001001100ce014800701120baa014c3d7000e0aec2c8805f07ae1534088800987ae001c0c28003003e00242a682bb042a0c94176814c8013001c0c283d70b2243e400f400780860d9400b80a90486013c004866f04c61314003803500ce06ac10b800300660f5409c86db005204b42c34067806a15347bc4009800e005c2dc8be507620364a728009015212cc26581c301f604b41b281ad00f2034c2de93470d2651cc12180af045a31048c3404f800e005c02785b907620364a7285cb001202a426583110c5a11ea027c66f098a3de401a854d06ca005c0d580a9000e090c10b92f129be14bc2658229052d00d6003804307560d8c907842b01a219bc262868f09a23f6a003c017000e010c1a880350106024c1c5804f0356153a027c09b002e013c053832f10ea445c90e404f802e02a4051403586a2026c00b80310856034401a827504e613c40f49464806b1624976839101a210ac0188035093e198c29d40358246453c1714027813616241d2801701063f640728f810d3a272a003c0350086026c00b83650152090c122820703d2001c013842b01a2013c09a8067056e09cc45f83e680cf127ca158274809f013c141849f091609d43ae836d18e5013e27882eb04e609541f34027800e005c054811b01461534093400786ca026c0278091000e029c19083c3004e005c1b280a90486085c29780df01da4b240cf85f50f21009e0608066800f0d9404d804f012202a400b80a3012a009c15d8006804f013c0548017014616241b283c305be44d4431886d22221d9c96480df0a5e03048f18026812b02a400b80a3009e0d9404a83c305be44d4331886310d644443dd884b2592037c12340958152005c05183a5060631fc25481748123026c21880a7013a02da027c3650856034490783910b12013c17594350859013e21580d1009e0f9ca1583b4809f005c1b280a90486081c2159149241e0dd41e680d1048a0244139831b098e059c89a82c110c644443e592c9063a037c36b852f009e0492048cc4710ea21ec88b8797226a02441b38319259100d6021803500670004001836301a2005c054834709ce07e4019824500a602cc912852b22921a2c13740358002000c06884c48067005c054820c802f00cc02180e3006a005c115822f006618a404a83ab01c20b841f691870c0e1314337807f01d5025607980950136038c1ac861f07f6522c18d40f3806a0b9c04d80e3023e124466487830cc2444494684c5291609da04ac09501c503ae2678f1081c700d40018017046208bc01980010086133c0be857a812b005c115822f07da1c3c1434035806a43fc01a8017042a02540b28f8102c2153204ac035058a005c115822f0e1e43f40414035802e085418380e3012a153400b822b1e8e08c41178f811eda38ec38780351eea547c7be4095802e08ac04a80e3002e08541158231045e00cc04d808301263e047ca8e4d0aa206342d4810881c7038c1fc809b002e08c411793d30302045c2628cc881c700cc021408b85ce3c5a019c03306a2005c04582310c8a03cc0bb40b5851e03ac15f902e811702a432284cb020500ce00b823100660d8c045409185d6059c1f34033802e00cc10b813d0122060c0858c788123005c11785e88067005c117803280cf22dc1c24033846218a41899186802f005c07a8239015208dc04880010086019ca458095013603bc019820102aa19642f0409587620b82048c0f5046e005c32182390122000c1d482e101520fb48a693ab0e1e08840e5804309a215e2048c0a901221c1c04d93d30e9e35742d4887502be48f43a7943902ca05cc190402da4b6071a00bc0170b6600b400b809507a20c3204ac0f5047202a40168067002e18f432180b50a9e095c155929b02dd019e37783d3000206f4196402d802e03d4054863d0472190c01680030002010c19a84cf02fa153479983d502ba3434159402d8b66005e07a80950152191411c82370e1e1c2403381c9002e4f0c07087d3050e13143378c270086143410d81fb05f6413c80e829121b1005e07a82390e12019c0e480a90c7a)) (q (ReplayFast.packedGroup 6 0xc9a027ce5502c6396a01ac007010600d2026c08b0112136402b40298b9a170c0589184803b104caba841703ee06bc06c834f02fd001e04180f900a2001c045805f049200a2003c00700c2022402c805101f2020c0268209233e4cac00e8186809b018402880f901060a4c18790d7036e425a003c04d000d00ee01d90b9210606dc73d404da68a03e402780510106013405a802f83ca1a64017404d818e19742e680bb01060864217808128fe1c24014c08301f20144014402f81ae09740738110800f00bc026805101f2020c04c82850e2a4cac0d6800700850136017805101f2020caa88284805f0174021805b005e014407c808303fe00e4004804d27024b1434c857c809b020c02880f900121ae4101804309b2149c0fb804d02a2001c0fb82ef047d0176041805c807700ec09481711cdd016e041800b00e100be0418057005e1964041805700a203e413680710106015c1c681b3036206d402880f90e2a1c3c0d78503009a07043f880dc80af03840384051a66a020c9a5805b250e171432e85c300a203e402b826f0d4603e4041933500b6391c7e2816b1f59016e94385c50cba170c89891a526964664235808b012a136407081b106ee0e2413f953c80af022402b8d6b1ad2396c826816b00b640fa02bc0890806015c5f98e5917e2058c72a805ba33211ac040808b0a52494202bc08901aa05c46b28d6705ae40f404585290499011e04180f280773a54099909c8073015c81a904d0072396a014c189005203540db8f9a80533f1401c8f9c80473f142898fac8017196402d80a500c203d4005804700e6008c38a80f30bae09ba011d38b014a1964017805f008e013c070800b004601cc27184cd02ae016c03080f500ee529c25a866f012600a40d784fd09fe002431c806b045600ec0f98233014e052a035c0090c7206bc0ab8093047601fc03580fb0c62027c8f38115014f029c128820b01d6108c54c409f8282175a039c0a50cb200bc023805b00c203d407f94fb0509011e32c802f014a002c011866f01f202a407b80732496011c04f81f4808f029400580a90cb200bc011924b00b6018407a80d12265008e02f8023022651ec070400b80b6029403080f5022e02a40658043001607b438a92328017029408b80a9019603e402d806101ea19bc04981ed008e018438a870f046e1894005814e822f016c052806101ea017c32c802f2716013c0708203022e138c0fb811909fa17dc004411983ee55d4142411780b6029403080f50cb200bc07f853329f61c2400440f58cb200bc33780930d2610cc2179199009e03fc00880810a52061c0d681a706ba03d2052c693028e045c052813e822f0be489340a58cde17dc0528417001d03268e0841300d210542e180c9011904460998e8881af0444858400f801e035a088c25d007239e2086c53f0d3a1a6485a410983461a7484f40c58e0a1c3c06240ff8116022407f40fd8e2a01d202ec0a901e60d9402e40f58446054c04582030a6103ce0548009234a0ac2077c7410306105410180d281db087c2f186a30d3242dc0b58e9281af3e6c7d580d71f7103ae53b819d041503960f086a32172435c073909c8093068c02440e39d9a068c76540038516000a070c16900050086010800281bf218400140d9844a000a069c1dd0005034614f800280c7018c00140cd88ca000a063c1d9000503161578002817f02fc00140c3989e000a060c2c3000502f61358002816f15dc00140b383be000a057c85f000502ae365800281471bdc001409da472000a04dd383000502669ce8002812b50bc0014093a7b2000a048c1c50005023e91d80028117164c00140898b16000a042c5950005020e264800280ef1d1c00140758b62000a038c5ad0005019e2d5800280c3169c001405f8b4a000a02cc58d0005003e0078fa901ce3e62007c13b001e3e5a02bc057206606dc72c405781aa068c729404f8c9e02f2024c2d904c240dc34a903880834e5c00140338372040a018d2a522e60ab2014c74d0005009e2f88002803f3f4475284951f39005e03b92d8801311ec03a400783160902001c009002e000c1d4801f079a00c400381b101b2010474b40078136000c00f8031079a00a400b8009000e0a8418d812f0859007e0148017000e007c13a8059004e015c04d4027803e000c00b8009000e06141fc94e50a19007e00180290012001c00f809b07f25394013839f0066453c21682e507dd00ce003846905ca1042013c029002e0d64251831a803f00a400b800904b2007c1bc83a10635007e0038029023e124466487830cc2441401940038052000c00b8009003e09e41908027009236dc04788630289012601481a9003f00a4001801702da00a40038185003e000ca1d8008808304343e84029801200a4a498001000e01241cf804f00820f0ca388791222e323c1c2404180920e7c0208006809f012400480292926024c06c83b100020f4c00b800700be2324619811d009e125a02fc0090052524c04980d9076200041e98017000e061413e80ab009f092c0304049800200240149493002e001c190832b03e20ae4088811c807b18b401ac00d233100a6004948b001200a4127800107aa03340038185002e0acc0be808503d600f401a80ef0e1614741e183bb009100f61ea8009002e0ec406c87d1021a070a014c0070002) (q (ReplayFast.packedGroup 6 0x3e008800b00621a4c00440078016003400180011c76025c003846d25b203a2003c007001e004c7838f75002a3ddc0218191037d00567ba80131e0e3dc4001800d1c76028400380011ee6002431c861308ee312c30080b30fea1ec400a864d17c61a2400c862f004a3d6a009c00b001e05f41838f7100220a240018f7500363db418f83231eb6004c0378621005a084a00dc00b001e003471d8c311dca065c0214015802a3dea008c003015a004200ac00509423dc2008c00d001200040818e43002201f472084a11c924b8404640118002040c9b581048017000c0048011015a002a008c00100ea002404e858317c61c24074400d802200540068001010e041408180b90012000c04680db00fa106c09b806c802b021c004801100020414001808d01b601148b9860101790046006800f0002010c03a871503150036043800900170004081810503ce01d4005808f035e106c0d2400b800202dc03a8103020a01e40f380032906106c00881ae801300040068226800b00040048f0d00360014000801f00390026002801b0002002400580211f0d002e00180a1012e003c000904b011603040bc800a8013002400a402180023ee400081971dd9007e0c88fb8803b00047c34005800600040028270802b00047214009800200240438005011900260078043002a000478680870002040c08281e70011005600a801b801e010a00ac001031e3ee2009c2b50031003e1b2800e80231c44066400f817e000a005c00b004d0036322800c80133bb40c98f868007000400480c90112019c04280030bb2012c20b830b001b0024613800280171364a9140038012000417c81050016000c953808c801702249a540098002003c00080550002033a003c00100e9001600080fc80070004033808b04bd00060008089000e020c00180f7000a1ae497a8035001a00ac08382d9272a02a430685c30d26022c26c92510d9a034c01484170036002400f85728013416c757909b1db6409415290e4800b000c0028c270196020c00485e3293a04340b191588013001404180030096105c0288000800b020c0f68039000600040448009000a188c061870f0c86455434785032556095c26e81a0801308c400140058002000c01c80050e2a02a402180f7055a030c384870f0a1230c42bc851d11b1001602f84d90d7a078a001c007010603ec0018005001202d4104800b005d00260008007010600d401587c50b9a16ec02640058006020c00285c30bf6180401a8008800b000c00080832aea105c0098011000a0864a3d80c72a561c3c004c0ed009e178a002c0070106105c00880052aea000402681af03ee00241a880ee8013020caba8001000e105c0088005002a01340bd81f68007000404180030012190c63c81af003a4c8a004c03d000e03ec0418021007a001c07d80831a5200240788416800700f40418003006e34a4aba8008806f00f4001800701f6020c010c2a7047e46940044003807a020c01f82848003001c0418003082600dc00081f901520d9463c803d021603ec104803b00ee08ec3478053022900060418021006e001c00081b100b2024404d80df296a194c02080f70462018c15e810f0146015a020c037007a001c06f80910126020c0108003082603ec01d8047062900ee97882a701561a3a000c043010600dc001927b000e00ec0a78e6119524afc04180370082000c93d841300920a740808195026247843c19111220a54dc95884f300020192024c0830006104c142403b808600ec1ad81af0092055c0418021006e0d6c003800324f632a401e80410826021c14e8237020206541808399018a13cc0cd813080930d6c919403b806e00f404180210006104c01d81af008f1c54104403b806e010c01e80830042000c93d8413000e0a7411b8281132a05247748eeb01ce3bba01bc083006e000c209800b0d2600d401cc0831f6e3f3c0738fa6806f008401b80210c72020c0018413007200bc043803b0afe1a647d7403b80761a647d080e71f9100ee1648fc68073020c7b882d31ee900de00392f5263603ea010c08300761ae401b80210006104c003804720b23ab481a80350072403c82684950c5a03dc05480e320b6041c021829905f62cfa023c03b006e008401e91588077020c001841303d900de34980350106000c209927b0016008401d90e88043020c00184130036002c349927b006a0bd434e80368037020c00d8021053a07fa010c6a3010600f40e6401b8106006c34a86a32072068c2f1401b810607840ff85e302120122001c00322a6006c32180210b86020c02390e921ce53ec01a803b807642e407b84ab1db9011e00191530036190c01085c30106011c34e906129f600d417a40478006454c00d86430042170c04190eb29f600d401bd0a1025242f2010c0210d2a1a8c8314021a1d21a6482e401b8006454c2e18083001600d401b86430bc607840ea86990d460434073909a8007011c03b802100f6001c042874306fa0dc498080030106190c337805a800717142e18083248210cc9d991990036000a02dc03701ca0b1a01bd1c100d203b401b4047807a011c041864303d9011e0428007010647040348757082a004c0088653000a4afc02d80e10042011c18281f680b7020c20a80150b8e000427140518186454a01ec007010600f2027c04f02d6) (ReplayFast.packedGroup 2 0x38005001600340018001015a040c7218e491c8e26cc5654007800202bc001800b0026001400882890012219c8a99155231a3eb41c3860d0c563d8c00c8c3b00de1ebc3f98023038d0016003800f0d4e0012007c00b001e004e00080170065)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32602 : (runProg 6 (evenMask 217) (s32602,get4 s32602 0) p32602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h88 h102 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7547 u108 108),(R u1 Z3 1)⟩,⟨Z927,Z4916,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5998,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6644 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3950,Z7739,(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),Z5114,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6188 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2801 39),Z6858,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4322,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1357,(R Z5476 u102 102),Z1357,Z1357⟩,⟨Z2182,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2182,Z2182⟩,⟨Z3051,(R Z7273 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R Z563 u79 79),Z4496,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1492 93),Z5653,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6498,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3434,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7616 u108 108),(R u65 Z27 65)⟩,⟨Z979,Z4978,Z979,Z979⟩,⟨(R u39 Z1771 39),Z6038,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2591 49),Z6690,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4085 u102 102),(R Z7765 u64 64),(R u72 Z180 72)⟩,⟨Z1173,(R Z5148 u102 102),Z1173,Z1173⟩,⟨(R u39 Z1983 39),(R Z6232 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2852 56),(R (R Z6937 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z472,Z4352,Z472,Z472⟩,⟨Z1395,Z5522,Z1395,Z1395⟩,⟨(R Z2211 u47 47),Z6390,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7332 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z594,Z4535,Z594,Z594⟩,⟨(R u29 Z1508 29),(R Z5708 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6540,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3493,(R (R Z7449 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7658 u88 88),(R u1 Z44 1)⟩,⟨(R u84 Z1039 84),(R Z5003 u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1822,Z6088,Z1822,Z1822⟩,⟨(R u124 Z2668 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z247,Z4131,(R Z7797 u108 108),Z247⟩,⟨(R u29 Z1255 29),(R Z5422 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,Z6270,Z2041,Z2041⟩,⟨(R u62 Z2952 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z500,Z4420,Z500,Z500⟩,⟨(R u84 Z1441 84),(R Z5553 u102 102),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2249,Z6428,Z2249,Z2249⟩,⟨Z3260,Z7383,Z3260,Z3260⟩⟩,⟨⟨Z715,(R Z4596 u102 102),Z715,Z715⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5755 u102 102),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2505 49),Z6572,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3540,(R (R Z7466 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R (R Z7681 u64 64) u88 88),(R u1 Z91 1)⟩,⟨Z1102,Z5088,Z1102,Z1102⟩,⟨Z1838,Z6132,Z1838,Z1838⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6838 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u15 Z314 15),Z4162,(R (R Z7829 u64 64) u108 108),(R u15 Z314 15)⟩,⟨Z1323,Z5447,Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),(R Z7176 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u15 Z525 15),Z4452,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5601,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2318 109),(R Z6462 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4671,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5856,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2522,(R Z6604 u108 108),Z2522,Z2522⟩,⟨Z3615,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3706,(R (R Z7551 u64 64) u108 108),(R u1 Z14 1)⟩,⟨Z955,Z4955,Z955,Z955⟩,⟨Z1733,Z6008,Z1733,Z1733⟩,⟨(R u113 Z2558 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4062,Z7743,(R (R Z162 u8 8) u20 20)⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨Z1927,Z6196,Z1927,Z1927⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6865 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z429 u13 13),Z4330,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1362,Z5493,Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z6358,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3083 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z568,Z4513,Z568,Z568⟩,⟨(R u93 Z1496 93),Z5662,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6508 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3455,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7634 u88 88),(R u65 Z31 65)⟩,⟨(R u84 Z1018 84),(R Z4982 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,Z6052,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z6698 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4094,Z7771,(R u84 (R u72 Z184 72) 84)⟩,⟨(R Z1195 u88 88),Z5156,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1993 39),Z6242,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6944 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z478,Z4374,Z478,Z478⟩,⟨Z1408,Z5527,Z1408,Z1408⟩,⟨Z2232,(R Z6402 u88 88),Z2232,Z2232⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7341 u88 88),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4552,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5716,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u108 108),Z6548,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3500,(R (R Z7453 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R Z7662 u88 88),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),Z5011,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R Z6098 u64 64),Z1826,Z1826⟩,⟨(R u49 Z2687 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z265,Z4136,(R (R Z7802 u64 64) u108 108),Z265⟩,⟨(R u93 Z1287 93),Z5430,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2074 72),Z6280,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2970 u60 60),Z7105,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z504,Z4429,Z504,Z504⟩,⟨Z1445,Z5571,Z1445,Z1445⟩,⟨Z2257,Z6436,Z2257,Z2257⟩,⟨(R u124 Z3297 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4603 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5773,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2509 113),Z6580,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R Z7690 u108 108),(R u1 Z101 1)⟩,⟨Z1111,Z5092,Z1111,Z1111⟩,⟨Z1850,(R Z6144 u108 108),Z1850,Z1850⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6842,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4168,(R Z7839 u64 64),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1341,(R Z5455 u102 102),Z1341,Z1341⟩,⟨Z2144,(R (R Z6314 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u124 Z3029 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z536,Z4470,Z536,Z536⟩,⟨(R u29 Z1470 29),(R Z5608 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R Z6470 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R Z7421 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z883,Z4691,Z883,Z883⟩,⟨(R Z1655 u80 80),Z5974,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z6612,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3633,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R Z7576 u88 88),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z4961,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1753,Z6016,Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4074,(R Z7750 u108 108),(R (R Z167 u8 8) u20 20)⟩,⟨Z1155,(R Z5129 u102 102),Z1155,Z1155⟩,⟨Z1940,(R Z6206 u108 108),Z1940,Z1940⟩,⟨(R (R Z2838 u103 103) u120 120),Z6869,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4336 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5509,Z1370,Z1370⟩,⟨Z2193,Z6368,Z2193,Z2193⟩,⟨(R u124 Z3091 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z575,(R Z4519 u102 102),Z575,Z575⟩,⟨Z1500,Z5671,Z1500,Z1500⟩,⟨(R (R Z2381 u102 102) u126 126),Z6520,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3462,(R (R Z7441 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z7644 u88 88),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),Z4991,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1813 u103 103),Z6066,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6708 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z194,Z4100,(R Z7778 u108 108),Z194⟩,⟨(R Z1199 u88 88),Z5173,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6252,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2902 49),Z7055,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z489,Z4383,Z489,Z489⟩,⟨Z1412,Z5536,Z1412,Z1412⟩,⟨(R Z2238 u108 108),Z6412,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7348,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4564,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5724 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6556,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3506,(R (R Z7457 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R (R Z7669 u88 88) u108 108),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z5022 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R (R Z6110 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2714 113),(R Z6818 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4146,(R Z7816 u64 64),(R u72 Z276 72)⟩,⟨Z1304,(R Z5434 u102 102),Z1304,Z1304⟩,⟨(R u45 Z2090 45),Z6288,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2987 124),Z7126,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z509,(R Z4435 u102 102),Z509,Z509⟩,⟨(R u124 Z1449 124),Z5587,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2267 u60 60),Z6444,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3317,(R (R Z7405 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4620 u102 102),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1590 93),(R Z5796 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3581,(R (R Z7474 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z7713 u108 108),(R u65 Z115 65)⟩,⟨Z1119,Z5097,Z1119,Z1119⟩,⟨Z1857,Z6156,Z1857,Z1857⟩,⟨(R (R Z2785 u102 102) u126 126),Z6848,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4186,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1348,Z5463,Z1348,Z1348⟩,⟨Z2151,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2151,Z2151⟩,⟨(R u124 Z3033 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z547,(R Z4478 u102 102),Z547,Z547⟩,⟨(R u93 Z1484 93),Z5616,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R Z6478 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z907 u20 20),Z4708,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1659,(R Z5982 u88 88),Z1659,Z1659⟩,⟨(R u49 Z2530 49),Z6620,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3647,(R Z7515 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R Z7596 u64 64),(R u65 Z23 65)⟩,⟨(R u84 Z969 84),Z4968,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1762,Z6024,Z1762,Z1762⟩,⟨(R u49 Z2587 49),Z6674,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4079,Z7754,(R u84 Z175 84)⟩,⟨Z1167,(R Z5139 u102 102),Z1167,Z1167⟩,⟨Z1946,Z6218,Z1946,Z1946⟩,⟨(R u56 Z2844 56),Z6921,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z460,Z4347,Z460,Z460⟩,⟨Z1381,Z5515,Z1381,Z1381⟩,⟨Z2204,Z6382,Z2204,Z2204⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7307,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z585,Z4528,Z585,Z585⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5688,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,(R Z6530 u64 64),Z2435,Z2435⟩,⟨Z3467,(R (R Z7445 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R Z7648 u88 88),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),Z4996,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1818,(R Z6076 u108 108),Z1818,Z1818⟩,⟨Z2628,(R Z6778 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4118,(R Z7786 u64 64),(R u65 Z221 65)⟩,⟨(R u56 Z1210 56),Z5418,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6262,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z496,Z4402,Z496,Z496⟩,⟨Z1419,Z5545,Z1419,Z1419⟩,⟨Z2243,Z6420,Z2243,Z2243⟩,⟨Z3244,(R Z7370 u108 108),Z3244,Z3244⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4572,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5738,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6564,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3528,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z87,Z3855,(R Z7673 u88 88),Z87⟩,⟨Z1095,Z5037,Z1095,Z1095⟩,⟨Z1834,(R Z6122 u88 88),Z1834,Z1834⟩,⟨Z2734,(R (R Z6822 u88 88) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z287 72),Z4152,(R Z7823 u108 108),(R u72 Z287 72)⟩,⟨Z1316,Z5442,Z1316,Z1316⟩,⟨(R u109 Z2110 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3018,(R (R Z7157 u64 64) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),Z4447,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1453 84),Z5593,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2314 109),(R Z6454 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3323,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5810 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),Z6596,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,Z7735,(R u65 Z125 65)⟩,⟨Z1139,Z5105,Z1139,Z1139⟩,⟨(R Z1866 u108 108),Z6180,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2794 56),Z6852,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u72 Z392 72),Z4314,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1353,Z5468,Z1353,Z1353⟩,⟨Z2158,(R (R Z6334 u16 16) u80 80),Z2158,Z2158⟩,⟨Z3038,(R (R Z7200 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R Z559 u79 79),Z4490,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1488 93),Z5633,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R Z6488 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z923 84),Z4910,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5990,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6636 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3672,(R Z7524 u108 108),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R Z7548 u108 108),(R u1 Z5 1)⟩,⟨Z929,Z4920,Z929,Z929⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R Z6646 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3970,(R Z7740 u64 64),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z5116,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6190,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u39 Z2807 39),(R Z6862 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4325,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1358,(R Z5480 u102 102),Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z6350,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3079 124),(R Z7286 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4510,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1493 93),(R Z5654 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6500,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,(R (R Z7434 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R (R Z7617 u64 64) u108 108),(R u65 Z28 65)⟩,⟨Z980,Z4979,Z980,Z980⟩,⟨(R u39 Z1782 39),(R (R Z6042 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2602 113),Z6692,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4086 u102 102),(R Z7767 u64 64),(R u84 Z181 84)⟩,⟨Z1174,Z5150,Z1174,Z1174⟩,⟨(R u39 Z1984 39),(R (R Z6236 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2853 56),(R (R Z6938 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z475,Z4366,Z475,Z475⟩,⟨Z1396,(R Z5523 u102 102),Z1396,Z1396⟩,⟨(R Z2212 u47 47),Z6392,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7334 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5710,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6542 u108 108),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3495,(R (R Z7450 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R (R Z7659 u64 64) u88 88),(R u1 Z45 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5005,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1823,Z6090,Z1823,Z1823⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z256,Z4132,(R Z7798 u108 108),Z256⟩,⟨(R u29 Z1267 29),Z5424,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 Z2042 56),Z6272,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2953 62),(R Z7088 u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z501,Z4422,Z501,Z501⟩,⟨Z1442,(R Z5554 u102 102),Z1442,Z1442⟩,⟨Z2251,Z6430,Z2251,Z2251⟩,⟨Z3261,(R Z7391 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z718 u80 80),(R Z4599 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5756 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z6574 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3542,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R (R Z7684 u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z1105,Z5089,Z1105,Z1105⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6839,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4163,(R (R Z7831 u64 64) u108 108),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1327,Z5448,Z1327,Z1327⟩,⟨Z2133,(R (R Z6308 u16 16) u80 80),Z2133,Z2133⟩,⟨(R Z3024 u60 60),(R (R Z7188 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u15 Z529 15),Z4466,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u124 Z1458 124),Z5602,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),(R Z6464 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R (R Z7417 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4675,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5954,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z6606,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,(R (R Z7484 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z7567 u88 88),(R u1 Z15 1)⟩,⟨(R Z957 u20 20),Z4956,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,Z6010,Z1735,Z1735⟩,⟨Z2574,Z6654,Z2574,Z2574⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4066,(R Z7747 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨Z1149,Z5126,Z1149,Z1149⟩,⟨Z1931,Z6198,Z1931,Z1931⟩,⟨(R Z2835 u120 120),(R Z6866 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4331,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,Z5494,Z1363,Z1363⟩,⟨Z2187,Z6360,Z2187,Z2187⟩,⟨(R u124 Z3085 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z569,Z4515,Z569,Z569⟩,⟨(R u93 Z1497 93),(R Z5663 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6512,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R (R Z7438 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R (R Z7636 u88 88) u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),Z4985,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1800,(R Z6054 u88 88),Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R Z6700 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4096,(R Z7775 u64 64),(R u72 Z185 72)⟩,⟨(R Z1196 u88 88),(R Z5159 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1996 39),Z6244,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z483,Z4378,Z483,Z483⟩,⟨Z1409,Z5531,Z1409,Z1409⟩,⟨Z2235,(R Z6404 u88 88),Z2235,Z2235⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7342 u64 64) u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4555 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1529 93),(R Z5718 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6550,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3501,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z7663 u88 88),(R u65 Z65 65)⟩,⟨(R u29 Z1056 29),(R Z5012 u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,Z6102,Z1827,Z1827⟩,⟨(R Z2705 u61 61),(R (R Z6791 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z267,Z4138,Z7803,Z267⟩,⟨(R u93 Z1292 93),Z5431,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6282,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z2975 124),(R Z7108 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z506,Z4431,Z506,Z506⟩,⟨(R u124 Z1446 124),Z5572,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2260,Z6438,Z2260,Z2260⟩,⟨Z3300,(R (R Z7402 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z722,(R Z4604 u102 102),Z722,Z722⟩,⟨(R u93 Z1580 93),Z5774,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6582,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R Z7696 u64 64),(R u1 Z102 1)⟩,⟨Z1114,(R Z5093 u102 102),Z1114,Z1114⟩,⟨Z1851,Z6146,Z1851,Z1851⟩,⟨(R (R Z2782 u120 120) u126 126),Z6843,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4170,(R Z7845 u64 64),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1342,Z5457,Z1342,Z1342⟩,⟨Z2145,(R (R Z6316 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u124 Z3030 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z541,Z4472,Z541,Z541⟩,⟨(R u29 Z1474 29),Z5610,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R Z6472 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z904 u20 20),Z4692,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5976,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6614,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3639,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z7581 u108 108),(R u65 Z20 65)⟩,⟨Z962,Z4965,Z962,Z962⟩,⟨(R Z1759 u102 102),Z6018,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2578 49),Z6662,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z172 72),Z4075,(R Z7751 u108 108),(R u72 Z172 72)⟩,⟨Z1158,Z5133,Z1158,Z1158⟩,⟨Z1942,(R Z6208 u108 108),Z1942,Z1942⟩,⟨(R Z2839 u103 103),Z6870,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4341,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z5510,Z1374,Z1374⟩,⟨Z2197,(R Z6374 u108 108),Z2197,Z2197⟩,⟨(R u124 Z3093 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z579,(R Z4520 u102 102),Z579,Z579⟩,⟨(R u29 Z1501 29),(R Z5674 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6524,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R (R Z7442 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R (R Z7645 u88 88) u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z1029 84),Z4992,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1814 u103 103),Z6068,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4102,(R (R Z7781 u64 64) u108 108),(R u1 Z195 1)⟩,⟨Z1200,Z5178,Z1200,Z1200⟩,⟨(R (R u39 Z2002 39) u47 47),Z6256,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u49 Z2907 49),Z7057,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z491,Z4384,Z491,Z491⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨(R Z2239 u108 108),Z6414,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7352 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4568,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u126 126),Z5732,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6558,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3517,(R (R Z7458 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3850,(R (R Z7670 u88 88) u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z5023 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z6114,Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z6819 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,Z4147,(R Z7818 u108 108),Z281⟩,⟨Z1307,Z5436,Z1307,Z1307⟩,⟨(R u45 Z2095 45),(R Z6290 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2988 124),(R Z7136 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z510,(R Z4436 u102 102),Z510,Z510⟩,⟨(R u84 Z1450 84),Z5588,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2299 45),(R Z6446 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R (R Z7406 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4650,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1592 93),(R Z5797 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z6590,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3582,(R (R Z7475 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R Z7714 u108 108),(R u65 Z116 65)⟩,⟨Z1121,Z5101,Z1121,Z1121⟩,⟨Z1860,Z6162,Z1860,Z1860⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6849 u108 108),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z380 72),Z4187,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1349,(R Z5464 u102 102),Z1349,Z1349⟩,⟨Z2152,(R (R Z6326 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 Z3034 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z548,(R Z4479 u102 102),Z548,Z548⟩,⟨(R u93 Z1485 93),(R Z5619 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R Z6480 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u84 Z920 84),Z4906,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5984 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6624,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,Z7520,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R Z7605 u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z970 84),Z4969,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1763 u102 102),(R Z6026 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z4081,Z7755,Z176⟩,⟨Z1170,Z5142,Z1170,Z1170⟩,⟨Z1948,Z6222,Z1948,Z1948⟩,⟨(R u56 Z2846 56),(R (R Z6932 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z465,Z4349,Z465,Z465⟩,⟨Z1383,Z5516,Z1383,Z1383⟩,⟨Z2205,Z6384,Z2205,Z2205⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7309,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4531,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1505 29),Z5693,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6534,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3488,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R (R Z7651 u64 64) u88 88),(R u1 Z41 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4997,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1819,Z6078,Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4119,Z7787,(R u65 Z227 65)⟩,⟨(R u56 Z1216 56),Z5419,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z2035 39),Z6264,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2933 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z497,Z4403,Z497,Z497⟩,⟨Z1425,Z5546,Z1425,Z1425⟩,⟨Z2244,(R Z6422 u108 108),Z2244,Z2244⟩,⟨Z3245,(R Z7376 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4587,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5742,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2497 49),(R Z6566 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3531,(R (R Z7462 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3857,(R Z7674 u88 88),Z88⟩,⟨Z1098,Z5041,Z1098,Z1098⟩,⟨Z1835,Z6126,Z1835,Z1835⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z6823 u88 88),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z290,(R Z4154 u102 102),(R Z7824 u108 108),Z290⟩,⟨Z1317,Z5443,Z1317,Z1317⟩,⟨(R u109 Z2115 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3020 u60 60),Z7159,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u15 Z519 15),Z4449,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5597,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2315 109),(R Z6456 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4655,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u64 64),Z5838,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2518 113),(R Z6598 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R (R Z7479 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7736,(R u65 Z126 65)⟩,⟨Z1140,(R Z5106 u102 102),Z1140,Z1140⟩,⟨(R Z1868 u108 108),Z6182,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6855 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4316,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1354,Z5472,Z1354,Z1354⟩,⟨Z2159,(R (R Z6336 u16 16) u80 80),Z2159,Z2159⟩,⟨Z3042,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R Z560 u79 79),Z4492,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1489 93),Z5638,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6490 u64 64) u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3422,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u84 Z924 84),Z4911,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5992,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6638 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3674,(R Z7530 u64 64),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z7549 u108 108),(R u1 Z8 1)⟩,⟨Z934,Z4952,Z934,Z934⟩,⟨Z1723,(R Z6002 u108 108),Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z6648 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z139,Z4050,(R Z7741 u108 108),Z139⟩,⟨Z1146,Z5117,Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z6192,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,(R Z6863 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4326,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1359,Z5488,Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z6352,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3080 124),(R Z7291 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z565,Z4511,Z565,Z565⟩,⟨(R u93 Z1494 93),Z5657,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6504,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3452,(R (R Z7435 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,Z7619,(R u65 Z29 65)⟩,⟨Z988,Z4980,Z988,Z988⟩,⟨(R u39 Z1783 39),Z6046,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2603 113),Z6694,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,(R Z4087 u102 102),(R Z7769 u108 108),Z182⟩,⟨Z1187,Z5151,Z1187,Z1187⟩,⟨(R u39 Z1987 39),Z6238,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2856 56),(R (R Z6940 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z476,Z4368,Z476,Z476⟩,⟨Z1406,Z5525,Z1406,Z1406⟩,⟨Z2229,Z6396,Z2229,Z2229⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7336 u88 88) u108 108),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4550,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5711,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2469,(R Z6544 u108 108),Z2469,Z2469⟩,⟨Z3496,(R (R Z7451 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R (R Z7660 u88 88) u108 108),(R u65 Z62 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5006,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1824,Z6092,Z1824,Z1824⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z257,Z4134,(R Z7800 u108 108),Z257⟩,⟨(R u93 Z1281 93),Z5425,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2044 56),Z6276,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z2964 62),Z7091,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z502,Z4426,Z502,Z502⟩,⟨(R u124 Z1443 124),(R Z5558 u102 102),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2253,Z6432,Z2253,Z2253⟩,⟨Z3263,(R (R Z7398 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z719 u80 80),(R Z4600 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5760 u102 102),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2507 113),(R Z6576 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3543,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R (R Z7687 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1107,Z5090,Z1107,Z1107⟩,⟨Z1847,Z6138,Z1847,Z1847⟩,⟨(R u56 Z2750 56),Z6840,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u39 Z316 39),Z4166,Z7833,(R u39 Z316 39)⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨Z2136,(R (R Z6310 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3026 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u15 Z530 15),Z4467,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5603,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2320 109),(R (R Z6466 u88 88) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,(R (R Z7418 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5962,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6608,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R (R Z7571 u88 88) u108 108),(R u1 Z16 1)⟩,⟨(R Z958 u20 20),(R Z4957 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,Z6012,Z1736,Z1736⟩,⟨Z2575,Z6656,Z2575,Z2575⟩⟩,⟨⟨(R Z165 u20 20),Z4067,(R Z7748 u108 108),(R Z165 u20 20)⟩,⟨Z1151,Z5127,Z1151,Z1151⟩,⟨Z1936,Z6200,Z1936,Z1936⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6867 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5498,Z1368,Z1368⟩,⟨(R Z2188 u108 108),Z6362,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3087 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z573,Z4516,Z573,Z573⟩,⟨(R u93 Z1498 93),Z5666,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6516,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R (R Z7439 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7641 u88 88),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),Z4986,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1811,Z6058,Z1811,Z1811⟩,⟨(R u113 Z2613 113),Z6702,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4098,(R Z7776 u108 108),(R u84 (R u72 Z186 72) 84)⟩,⟨(R Z1197 u88 88),(R Z5160 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6246 u88 88),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6976 u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z486,Z4381,Z486,Z486⟩,⟨Z1410,(R Z5533 u102 102),Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z6408,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,Z7345,Z3211,Z3211⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4556 u102 102),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R Z5719 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6552,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3503,(R (R Z7455 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R (R Z7667 u88 88) u108 108),(R u65 Z66 65)⟩,⟨Z1065,Z5016,Z1065,Z1065⟩,⟨Z1828,Z6106,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4142,Z7804,(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),Z5432,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨(R u124 Z2976 124),(R Z7112 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z507,Z4432,Z507,Z507⟩,⟨(R u84 Z1447 84),Z5576,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2263 u60 60),Z6440,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3309 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4618 u102 102),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1581 93),Z5778,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R Z7698 u108 108),(R u1 Z103 1)⟩,⟨Z1117,Z5095,Z1117,Z1117⟩,⟨Z1854,Z6150,Z1854,Z1854⟩,⟨(R (R Z2783 u102 102) u120 120),Z6844,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4171,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1343,Z5458,Z1343,Z1343⟩,⟨Z2146,(R (R Z6318 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3031 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z542,Z4475,Z542,Z542⟩,⟨(R u29 Z1477 29),Z5611,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R Z6474 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z905 u20 20),Z4706,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5978,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6616,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,(R Z7494 u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,Z7588,(R u65 Z21 65)⟩,⟨(R u84 Z967 84),Z4966,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1760 u102 102),Z6020,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2579 49),Z6666,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4076,(R Z7752 u108 108),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1160,Z5137,Z1160,Z1160⟩,⟨Z1943,Z6214,Z1943,Z1943⟩,⟨(R u56 Z2841 56),(R Z6873 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z455,Z4345,Z455,Z455⟩,⟨Z1376,Z5511,Z1376,Z1376⟩,⟨Z2198,(R Z6376 u108 108),Z2198,Z2198⟩,⟨(R u124 Z3096 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z580,Z4526,Z580,Z580⟩,⟨(R u29 Z1502 29),(R Z5675 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6526,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3464,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R Z7646 u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z1030 84),(R Z4993 u102 102),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1815,Z6070,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4103,Z7782,(R u1 Z200 1)⟩,⟨Z1203,Z5182,Z1203,Z1203⟩,⟨Z2030,Z6258,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7066,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,(R Z4386 u102 102),Z492,Z492⟩,⟨Z1414,Z5541,Z1414,Z1414⟩,⟨(R Z2240 u108 108),Z6416,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7361 u64 64),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4569,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,(R (R Z7459 u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3852,(R (R Z7671 u88 88) u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R Z5024 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z6118,Z1832,Z1832⟩,⟨(R u113 Z2720 113),(R Z6820 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4148,(R Z7819 u108 108),(R u72 Z284 72)⟩,⟨Z1309,Z5437,Z1309,Z1309⟩,⟨(R u45 Z2096 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2997 u126 126),(R Z7144 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z511,Z4442,Z511,Z511⟩,⟨Z1451,(R Z5589 u102 102),Z1451,Z1451⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z6450 u88 88),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3319,(R (R Z7407 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4651,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1594 93),(R Z5802 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6592,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,(R (R Z7476 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,Z7733,(R u65 Z117 65)⟩,⟨Z1128,Z5102,Z1128,Z1128⟩,⟨Z1863,Z6164,Z1863,Z1863⟩,⟨Z2787,Z6850,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z383 72),Z4188,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1350,Z5466,Z1350,Z1350⟩,⟨Z2156,(R (R Z6328 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 Z3035 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z554,Z4486,Z554,Z554⟩,⟨(R u93 Z1486 93),(R Z5620 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z6484 u88 88),Z2329,Z2329⟩,⟨Z3375,(R (R (R (R Z7427 u16 16) u80 80) u88 88) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z921 84),Z4907,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5986,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6630 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R Z7521 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7613 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z971 84),(R Z4970 u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6678,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z178 72),Z4082,(R Z7758 u64 64),(R u72 Z178 72)⟩,⟨Z1171,Z5143,Z1171,Z1171⟩,⟨Z1949,Z6224,Z1949,Z1949⟩,⟨(R u56 Z2847 56),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z466,Z4350,Z466,Z466⟩,⟨Z1386,Z5520,Z1386,Z1386⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7318,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4532,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),Z5697,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6536,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3489,(R (R Z7447 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R (R Z7653 u88 88) u108 108),(R u1 Z42 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5001,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1820,Z6082,Z1820,Z1820⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4120,(R Z7793 u64 64),(R u65 Z233 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5420,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6266 u108 108),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2942,(R (R Z7077 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z498,Z4418,Z498,Z498⟩,⟨(R (R Z1437 u20 20) u60 60),Z5550,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2246,(R Z6424 u108 108),Z2246,Z2246⟩,⟨Z3246,(R Z7378 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4588,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),Z5746,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2500 49),(R Z6568 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3536,(R (R Z7463 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R (R Z7677 u64 64) u88 88),(R u1 Z89 1)⟩,⟨Z1099,Z5042,Z1099,Z1099⟩,⟨Z1836,Z6128,Z1836,Z1836⟩,⟨(R u62 Z2743 62),Z6830,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4155 u102 102),(R (R Z7826 u64 64) u108 108),(R Z298 u102 102)⟩,⟨Z1321,Z5444,Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3021 u60 60),(R Z7162 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z522,Z4450,Z522,Z522⟩,⟨(R u124 Z1455 124),Z5598,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2316 109),(R Z6458 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,(R (R Z7413 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4656,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5842,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6600 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R (R Z7480 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7737,(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z5108,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1869 u108 108),Z6184,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2796 56),(R Z6856 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4318,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1355,(R Z5474 u102 102),Z1355,Z1355⟩,⟨Z2171,(R (R Z6340 u16 16) u80 80),Z2171,Z2171⟩,⟨Z3043,(R Z7227 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R Z561 u79 79),Z4494,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1490 93),Z5642,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6494,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3427,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u84 Z925 84),(R Z4912 u102 102),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5994,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6640 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3675,(R Z7532 u108 108),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3688,(R Z7550 u108 108),(R u1 Z11 1)⟩,⟨Z936,Z4954,Z936,Z936⟩,⟨Z1729,(R Z6004 u108 108),Z1729,Z1729⟩,⟨(R u113 Z2557 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z141,Z4052,Z7742,Z141⟩,⟨(R Z1147 u88 88),(R Z5118 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6194,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2831,(R Z6864 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),Z4329,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,Z5489,Z1360,Z1360⟩,⟨(R Z2185 u108 108),(R Z6354 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3082 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z567,Z4512,Z567,Z567⟩,⟨(R u93 Z1495 93),Z5658,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),(R Z6506 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3454,(R (R Z7436 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7633 u88 88),(R u65 Z30 65)⟩,⟨(R u84 Z1017 84),Z4981,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1785,Z6050,Z1785,Z1785⟩,⟨(R u113 Z2604 113),Z6696,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4088 u102 102),Z7770,(R u84 Z183 84)⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨(R u39 Z1989 39),Z6240,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2859 56),(R (R Z6941 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z477,Z4370,Z477,Z477⟩,⟨Z1407,Z5526,Z1407,Z1407⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7338 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4551,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z5712,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,Z6546,Z2475,Z2475⟩,⟨Z3498,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R Z7661 u88 88),(R u65 Z63 65)⟩,⟨Z1042,Z5007,Z1042,Z1042⟩,⟨Z1825,Z6094,Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z264,Z4135,(R Z7801 u108 108),Z264⟩,⟨(R u93 Z1286 93),Z5426,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2047 56),Z6278,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 Z2965 62),Z7096,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z503,Z4428,Z503,Z503⟩,⟨(R u84 Z1444 84),Z5567,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2255,Z6434,Z2255,Z2255⟩,⟨(R u124 Z3296 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4602 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),Z5769,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6578,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3546,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7688,(R u1 Z100 1)⟩,⟨Z1108,Z5091,Z1108,Z1108⟩,⟨Z1848,(R Z6142 u108 108),Z1848,Z1848⟩,⟨(R u62 Z2754 62),(R Z6841 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u15 Z317 15),Z4167,(R Z7836 u64 64),(R u15 Z317 15)⟩,⟨Z1332,Z5454,Z1332,Z1332⟩,⟨Z2138,(R (R Z6312 u16 16) u80 80),Z2138,Z2138⟩,⟨(R u124 Z3028 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4468,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1468 29),Z5607,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R (R Z6468 u88 88) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R (R Z7419 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4690,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5970 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),Z6610,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,(R (R Z7486 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7572 u88 88),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z4960,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1752,Z6014,Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z6658,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4070,(R Z7749 u108 108),(R (R Z166 u8 8) u20 20)⟩,⟨Z1154,Z5128,Z1154,Z1154⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6868 u64 64) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4334 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5502,Z1369,Z1369⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨(R u124 Z3089 124),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z574,(R Z4518 u102 102),Z574,Z574⟩,⟨(R u93 Z1499 93),Z5667,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6518,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3460,(R (R Z7440 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R Z7643 u88 88),Z35⟩,⟨(R u84 Z1024 84),Z4990,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1812 u103 103),Z6062,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6706 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4099,(R Z7777 u108 108),(R u84 Z187 84)⟩,⟨(R Z1198 u88 88),(R Z5164 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6248 u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2895 49),Z7023,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,Z4382,Z488,Z488⟩,⟨Z1411,Z5535,Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z6410,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7346 u108 108),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4562,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R Z5720 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),Z6554,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3505,(R (R Z7456 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,(R (R Z7668 u88 88) u108 108),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5020,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z6108,Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R Z6805 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4143,Z7808,(R u72 Z275 72)⟩,⟨(R u93 Z1299 93),Z5433,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6286,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2986 124),(R (R Z7117 u64 64) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z508,(R Z4434 u102 102),Z508,Z508⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5580,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2266 u60 60),Z6442,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R (R Z7404 u16 16) u80 80) u108 108),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4619 u102 102),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1583 93),Z5782,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R Z7705 u108 108),(R u1 Z104 1)⟩,⟨Z1118,Z5096,Z1118,Z1118⟩,⟨Z1856,Z6154,Z1856,Z1856⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6847 u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z332 72),Z4172,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1347,Z5459,Z1347,Z1347⟩,⟨Z2150,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2150,Z2150⟩,⟨(R u124 Z3032 124),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z546,Z4476,Z546,Z546⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5612,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2325 109),(R Z6476 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z906 u20 20),Z4707,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5980,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6618,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,(R (R Z7505 u88 88) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R Z7590 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z968 84),Z4967,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1761 u102 102),Z6022,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2586 49),Z6668,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z174 72),Z4078,(R (R Z7753 u64 64) u108 108),(R u72 Z174 72)⟩,⟨Z1165,Z5138,Z1165,Z1165⟩,⟨Z1945,Z6216,Z1945,Z1945⟩,⟨(R u56 Z2843 56),(R Z6882 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z459,Z4346,Z459,Z459⟩,⟨Z1380,(R Z5512 u102 102),Z1380,Z1380⟩,⟨Z2199,Z6378,Z2199,Z2199⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z581,Z4527,Z581,Z581⟩,⟨(R u29 Z1503 29),(R Z5679 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),Z6528,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3465,(R (R Z7444 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z7647 u88 88),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),Z4995,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1817 u103 103),(R Z6074 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6771,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z201 1),Z4104,Z7783,(R u1 Z201 1)⟩,⟨(R u56 Z1205 56),Z5186,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z2032 39),Z6260,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),(R Z7067 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,(R Z4388 u102 102),Z495,Z495⟩,⟨Z1416,(R Z5542 u102 102),Z1416,Z1416⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨Z3242,(R Z7369 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z671,Z4571,Z671,Z671⟩,⟨(R u29 Z1554 29),Z5737,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),Z6562,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3527,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R (R (R Z7672 u64 64) u88 88) u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R Z5028 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z6120,Z1833,Z1833⟩,⟨Z2731,(R Z6821 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z285 72),Z4151,(R (R Z7822 u64 64) u108 108),(R u72 Z285 72)⟩,⟨Z1311,Z5438,Z1311,Z1311⟩,⟨Z2107,(R (R Z6296 u16 16) u80 80),Z2107,Z2107⟩,⟨Z2999,(R Z7153 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z512,Z4446,Z512,Z512⟩,⟨(R u124 Z1452 124),Z5592,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),(R Z6452 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,(R (R Z7409 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z830,Z4652,Z830,Z830⟩,⟨Z1606,(R Z5806 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6594,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,(R (R Z7477 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R Z7734 u108 108),(R u65 Z118 65)⟩,⟨Z1138,Z5104,Z1138,Z1138⟩,⟨(R Z1865 u108 108),Z6178,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6851,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u72 Z386 72),Z4313,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1352,Z5467,Z1352,Z1352⟩,⟨Z2157,(R (R Z6330 u16 16) u80 80),Z2157,Z2157⟩,⟨Z3037,(R (R Z7199 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z558,Z4487,Z558,Z558⟩,⟨(R u93 Z1487 93),(R Z5624 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R Z6486 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3410,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3410,Z3410⟩⟩,⟨⟨(R u84 Z922 84),Z4909,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5988,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6632 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3671,Z7522,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7615 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z972 84),Z4974,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u39 Z1770 39),Z6034,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4083,Z7759,(R u84 (R u72 Z179 72) 84)⟩,⟨Z1172,Z5147,Z1172,Z1172⟩,⟨(R u39 Z1981 39),Z6228,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2850 56),(R (R Z6936 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z471,Z4351,Z471,Z471⟩,⟨Z1394,Z5521,Z1394,Z1394⟩,⟨(R Z2210 u47 47),Z6388,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7320 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z593,Z4533,Z593,Z593⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5701,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6538,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3491,(R (R Z7448 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R Z7654 u88 88),(R u1 Z43 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5002,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1821,Z6086,Z1821,Z1821⟩,⟨(R u84 Z2664 84),(R (R Z6783 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z244,Z4130,(R Z7795 u64 64),Z244⟩,⟨Z1254,Z5421,Z1254,Z1254⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6268 u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2946,(R (R Z7078 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z499,Z4419,Z499,Z499⟩,⟨Z1440,(R Z5552 u102 102),Z1440,Z1440⟩,⟨Z2247,Z6426,Z2247,Z2247⟩,⟨Z3258,(R (R Z7382 u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R Z696 u13 13),(R Z4595 u102 102),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1564 29),(R Z5754 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),Z6570,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3538,(R (R Z7464 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R Z7678 u88 88),(R u1 Z90 1)⟩,⟨Z1101,Z5050,Z1101,Z1101⟩,⟨Z1837,Z6130,Z1837,Z1837⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6831,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z300,(R Z4156 u102 102),(R Z7828 u108 108),Z300⟩,⟨Z1322,(R Z5445 u102 102),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3022 u60 60),(R (R Z7173 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),Z4451,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1456 84),(R Z5599 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2317 109),(R Z6460 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R (R Z7415 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4670,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5846,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6602 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R (R Z7481 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,Z7738,(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z5110,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u108 108),(R Z6186 u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6857,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4319,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1356,(R Z5475 u102 102),Z1356,Z1356⟩,⟨Z2172,(R (R Z6344 u16 16) u80 80),Z2172,Z2172⟩,⟨Z3044,(R (R Z7231 u88 88) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z562,Z4495,Z562,Z562⟩,⟨(R u93 Z1491 93),Z5646,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6496,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3430,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3430,Z3430⟩⟩,⟨⟨Z926,Z4915,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5996,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6642 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3677,(R Z7538 u64 64),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32602 ok32602)
