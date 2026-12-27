import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s35659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 13288276038) (lf 57349)) (node (lf 1035923583015338118) (lf 1135030264486920288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 1008905279020564532) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 1153003977105915912) (lf 7986798631) (lf 7986798631))) (node (node (lf 1122313) (lf 3383707) (lf 1098986069003272260) (lf 1122313)) (node (lf 16308936883) (lf 7822320290746845429784) (lf 16308936883) (lf 16308936883)) (node (lf 5436432399) (lf 963886874261880908) (lf 5436432399) (lf 5436432399)) (node (lf 7986913395) (lf 134149814779916) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 1008892084880695324) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 9371810766343270563868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106587207) (lf 10403102742) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753999036600) (lf 738672808166719510) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091061) (lf 8265096202707324796972) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1130531062167699512) (lf 8389369885) (lf 8389369885)) (node (lf 3195157) (lf 7305793448880598712356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3359063) (lf 2097240) (lf 1204363)) (node (lf 7181017131) (lf 8264843990133075312664) (lf 7181017131) (lf 7181017131)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 101164197019656) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 819738699561877528) (lf 8707908146763358076998) (lf 11476787339)) (node (lf 93091568025196665124454420) (lf 9371909843336049639448) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 663625) (lf 9372081019704308629600) (lf 663625) (lf 663625)) (node (lf 13724936101521842143284) (lf 107761669537806) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117108525670533) (lf 864785690951942188) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 8265105201110486532124) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 882795697320525860) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664527069) (lf 7674674279463350894614) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 963877535526600768) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 1130538759554515012) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 1153051257985663012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 8560172056890246201400) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 7084333434206809341976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 110514274869385) (lf 9298059838636526469184) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 7305793433487435923464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049477) (lf 1008895936929988632) (lf 1153051260938453072) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 6715398554930970476572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 1130512367516958732) (lf 14295916691) (lf 14295916691)) (node (lf 65427854778423) (lf 675621313871790100) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118207768879251) (lf 819750800632234030) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 7084360466799689891884) (lf 1548467) (lf 1548467)) (node (lf 12691760790363645214744) (lf 1130534359494672422) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445881521099197104318) (lf 1044917583902081046) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6510092317) (lf 1008916274136809539) (lf 6510092317) (lf 6510092317)) (node (lf 140750441906360) (lf 9298059828740921819182) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892515) (lf 127553751547992) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 8560118003799113007142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 8707908139066776682552) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 9371756720948718764056) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5167996939) (lf 9372081002112122585152) (lf 5167996939) (lf 5167996939)) (node (lf 140203773452463) (lf 140746615881736) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13959790728) (lf 864776894657355804) (lf 13959790728) (lf 13959790728)) (node (lf 93696104730988573316399126) (lf 9297969746852769595420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632900) (lf 1071941932995690510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310192311) (lf 882786896731209748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1677910025) (lf 954862082686738484) (lf 1677910025) (lf 1677910025)) (node (lf 4362575925) (lf 7896071249239915102252) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 15838699628) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 108862657576996) (lf 3293443) (lf 3293443))) (node (node (lf 125905692565637) (lf 963886874261880899) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 8264961099116549947444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 140754334679156) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 114361557975096) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 135253218738246) (lf 548871)) (node (lf 2617548809) (lf 1144052854756982908) (lf 2617548809) (lf 2617548809)) (node (lf 1035937878814244998) (lf 9298113875234985246772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 738665111585325064) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490004103) (lf 3506559) (lf 1153049061109858372) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 9371846792941266337816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5033746447) (lf 1135024762163740748) (lf 5033746447) (lf 5033746447)) (node (lf 16443662515) (lf 1153035863212032012) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 1134996726765027356) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 8265042150715703230492) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106488855) (lf 1130511268676403222) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 1153011674626949142) (lf 2072827) (lf 2072827))) (node (node (lf 828746454143238280) (lf 1144014369366499382) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 9298122878036193493036) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 140754334187576) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 891802892078989348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3490135) (lf 17181769832) (lf 1597587)) (node (lf 11611234443) (lf 6641602569237720039448) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 9371846809433940754486) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 900809545872900120) (lf 8781713137456840015942) (lf 1155085)) (node (lf 99517816152213) (lf 6420241642551826022428) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 1130504670667014152) (lf 6510223437) (lf 6510223437)) (node (lf 139104664576181) (lf 129751902421006) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822122132367603810436) (lf 107213927055404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 9371954881531346681884) (lf 12416622745) (lf 12416622745)) (node (lf 1108003719927611542) (lf 11141079078) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513899808129212) (lf 8781478923887937257494) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873420) (lf 1008913531800387648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 8264961095818015064110) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652176) (lf 138001997561926) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375405) (lf 107763280150566) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 7674737348549831868472) (lf 10000375941)) (node (lf 130303739076749) (lf 7895990173451506008088) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 1008911876090331200) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233580) (lf 8707745983091911983112) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 385039) (lf 1134990677303123992) (lf 1071984262045827160) (lf 385039)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 747682759824424974) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798732086115580952630) (lf 91269397528596) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782145171) (lf 1008913530592428078) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 7896017206044386557996) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 16845832248) (lf 761931) (lf 761931)) (node (lf 141304359002305) (lf 8781695096670051434518) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 319523) (lf 116553870311491) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1008901980485681198) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 138004682096728) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 1153030367398641702) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3277175) (lf 7674737355146901635140) (lf 4765048839)) (node (lf 131403384938639) (lf 7896026202248525037592) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 1135017065582264392) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654017663150) (lf 1153051256106614792) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10109185075051545919507) (lf 900809546141335580) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 105015777091735) (lf 819740899189112860) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726246480931749908) (lf 747682760227078164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896633) (lf 8560181044298291658772) (lf 16577896633) (lf 16577896633))) (node (node (lf 48929945346057) (lf 1008913530995081268) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 900814488574951468) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 16375832692) (lf 1663131) (lf 1663131)) (node (lf 3416479) (lf 129753378816036) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682161262724) (lf 1008922877850550356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276696404162) (lf 864790089602433076) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 6051198663690790535176) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 130854232637496) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 129756331606096) (lf 1138821)) (node (lf 7046750217) (lf 6420169582758764707864) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453701) (lf 9298167918430513791028) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 1153011673687425032) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 878287699444989976) (lf 8560226107782356140102) (lf 110511187370117)) (node (lf 64324987412517) (lf 1134990677303197720) (lf 64324987412517) (lf 64324987412517)) (node (lf 1504246260973486094) (lf 1144052852273938508) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 2007157) (lf 8781325797102559870990) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 1144000075715338268) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543157) (lf 963856087936237596) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419557713788998) (lf 85222218203158) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 101165136543766) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640520) (lf 105564055633984) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523358271) (lf 9372080991117006307372) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1130517868833275972) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 1044925280483475492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3342681) (lf 17181802604) (lf 1409359877)) (node (lf 15771984011) (lf 774702703892070424) (lf 15771984011) (lf 15771984011)) (node (lf 57730333810761) (lf 8265105215404137693238) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 7231952413996934955016) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 107212584878104) (lf 1062963868517204048) (lf 42334217805837)) (node (lf 101716973625493) (lf 7379472334386467536924) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 137997836812296) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 8560117990604973473806) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309060) (lf 1008900880973979692) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 48934106603545) (lf 1130511269750145062) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884832141374) (lf 891795195497594902) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 237593) (lf 1135014321366990912) (lf 237593) (lf 237593)) (node (lf 1441187619047702584) (lf 7822284274044454305838) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1071965573368102982) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 127554489745446) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 936849883469054008) (lf 13221666949)) (node (lf 1062952877763674252) (lf 6715425574329711493144) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044949476249747652) (lf 8265096213702441074752) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 9597722761) (lf 774708756574732316) (lf 1099008059235991640) (lf 9597722761)) (node (lf 65424767508519) (lf 9371729701549977747484) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972369429) (lf 882783600545136654) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783975) (lf 127553281785876) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870386017198226) (lf 819754099167117364) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 16845946950) (lf 1810643) (lf 1810643)) (node (lf 17249050849) (lf 91270471270436) (lf 17249050849) (lf 17249050849))) (node (node (lf 1400995) (lf 123151745384515) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 8265096203806836424750) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1130537662458789992) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 8707908129171172032550) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 1153030369411907652) (lf 13355786375)) (node (lf 1071952929991475342) (lf 7379562404179991855128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 9298113886230101524552) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944145) (lf 1153011673955860492) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161207443) (lf 85767007789084) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 9297978754052024352796) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 1130511268542185492) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985321) (lf 1044916484390453268) (lf 17248985321) (lf 17248985321))) (node (node (lf 5972893717) (lf 864791194952532022) (lf 5972893717) (lf 5972893717)) (node (lf 8389107757) (lf 9298059827641410191404) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 2097307) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 17181212708) (lf 3547567) (lf 3547567))) (node (node (lf 3154436103) (lf 1144030866671910996) (lf 3154436103) (lf 3154436103)) (node (lf 1026937276495052932) (lf 9298023803242437673012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 8559955857719852957704) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 108864805060676) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 15570108504) (lf 1138823)) (node (lf 7046897673) (lf 7379400274593406222360) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852103) (lf 864791189114060854) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 747672310840082440) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 878297595049787416) (lf 1044943972181147718) (lf 1006739467)) (node (lf 64324987297813) (lf 9298113859841822457880) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 9371954912317672259668) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 8560027918612425900046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 819749701120606252) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 7896161312436369653788) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 1071941933532561430) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050138345532) (lf 129752439291926) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269899) (lf 954868679756505152) (lf 1269899) (lf 1269899)) (node (lf 516143) (lf 7896017207143898185774) (lf 516143) (lf 516143)) (node (lf 6510288977) (lf 1044942876092203076) (lf 6510288977) (lf 6510288977)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 17181884534) (lf 4630618117)) (node (lf 59926403915789) (lf 9297933715856727310360) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 900825483691229248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8389501005) (lf 8560117987306438590472) (lf 8389501005) (lf 8389501005))) (node (node (lf 95118293049483) (lf 963859940656201752) (lf 8781695128555888640080) (lf 95118293049483)) (node (lf 134702859460757) (lf 8264916049926136627228) (lf 134702859460757) (lf 134702859460757)) (node (lf 7718232147) (lf 10403020812) (lf 7718232147) (lf 7718232147)) (node (lf 139104664330421) (lf 8781695092272004923406) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 1144008874291871788) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 7895990184446622285868) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 91269867700262) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358887615) (lf 936831191771381782) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 794649) (lf 954873077803057187) (lf 794649) (lf 794649)) (node (lf 1153027620231151800) (lf 9371810776238875213870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 1044949473161969744) (lf 1876131) (lf 1876131)) (node (lf 3440943) (lf 135251071254566) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1044936275599753272) (lf 1006706695)) (node (lf 25841409253391) (lf 7822230218754297856024) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249731208) (lf 9298122889031309770816) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 8560226073697495678984) (lf 8523735087) (lf 8523735087))) (node (node (lf 9530605704) (lf 878297595318222876) (lf 1153052362060709992) (lf 9530605704)) (node (lf 93696104730989123407855654) (lf 810733699934355484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327403610181) (lf 1130517865209397262) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 8560117993903508357140) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 900818892459933748) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 9297978762848117375020) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 2056280) (lf 1827027) (lf 1827027)) (node (lf 1157564759124213952) (lf 8707610890496253411364) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 3020201989) (lf 138551552344140) (lf 3020201989) (lf 3020201989)) (node (lf 46734412128261) (lf 9371909855430677545006) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 1153052357631524902) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 8781587035567761784900) (lf 11208417415)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 9371909869724328706120) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 202317522370640) (lf 108861046964236) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 29139004497941) (lf 954870333855924252) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 7822284264148849655836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1130533258775068692) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753999134952) (lf 9003074038853966594068) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3825410057) (lf 100060658950198) (lf 3825410057) (lf 3825410057)) (node (lf 12953559197) (lf 1008900880974053420) (lf 12953559197) (lf 12953559197)) (node (lf 8389369941) (lf 1130511270958104632) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 8707691955289546227748) (lf 3260681) (lf 3260681))) (node (node (lf 100617059360903) (lf 1144031961552699459) (lf 100617059360903) (lf 100617059360903)) (node (lf 6912925767) (lf 8265042163909842763828) (lf 6912925767) (lf 6912925767)) (node (lf 7986864231) (lf 82472499068936) (lf 7986864231) (lf 7986864231)) (node (lf 3260743) (lf 129755526299716) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 127556637229126) (lf 155653)) (node (lf 1035927981061849222) (lf 1144037461594194016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 1135006070465986612) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663))) (node (node (lf 4899151881) (lf 3408255) (lf 140750642413636) (lf 4899151881)) (node (lf 12282388627) (lf 7896107267041817853976) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 1008922871206674508) (lf 7449747527) (lf 7449747527)) (node (lf 7852679251) (lf 8560117989505461846028) (lf 7852679251) (lf 7852679251))) (node (node (lf 83417800140907063963435012) (lf 1008895937198424092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 900805692481929244) (lf 1515577) (lf 1515577)) (node (lf 65426915254355) (lf 16845553686) (lf 65426915254355) (lf 65426915254355)) (node (lf 140753864818872) (lf 8707601875600417259542) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 101715094462613) (lf 1135007172595253302) (lf 101715094462613) (lf 101715094462613)) (node (lf 12684992669) (lf 9298113870836938735660) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 1130534360702631992) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 882795692824231972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3408215) (lf 129757942218856) (lf 1335435)) (node (lf 3154468875) (lf 9297861658262689251352) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 900819986133090358) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 864780748853870616) (lf 8781695123058330501190) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 9298167903037351002136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 794705) (lf 1130494775062216712) (lf 794705) (lf 794705)) (node (lf 16980549875) (lf 108861181181966) (lf 16980549875) (lf 16980549875))) (node (node (lf 117110136348821) (lf 878307491996762156) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 9298122869240100470812) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 891802896575283236) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345131228) (lf 828744800714293270) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 846763051944411276) (lf 1008911876090232867) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 7379517380278345973806) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 1130517868967493702) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 1153052357497307172) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 8707746009480191049784) (lf 10000343173)) (node (lf 130303739125925) (lf 7379481339386699038744) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 9371846814931498893376) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590573) (lf 7674728314962298044424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 1008889885857701912) (lf 1153052360450097232) (lf 774704907278172292)) (node (lf 9002839869819446395028) (lf 7084333436405832597532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 1130531059214909452) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390070) (lf 1153003977911222292) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 100615582834823) (lf 864786796906020910) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 7379508371979579588652) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438467608) (lf 140754334040102) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9408965512754617893054) (lf 1062931982679998486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092313) (lf 1008916280780783688) (lf 6510092313) (lf 6510092313)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 138004279394392) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 8707691956389057855526) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3309941) (lf 1153049060304551992) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 7084369463003828371480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772246155) (lf 954873077803089992) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663206) (lf 8707908112678497615880) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1204243) (lf 864780749122306076) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 9371756723147742019612) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 1130534357884059662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372058511608756486326) (lf 8560172037099036901396) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825410071) (lf 963869287243235380) (lf 3825410071) (lf 3825410071)) (node (lf 4362575917) (lf 8265006130714777223212) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 16846258284) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 114360215797796) (lf 3318163) (lf 3318163))) (node (node (lf 810742502000967812) (lf 963886881576763476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 9297978767246163886132) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 140754334695542) (lf 15638241477) (lf 15638241477)) (node (lf 3408193) (lf 12348751928) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3539277) (lf 17181491270) (lf 548883)) (node (lf 7046750245) (lf 1144052852273938499) (lf 7046750245) (lf 7046750245)) (node (lf 8486466154191170060422) (lf 9371900851529957670964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 8560027915313891016712) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370119) (lf 3539327) (lf 8781713136357328388164) (lf 110511187370119)) (node (lf 1482805) (lf 954846689524023320) (lf 1482805) (lf 1482805)) (node (lf 7449698319) (lf 1144031961552699468) (lf 7449698319) (lf 7449698319)) (node (lf 16577880275) (lf 1062926485121859596) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235091) (lf 1134992876326379548) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543159) (lf 9298059818845317169180) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254295) (lf 891797948437413910) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089211) (lf 91269531746326) (lf 2089211) (lf 2089211))) (node (node (lf 84122707067016) (lf 900825489529700416) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592311) (lf 9371909854331165917228) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 891820488761327684) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 8707755005684329529380) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 130857722298476) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 6715389545532692463640) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 1008906378532192310) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 129751499767816) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217674763) (lf 900827138058944536) (lf 1153051260267364422) (lf 42334217674763)) (node (lf 134702322573461) (lf 6641602571436743295004) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 1130511267736879112) (lf 6510223433) (lf 6510223433)) (node (lf 16980549861) (lf 130851414065166) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957885309074) (lf 954857689941966892) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 9372080982320913285148) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553853078) (lf 16845684774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9335178535360133824700) (lf 8560172038198548529174) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414155484147122316) (lf 1135012667535654947) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1144019871287656622) (lf 9297978763947629002798) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 942181) (lf 1044943975603830854) (lf 942181) (lf 942181)) (node (lf 3391789) (lf 108862791794726) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 8560181064089500958776) (lf 11074117765)) (node (lf 846771849111306380) (lf 8264925054926368129048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455598217) (lf 1135012667535753280) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554371817644) (lf 1153029265873731592) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 1108013059601662040) (lf 11745222795)) (node (lf 31339772796967) (lf 7895990175650529263644) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1130494775464869902) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 101165002326036) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782145159) (lf 1135002774548742190) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 8264952087519248678956) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 13154607172) (lf 680011) (lf 680011)) (node (lf 17249067233) (lf 9076843001849941131286) (lf 17249067233) (lf 17249067233))) (node (node (lf 352291) (lf 116561319460940) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 1135002771931103278) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 138005219033176) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 1044926379995103270) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 891820484265033796) (lf 9597689991)) (node (lf 131404458745999) (lf 8264961083723387158552) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710733) (lf 1144024264971223112) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654017630382) (lf 1153052355618258952) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10134659219) (lf 900805692213452828) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 7822239228152575868956) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400518164) (lf 10403086356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249001705) (lf 8707754996888236507156) (lf 17249001705) (lf 17249001705))) (node (node (lf 48932092846103) (lf 1135006073083625524) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074909) (lf 7822320301741961707564) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 16846323828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3449251) (lf 130852890460196) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 1135023662652096579) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954873085387358340) (lf 7822284277342989189172) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 6124985639985762959368) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 134152767569976) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 130855843250256) (lf 1204357)) (node (lf 3825508361) (lf 6641530511643681980440) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964805) (lf 9371954894725486215220) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 91268592222216) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490135177) (lf 774708756306296856) (lf 8707800060372300988486) (lf 13490135177)) (node (lf 31339638464533) (lf 1143997876692156440) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504262754050588686) (lf 9298122900026426048596) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 68727329415253) (lf 90169483231246) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 86321931657349) (lf 1144021518205829148) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 1008892084881031196) (lf 35737953542169) (lf 35737953542169)) (node (lf 12617969311018801217558) (lf 137998776336406) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 14020088513050675347548) (lf 108861718052886) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101165338624136) (lf 105558217089088) (lf 101165338624136) (lf 101165338624136)) (node (lf 4228309039) (lf 7084360467899201519662) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 107762542116932) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 1062939679261392932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 134156391448686) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 7822194189957278826520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 9371909859828724056118) (lf 48933703852041) (lf 48933703852041)) (node (lf 8389501035) (lf 7305739390291907379208) (lf 8389501035) (lf 8389501035))) (node (node (lf 9887797112474035109892) (lf 954852741401444376) (lf 1071971067906162768) (lf 9887797112474035109892)) (node (lf 134702591025317) (lf 774704902915325980) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1130531058946473992) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 891790797451083790) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 7379481350381815316524) (lf 499755) (lf 499755)) (node (lf 53332287348809) (lf 891803996086911014) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884832075838) (lf 8560181045397803286550) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 532509) (lf 1144019869408149568) (lf 532509) (lf 532509)) (node (lf 141300197744825) (lf 7896071250339426730030) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 1130534361642156102) (lf 1925349) (lf 1925349)) (node (lf 3522861) (lf 129753513033766) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 8560226100085774745656) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 7084360455804573614104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 9298113881832055013440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 909419) (lf 8707754990291166740488) (lf 909419) (lf 909419))) (node (node (lf 14026924173) (lf 774704902311346204) (lf 140753326932056) (lf 14026924173)) (node (lf 65424767508503) (lf 6715425576528734748700) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 1130511268139532302) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783959) (lf 129752305074196) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026202252887867526) (lf 864790095440904244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466523) (lf 7379517379178834346028) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 13959913552) (lf 1810635) (lf 1810635)) (node (lf 17249050817) (lf 6789149506826970382372) (lf 17249050817) (lf 17249050817))) (node (node (lf 1466531) (lf 123158389325900) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9298113871936450363438) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130538761970434152) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 1153049059096592422) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 936856480538820676) (lf 10134610055)) (node (lf 1071961176664260750) (lf 864774696439644184) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 9371900862525073948744) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726417) (lf 91268860657676) (lf 7315726417) (lf 7315726417))) (node (node (lf 7748434236364146507923) (lf 107212853313564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 9371765730346996776988) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364932) (lf 891797948303196180) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985273) (lf 1062930883168370708) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759285257) (lf 864791188510081078) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107741) (lf 9371846803936382615596) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 2097403) (lf 8389402717) (lf 8389402717)) (node (lf 3383707) (lf 7231952429390097743908) (lf 3383707) (lf 3383707))) (node (node (lf 6912598055) (lf 1008923970718318659) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 900818886621462580) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 9002677715489687502856) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 114362363281476) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 15838576728) (lf 1204359)) (node (lf 1400875) (lf 702645109854011416) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 7822284278442500816950) (lf 57729796874311) (lf 57729796874311)) (node (lf 860233) (lf 8560036922513145774088) (lf 860233) (lf 860233))) (node (node (lf 9597722763) (lf 810737553325326360) (lf 1062958370959065158) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 9371900836136794882072) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 9372081013107238862932) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798484) (lf 8781388847497343172622) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108257235077) (lf 819749694678155308) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 8265096193911231774748) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164759) (lf 1130538756467507222) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 130851950936086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 954870336271843392) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8264952088618760306734) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 1130531062973005892) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522847) (lf 1153049058962374692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 7305793459875714990136) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 9371720692151699734552) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527527676485877768) (lf 7822320312737077985344) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389500973) (lf 8707691939896383438856) (lf 8389500973) (lf 8389500973))) (node (node (lf 10537246853) (lf 963853888912908312) (lf 1153049061915164752) (lf 10537246853)) (node (lf 134702322458773) (lf 9297933718055750565916) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151123) (lf 16845471756) (lf 5839151123) (lf 5839151123)) (node (lf 9298262528114529304756) (lf 1153049057485979662) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838921751) (lf 1144008871808360492) (lf 5838921751) (lf 5838921751)) (node (lf 1007659) (lf 8264925065921484406828) (lf 1007659) (lf 1007659)) (node (lf 53332287332377) (lf 137999850078246) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106334) (lf 8781587010278994346006) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 794689) (lf 963880282359513160) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 900815588086579246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1130531063778312272) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 17181229094) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 1062950674377670712) (lf 1543577607)) (node (lf 61026049777679) (lf 7896017195049270280216) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 9371909865326282195008) (lf 1663051) (lf 1663051)) (node (lf 909359) (lf 1044909887320686600) (lf 909359) (lf 909359))) (node (node (lf 114358739894408) (lf 810737553593761820) (lf 1153052362329145452) (lf 114358739894408)) (node (lf 93696104730989123407855638) (lf 7822230220953321111580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 85221681332238) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 8707691946493453205524) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910037) (lf 98966985867316) (lf 1677910037) (lf 1677910037)) (node (lf 2056347) (lf 7379562415175108132908) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 15570526312) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1153012775078117412) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 139648916504652) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 9298167915131978907694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 1130537662861443182) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 1153055656166457382) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 1153035866970128452) (lf 13355901063)) (node (lf 3691421747) (lf 9298023787849274884120) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 9298167929425630068808) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 202317522337872) (lf 114358605185036) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 46731190542357) (lf 963859940924637212) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7896071240443822080028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1130534358286712852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153056760913526968) (lf 1153052356423565332) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 5972893705) (lf 954863182198366262) (lf 5972893705) (lf 5972893705)) (node (lf 16980123837) (lf 1135001672419475500) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 1130512370469748792) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 8781478931584518651940) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 1144031966183538774) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839052807) (lf 9371846808334429126708) (lf 5839052807) (lf 5839052807)) (node (lf 7449927751) (lf 6789077433839769534472) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 130855037943876) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 129755660517446) (lf 548869)) (node (lf 8486322024707295297670) (lf 1144037459110920259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 7896161325630509187124) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143286557491204) (lf 3441023) (lf 8707908145663846449220) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 8265042148516679974936) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 1135023662652096588) (lf 5436399631) (lf 5436399631)) (node (lf 7986896979) (lf 882782498684698636) (lf 7986896979) (lf 7986896979))) (node (node (lf 83418980840614172431630340) (lf 1008892084880957468) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 7822320292945868685340) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106587159) (lf 882790749182656534) (lf 48934106587159) (lf 48934106587159)) (node (lf 1024123) (lf 8781388851895389683734) (lf 1024123) (lf 1024123))) (node (node (lf 101715094462601) (lf 1135007169977540662) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 9371900847131911159852) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 1130537659237564472) (lf 16980386013) (lf 16980386013)) (node (lf 3326229) (lf 8707745998485074772004) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3424599) (lf 130857453863016) (lf 1597579)) (node (lf 7181033515) (lf 9371648634557661675544) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 7896107283534492270646) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 108860778528776) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 864774695835664408) (lf 9076843028238220197958) (lf 13624500363)) (node (lf 101716973740197) (lf 9371954879332323426328) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 10402988040) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662549) (lf 9530179598) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283269) (lf 94568939356204) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703129) (lf 9371909845535072895004) (lf 106115288703129) (lf 106115288703129)) (node (lf 999917328870719638) (lf 1130512369127571492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345131196) (lf 8560117995003019984918) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990878240020267148) (lf 1008911880586788928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 819750794793762862) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 108862053744710) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 1153055656032239652) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 8781532985775163473976) (lf 11074084997)) (node (lf 130303739125901) (lf 783709903146827800) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 954868679756578880) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554371817700) (lf 882780299661443080) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1153055658985029712) (lf 1171471)) (node (lf 9002857884217955877012) (lf 7379481341585722294300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 698140415144149006) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386258998) (lf 90169885884436) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118207768879239) (lf 1008901984982138926) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548443) (lf 810742496027377708) (lf 1548443) (lf 1548443)) (node (lf 12691792317210304249880) (lf 12349300792) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067261) (lf 1071939182068957206) (lf 17249067261) (lf 17249067261))) (node (node (lf 1297089473536032792) (lf 1144024264971190339) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 581699) (lf 954858784151928878) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 129750627352664) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 8781478932684030279718) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3342709) (lf 9003074058645175894072) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 7379517368183718068248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128656485138570) (lf 963880277192048712) (lf 128656485138570) (lf 128656485138570)) (node (lf 1144045712696983726) (lf 1153049057083326472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 864776894858919964) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 7084369465202851627036) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 1107970730014720014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001717) (lf 8707745989688981749780) (lf 17249001717) (lf 17249001717))) (node (node (lf 5972893719) (lf 1008905283517022260) (lf 5972893719) (lf 5972893719)) (node (lf 4362575901) (lf 9298023798844391161900) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 15973179502) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 11006574628) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682631049378) (lf 1008922875703066708) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 9371765743541136310324) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 78074452492296) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 127555697705016) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 13959364688) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 1144052856904466556) (lf 3825524745) (lf 3825524745)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268778629) (lf 734172511369134104) (lf 1153051260133146692) (lf 10268778629)) (node (lf 31339638579237) (lf 963853888912982040) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449665551) (lf 1135030259721961548) (lf 7449665551) (lf 7449665551)) (node (lf 16577880243) (lf 8781713105571002810380) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 1135014318951071772) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558553) (lf 9371846795140289593372) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003847) (lf 1130512368188047382) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056435) (lf 8781397859094644441110) (lf 2056435) (lf 2056435))) (node (node (lf 101165338640532) (lf 900825483422752832) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592303) (lf 9298167914032467279916) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 891820486613844036) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 9076689887159191650340) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3211609) (lf 134156257230956) (lf 1089541)) (node (lf 11745452171) (lf 7084324427007554584600) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 1135007169977614390) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 134149546344456) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143932933) (lf 89620398833688) (lf 1153055658313941062) (lf 42333143932933)) (node (lf 103916265447589) (lf 6715389547731715719196) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 1130512367248523272) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 17181032462) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230218758660702340) (lf 954857684640227372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 6641611587432091074604) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287348821) (lf 1130504672680280102) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 1153029266813255702) (lf 2089087) (lf 2089087))) (node (node (lf 188431) (lf 1135012670153392192) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1130531063107223622) (lf 942183) (lf 942183)) (node (lf 3440941) (lf 114360350015526) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 8707755016679445807160) (lf 13221601413)) (node (lf 1062952877763674276) (lf 9297942723055982067736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 1144019866924712000) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 7674737322161552801800) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222791) (lf 1144003925751349272) (lf 140753058463832) (lf 11745222791)) (node (lf 65424767508531) (lf 8264925057125391384604) (lf 65424767508531) (lf 65424767508531)) (node (lf 48933972369477) (lf 10403037198) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880279) (lf 114359142055956) (lf 16577880279) (lf 16577880279))) (node (node (lf 819738705199775878) (lf 1144009973803499566) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564827) (lf 9297969755648862617644) (lf 1564827) (lf 1564827)) (node (lf 1558312547454173258) (lf 16845930564) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 17249067201) (lf 1153051257046138902) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351843) (lf 117653516156995) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1144009971320061998) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 17180876888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 1062940778773020710) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 8560181070686570725444) (lf 10134560903)) (node (lf 855780147877691534) (lf 9297978751853001097240) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162629) (lf 7896161336625625464904) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976937) (lf 81373255860236) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 7896026204447548293148) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 16845537300) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001657) (lf 936830092259754004) (lf 17249001657) (lf 17249001657))) (node (node (lf 1677893641) (lf 1135006070465912884) (lf 1677893641) (lf 1677893641)) (node (lf 8389107765) (lf 7896107278036934131756) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 16510050422) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 7896071253637961613364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 81372987424776) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 135252279214136) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 134154378182736) (lf 1335429)) (node (lf 7046897701) (lf 6715317487938654404632) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 774702703288090648) (lf 8781587036667273412678) (lf 900803497552822404)) (node (lf 64325255864357) (lf 7896161310237346398232) (lf 64325255864357) (lf 64325255864357)) (node (lf 1504262753647902734) (lf 9371909876321398472788) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 68727329415221) (lf 7305649321597894688782) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 1134992876326453276) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419557713788950) (lf 1044920335768289302) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020088513050675347516) (lf 10067050518) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286299) (lf 107215269232704) (lf 1286299) (lf 1286299)) (node (lf 516151) (lf 7379508373079091216430) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 107760394633284) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 1107975676206186532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 17181818990) (lf 1409392645)) (node (lf 1417261) (lf 7895981166252251250712) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 7674674271766769500168) (lf 7315742797) (lf 7315742797))) (node (node (lf 10537246859) (lf 954846689523949592) (lf 1098992666073038928) (lf 10537246859)) (node (lf 134702591025301) (lf 7822194192156302082076) (lf 134702591025301) (lf 134702591025301)) (node (lf 7718215763) (lf 1130534357481406472) (lf 7718215763) (lf 7718215763)) (node (lf 16443416757) (lf 936826793724870670) (lf 16443416757) (lf 16443416757))) (node (node (lf 3691192343) (lf 1135001675037114412) (lf 3691192343) (lf 3691192343)) (node (lf 516147) (lf 783720898263105580) (lf 516147) (lf 516147)) (node (lf 53332287348761) (lf 1130512369261789222) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529086) (lf 9076689879462610255894) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 794653) (lf 1144019866924638272) (lf 794653) (lf 794653)) (node (lf 141300197728441) (lf 8265006131814288850990) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 1107994370387132486) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 130853024677926) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 8707800052675719594040) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 7379508360984463310872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044945627757707400) (lf 9371900858127027437632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 909415) (lf 1153030365385375752) (lf 909415) (lf 909415))) (node (node (lf 14026924169) (lf 783715955829489692) (lf 8781713156148537688168) (lf 14026924169)) (node (lf 65424633159703) (lf 7084360458003596869660) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 891797947900542990) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 134150351650836) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870386017198214) (lf 864790088998453300) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2056371) (lf 819749695282135084) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 16846028880) (lf 2056413) (lf 2056413)) (node (lf 141304224555201) (lf 747687704002871332) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1351717) (lf 138549404860492) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9371900848231422787630) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 140754334580840) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 9003074048749571244070) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 8560226106682844512324) (lf 11208351879)) (node (lf 1071961176664227982) (lf 7822284261949826400280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947140) (lf 8265105225299742343240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1657385143260479568) (lf 101164465455116) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1220629) (lf 954852741669879836) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 7379562406379015110684) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 1130512368053829652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443580601) (lf 1071938082557329428) (lf 16443580601) (lf 16443580601))) (node (node (lf 48929945329673) (lf 878307492667850806) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559221) (lf 954857684640301100) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 882806692436803640) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 828752497295687716) (lf 3178761) (lf 3178761))) (node (node (lf 3691307015) (lf 1008923977362178134) (lf 3691307015) (lf 3691307015)) (node (lf 5839069255) (lf 7822320306140008218676) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 1153002877594271752) (lf 7449944167) (lf 7449944167)) (node (lf 3162439) (lf 13154058308) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 15972810840) (lf 1335431)) (node (lf 3154485291) (lf 7822122132363240767512) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 7896071254737473241142) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 8707610875103090622472) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 810731500307120152) (lf 1071965570348023878) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 8265105198911463276568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663629) (lf 9298167937122211463254) (lf 663629) (lf 663629)) (node (lf 13724936101522781667380) (lf 1153011674090078222) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117110136316053) (lf 864785690750451747) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 9298113862040845713436) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 11007123492) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 135249997512726) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946329101) (lf 963875884313002048) (lf 1946329101) (lf 1946329101)) (node (lf 1040447) (lf 9297969756748374245422) (lf 1040447) (lf 1040447)) (node (lf 141302345490641) (lf 1130533261996294212) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 8781713118765142343716) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 7674728341350577111096) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 6641611576436974796824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614661) (lf 7896107289032050409536) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 8781478916191355863048) (lf 7315497005) (lf 7315497005))) (node (node (lf 11610988677) (lf 963877532842246168) (lf 8781713142954398154832) (lf 11610988677)) (node (lf 6936804533563976614036) (lf 9371720694350722990108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 882790748511567884) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8781713106670514438158) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 1144021519279570988) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104751533025017898) (lf 9297942734051098345516) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 48933972287513) (lf 1130531060959739942) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099734106302) (lf 9076734915458884042774) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4362313753) (lf 963880284506996808) (lf 4362313753) (lf 4362313753)) (node (lf 140750441922748) (lf 7822320302841473335342) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 1062963869524000848) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 7674674288259443916838) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1071957873766629432) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 8264952076524132401176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 630859) (lf 9298167925027583557696) (lf 630859) (lf 630859)) (node (lf 8523735087) (lf 1062924286098604040) (lf 8523735087) (lf 8523735087))) (node (node (lf 13959807116) (lf 819744752848519196) (lf 1153055660864077932) (lf 13959807116)) (node (lf 93696104703966975552176150) (lf 7896017197248293535772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610133) (lf 1044920335231418382) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805995245751) (lf 7305793440084505690132) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 13745439023113) (lf 98961147322420) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 864785691555921964) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 16846225512) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 101166076067876) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499013) (lf 139646433067075) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9371954891426951331886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1130538762373087342) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 107764488110136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 1044942872669519940) (lf 13356032135)) (node (lf 12282405043) (lf 9371810764144247308312) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 9371954905720602493000) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317388120144) (lf 9395961868) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 29138736029701) (lf 963856087936163868) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076626847213796245654) (lf 8265006121918684200988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 738675561106538518) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753999134904) (lf 90170020102166) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 5973155865) (lf 1008906383028650038) (lf 5973155865) (lf 5973155865)) (node (lf 12685058221) (lf 1144008871808434220) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 101165472350264) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 9002839860469435924516) (lf 3195149) (lf 3195149))) (node (node (lf 819750800901554310) (lf 1135030262339436640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 954862082686812212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 7674521149379438624776) (lf 7449927719) (lf 7449927719)) (node (lf 3375433) (lf 17181474884) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 130855172161606) (lf 155655)) (node (lf 3825524773) (lf 1144037463741677664) (lf 3825524773) (lf 3825524773)) (node (lf 963880284776317062) (lf 8265096207105371308084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778631) (lf 3473791) (lf 9076843027138708570180) (lf 10268778631)) (node (lf 16308920467) (lf 9298059816646293913624) (lf 16308920467) (lf 16308920467)) (node (lf 7449747471) (lf 1144030862041055308) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 936825694213242892) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 1008913529384468508) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655861) (lf 7896107269240841109532) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 882787998591647766) (lf 65426915254343) (lf 65426915254343)) (node (lf 1040507) (lf 9076536757075279380502) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 1144014371850010678) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 8265105209906579554348) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 1130538758749208632) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 1153029267752779812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3473751) (lf 134155988795496) (lf 1335443)) (node (lf 11745468587) (lf 6420241640352802766872) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 8265042165009354391606) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 9127526408) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 878307490654584856) (lf 1153049061244076102) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 9372080980121890029592) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 16845438984) (lf 5436448841) (lf 5436448841)) (node (lf 16443662517) (lf 127552879132686) (lf 16443662517) (lf 16443662517))) (node (node (lf 6641530511650192507012) (lf 94563100811308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 9298167905236374257692) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 11141341222) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345000124) (lf 8707691947592964833302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282651873428) (lf 1008911876090257472) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668560) (lf 108859906261062) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326247) (lf 101166210285606) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 1153029269094957112) (lf 13221568645)) (node (lf 130304812884133) (lf 7822203197156533583896) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 963875879145537600) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 8560172030501967134728) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 122887) (lf 1134996726496591896) (lf 1062977062656868440) (lf 122887)) (node (lf 9002857885867424645268) (lf 783712102170083356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 738675560569667598) (lf 16309182611) (lf 16309182611)) (node (lf 13798700558169410289718) (lf 8707601874500905631764) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782161559) (lf 1008901980485607470) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056381) (lf 7822230229749414133804) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 12349038648) (lf 761939) (lf 761939)) (node (lf 141304359002337) (lf 8707908120375079010326) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 303139) (lf 116553870311459) (lf 303139) (lf 303139)) (node (lf 614467) (lf 963865983540887598) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 138004547862616) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 1153022670817132582) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764917767) (lf 3211639) (lf 1153051259327840312) (lf 4764917767)) (node (lf 131403384971431) (lf 819738700165857304) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 1008916274136842312) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877742) (lf 9003074032256896827400) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5570224147) (lf 878307490923020316) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 7379517370382741323804) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974708232082422267924) (lf 698140415546802196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896681) (lf 891794095985967124) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759301641) (lf 1008905279020490804) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140541) (lf 9371810775139363586092) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 1008922871206674499) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 7379562419573154644020) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 5534689829625983565832) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 129754720993336) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 127557308317776) (lf 1106053)) (node (lf 7046897703) (lf 6346382606463792283672) (lf 7046897703) (lf 7046897703)) (node (lf 1646665) (lf 9298122882434240004148) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8781388844198808289288) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004101) (lf 702645109250031640) (lf 936857580050448454) (lf 13490004101)) (node (lf 64325255864371) (lf 1008889885857775640) (lf 64325255864371) (lf 64325255864371)) (node (lf 1504262754050588742) (lf 1144037459110920268) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 9224480056519836713138) (lf 6051207674188580175886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 1144003926019784732) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655833) (lf 954848888547278876) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 936833944711200790) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 9076545764274534137878) (lf 2056427) (lf 2056427))) (node (node (lf 828746454143238280) (lf 900827140743299136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532543) (lf 9371954890327439704108) (lf 532543) (lf 532543)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 1153030367264423972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3277145) (lf 135255768875116) (lf 872488965)) (node (lf 15772016811) (lf 7379472332187444281368) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 1144014369366573110) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 17180983304) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217674757) (lf 83567984533528) (lf 1044949469739286608) (lf 42334217674757)) (node (lf 103916265447573) (lf 7084324429206577840156) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034097864) (lf 1130517864806744072) (lf 15034097864) (lf 15034097864)) (node (lf 16980549813) (lf 7231952417295469838350) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957683957892) (lf 1008900885470511148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 6715398563727063498796) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 882796796832153638) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884832141422) (lf 7674737329858134196246) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 157234323701774) (lf 1135012667535679552) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362575929) (lf 864786791067549742) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 1130533262130511942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 11140792358) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 1153030368606601272) (lf 11074183301)) (node (lf 1062944631225090188) (lf 9371729699350954491928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035209) (lf 7896161332227578953792) (lf 128107132035209) (lf 128107132035209)) (node (lf 138554371768492) (lf 891787498916200456) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 95667109314694) (lf 1143997876692082712) (lf 1071986461069115480) (lf 95667109314694)) (node (lf 31339772698647) (lf 9297942725255005323292) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610195) (lf 16845488142) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880247) (lf 9932832788) (lf 16577880247) (lf 16577880247))) (node (node (lf 963853893275631750) (lf 1144009971319988270) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056383) (lf 9371756731943835041836) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 13288824902) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 1153052356557783062) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1368227) (lf 123156241842252) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 7896161322331974303790) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1130534363923857512) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 140748629147686) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 8707755023276515573828) (lf 11208302727)) (node (lf 1071961176664260774) (lf 9371765728147973521432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388872717) (lf 8265096218100487585864) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 90169349013516) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161191059) (lf 89620667269148) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 8264961085922410414108) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 882790749048438804) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798329) (lf 8560226080294565445652) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410069) (lf 1144013272338382900) (lf 3825410069) (lf 3825410069)) (node (lf 4094009373) (lf 8265042159511796252716) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 16846340214) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 135250937036836) (lf 3514795) (lf 3514795))) (node (node (lf 3691372583) (lf 1144030862041055299) (lf 3691372583) (lf 3691372583)) (node (lf 8412670170696942895236) (lf 8265006135112823734324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 6789068426640514777096) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 17181376568) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 17181573200) (lf 1597573)) (node (lf 7046733833) (lf 7084252369413516525592) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 783715955561054232) (lf 9076734941847163109446) (lf 1138699)) (node (lf 64325255864341) (lf 8265096191712208519192) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 9298167936022699835476) (lf 1712209) (lf 1712209)) (node (lf 68727329300533) (lf 738668410120208398) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117108525703317) (lf 810742501865848876) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543129) (lf 1144000075715411996) (lf 4362543129) (lf 4362543129)) (node (lf 12618104419557713690646) (lf 1130531059885998102) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 14020088513050675216444) (lf 127553416003606) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269907) (lf 954868685058244672) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 810743595539005486) (lf 8523341879) (lf 8523341879)) (node (lf 6510321753) (lf 138001863344196) (lf 6510321753) (lf 6510321753)) (node (lf 3473695) (lf 140748494929956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 17181868148) (lf 2483134469)) (node (lf 24741897609229) (lf 8264916047727113371672) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 9371954895824997842998) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 828737104132898824) (lf 7315693645) (lf 7315693645))) (node (node (lf 11610988683) (lf 954870333587488792) (lf 1107999865461997648) (lf 11610988683)) (node (lf 103915996881045) (lf 7895981168451274506268) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933395) (lf 1130538755527983112) (lf 5704933395) (lf 5704933395)) (node (lf 139104664461493) (lf 8707908115977032499214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838675991) (lf 1135014320024813612) (lf 5838675991) (lf 5838675991)) (node (lf 516139) (lf 7822203208151649861676) (lf 516139) (lf 516139)) (node (lf 48934106505241) (lf 936839992360697894) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304358953199) (lf 1153030366324899862) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 532505) (lf 1144021520621748288) (lf 532505) (lf 532505)) (node (lf 106115624304824) (lf 9298023799943902789678) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 138002668650576) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 134151559610406) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1153035866164822072) (lf 1105927)) (node (lf 1433647) (lf 810731500911099928) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 8265105220901695832128) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1040495) (lf 936823495189987336) (lf 1040495) (lf 1040495))) (node (node (lf 14026907785) (lf 783712101566103580) (lf 1153051262549065832) (lf 14026907785)) (node (lf 93694038668630720082395158) (lf 7379508363183486566428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 1130512367651176462) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 17181081620) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 878307492533633076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 8264961094718503436332) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 1269848) (lf 1810587) (lf 1810587)) (node (lf 17248821441) (lf 8560036937906308562980) (lf 17248821441) (lf 17248821441))) (node (node (lf 3557138469) (lf 138546787221571) (lf 3557138469) (lf 3557138469)) (node (lf 55531042086981) (lf 9298122879135705120814) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 1153051258119880742) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 8707800059272789360708) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 7896071238244798824472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 9298122893429356281928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 202317522370664) (lf 107761535320076) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29138736029715) (lf 954848888547205148) (lf 29138736029715) (lf 29138736029715)) (node (lf 7010591510958326464662) (lf 864776895462899740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 1130531059751780372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248886969) (lf 8707908119275567382548) (lf 17248886969) (lf 17248886969))) (node (node (lf 48932092846101) (lf 100066497495094) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559213) (lf 963864884029259820) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 882806690289319992) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 8560118002699601379364) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952352403462) (lf 1135024762163740739) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6912811079) (lf 7896107282434980642868) (lf 6912811079) (lf 6912811079)) (node (lf 7047274567) (lf 6051207670890045292552) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 127556503011396) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 16509747288) (lf 1597575)) (node (lf 3020251147) (lf 7895909108658213191704) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745223) (lf 8265006136212335362102) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 1153012773199069192) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 819744752580083736) (lf 140750776631366) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 9298122867041077215256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 9372081014206750490710) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 91268994875406) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719513) (lf 9371900838335818137628) (lf 106115288719513) (lf 106115288719513)) (node (lf 122609976533143) (lf 16845668388) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224653533) (lf 17181098006) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164998020038557708) (lf 963875879145463872) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575607) (lf 9371756733043346669614) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474257) (lf 1130534361507938372) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260709) (lf 9003074047650059616292) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 882806687940509752) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 6715398552731947221016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147973) (lf 8265042170506912530496) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 1153022668803866632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11611119757) (lf 1008889885857439768) (lf 9003074071839315427408) (lf 11611119757)) (node (lf 9002857885867424759972) (lf 6641611578635998052380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 891797947766325260) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 6789077440436839301140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834835) (lf 810743601377476654) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 9371729710346070769708) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438565912) (lf 1071947981182058534) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445881521099733975230) (lf 1153035863883120662) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6509797401) (lf 1008916278633300040) (lf 6509797401) (lf 6509797401)) (node (lf 140750441922744) (lf 8265042160611307880494) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 1130534362313244752) (lf 1892547) (lf 1892547)) (node (lf 3522863) (lf 828753596807315494) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 140749837107256) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 9297969744653746339864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7181279307) (lf 9371954901322555981888) (lf 7181279307) (lf 7181279307)) (node (lf 140203773485231) (lf 1107960283043397640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13959807112) (lf 819740898585133084) (lf 13959807112) (lf 13959807112)) (node (lf 93696104730989123407757334) (lf 8264952078723155656732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 1130531059349127182) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310323415) (lf 7674728321559367811092) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48929945346069) (lf 954862087988478004) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 7822284272944942678060) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 15838961772) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 107763145932836) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 139651063988300) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9372080992216517935150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1130538762775740532) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 108863999754296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 1062957271447437380) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 900803493458673688) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 9372081006510169096264) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990771) (lf 127552744914956) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 747682760361295894) (lf 1761367) (lf 1761367)) (node (lf 135256306679992) (lf 7305649325995941199894) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 48932092846089) (lf 1008906378532118582) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058205) (lf 7896161321232462676012) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 138001058037816) (lf 6241755165) (lf 6241755165)) (node (lf 3391763) (lf 1153022670682914852) (lf 3391763) (lf 3391763))) (node (node (lf 1035927981531652258) (lf 1135030259721961539) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 963869282075770932) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 675614716802023432) (lf 7986798663) (lf 7986798663)) (node (lf 3408201) (lf 114362497499206) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p35659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e636d852887df0f2c1f752378b16069291ac5b30ccd48ce2b0855b0a4548c61a8826ca45f0d0c136478790da1e1a157c3cb009a0fb2153c2af054e0d723f6c7ed09b621bc4168544a45b039409e522b8b7e170401552298a3215aa913c14703214896312866324471b2c2e6522180be4852427c43f0c411fc6437884f0b5d080e0e782028d3700cc26c852b0d361d8e3b187f08d931b24042521f8c4a192290ec2ef0405486e3128666a38f08bc1ae46c9a38e1fb2362c6c90b5a1b1290cc0330a55485e3059196a42b0f142ff850707f9484e8a487f68a570f0c2ec84d907bd14a629485590a5545ae03e916aa42312f4293520f89b60f7a335c3cb0cd548362ff850f07f90bfe036809485fb0bf41a482fe84af1cb412b8668a417004c007814ca413003c0a74405879a1012903c07708110b1e36986d502a10b0e1638341058548162c192038b1e16828a3c07d228d480608b858b09ed47fe1b3836106c62d320aac5550a9e0e9c39f415182aa006c0a851938daa464a8fec1cd0096078a8fdc0eb024d193e2c185a08c97193c2d9864aa3f321e43d7c85d0f5d1ece3f487b2a3ef1b9427b51f5843a098a439c4ed0ad50bae131887310ea1eda172c2eb05ca0d728f9c0eb029d47c62f4864ea3df200c43a880ea3d3098c87fc70721fd1eae8f487aaa3db03ac09651eba022404c336900ea37f0cf48df8870a3d321d444151df821e477a102c6150409479e3ab85a6a3cb0e8423f45a98796160c1f845a78b52153c2d351e391161f7619e87e90fb9478644287cd90d61f328efc58b21bd477617a86fe835306540d451db8e720e8433244bf897e1a3a8ecc7f710bf21bc42f47378e6e198a8ebc1d1045200aa8eac3a1076d474e00e85cca3a30f1403483fc90c3215443051cf84fa0d728e6c34506ae092a8e5c1cf0c2217328e4c06b01b9471e4378776a38b1fd44368774a387089c13651c190ee2076435881ca1e31c1487851bf91021f4a89fc1c7227e076a8dec38d076146ee1b38714a37315cc38943dd87860f728dbc86d0fe946d657a81b714311c5638287149d7f05b40b081791d7d1c4e3828712a3671c141b68714a3630f0c2e9842707b946be0b884db152d46b60758128a35711742b88476a3530dc431f87188e531c2c1d185910e9e1cfc306837b0b0a1ca431281308d0f1644343447f844e09ca23cc4790a9211fa8d3c56f0a72166a8d2c7090b121ab439551a38afa18e487846878e161d3c1d1874082631c2439387290d0e179c2e6412b8256004c09843c1839a01142f782b303d10efe1e0833f077d468602883eaa33f18ac232440d80f610328bec70b0d961cfc2ac868e8013439c4204001801200048be440d879a1484309840ca33b0ea43a1519b8bc60fa28ccc5e50c41465e0e782ed040546561918700a3270e9c39e5191839e182c100518f850a0d728c6c6b50dfd20be1e684430c12102a3afc75f105e15023a1c70b0e85462e1e581cd00a600aa8c4c5e907e144de113824a800f001c00091368f0321bc3c047638ec6218a670cce319c215aa8c3c5f100a60fb28c2c83f0fe144de08291370a81460e22191818c1245ea8bfc4db15011e16076835c8ecf1d9c3c240a78332029a8bec54122720f7a8a1c855105d1e4e8a18792880f0f34203517b879a10228bcc60f22ef185c137516b879a45aa8bac65104e545ce24891718eda1e5a87ec0210299204e87e8812a2df1894331516da29a21c28b5c617081145a630a8202a2cf073c102516581d605328b1c66d200d45861c181a6901b20344408840a2bf0484087802aa2bb042c08d802a834f162c0d3515b879a10328acc3cd0c2e10328abc1cf0c2e08128aac3790779454e3a5874d0e8a31728a8c37b0779453e2e985d70cf945060ca9140a29b2204406478390aa1e0a89bd1370f01452e3848728a29321bc3f651478c2e080a410c88110411db63b68812a28b21d43d55143910221c2414c84b10511dae3b58824a26b065489a514186f206a289fc7f1107e1e8289ec377223144ee2a091398fda44de437882ca26b163489a473d8e161cf289ac387035144ce0eb8f66a263449c3128646a25f21fc33c512d8f8a21ac43b512b844e09ba894c5bd0b86198a893c5b10b66198a3b4c8730c761da442c867ca24b19ec43fc87f1102215a891d10f0c7621e433c885b8eda216a887c36f221d448687388708e5f1c1c32b872ea23f0ddc1db511d864a438a88dc1d103a60d7288cc22704a11e8e3d1886d0fd544061c591008f1321d43c45117a20e0ec288ac36706c62dc23e1c8750f8514562598514a1df43bc33e5113879a183c03d8408a22318ec11f510f8b0218ec38c510d84fa4422885c36706ca2c2a884c22706fa0d72883d0ed0fc544161bf811521bd440e0d481a506fe04b2880c27b05b5213608e81928cd717b41f746698cd216ec33547e791160ec43b8c7710fcd1efe3b887be8e671c1c399475b8eb621342d750ffa1f21cca87ec85d110d43ee0a18190a1f3221c3ddc85d0f7543de31d8b728f6b22043da50f581d600aa879c4bd09ed43c633c871921df2164876c87510e543ae4408792a1d322243ccc84b0f31439e440887ea1cb0d0417c477390fe221c3b9876d10e2204c38c85490925438e1ba83b6a1c30df4126476f8ede1e3a0d3c195022e069a86fc195034d) (ReplayFast.packedGroup 6 0x1cfa97bc07724c53a5626f8e948f0701d43c152f58f820a7a920c7d30f5208fa2dec5bd248100c6018842d25654bce02581e6a5e317bc0f2484f8bc6213a96ec5f125b94b5602792d4a5df003c0f446898d120a22976c2010fb6080a975c04f0bde0aec0f452e990461442973c04d07d5147e28f915aa5cb17c402983f0a5c70e7c88e52e1813e0f3a96fc0eb056204b296ec05307dd4b6e2f18449055d19ae028866aa5b312cc96bc47b100e20ca96ac5e525a70ac40f452d180f64602966c60925994b3e13e82faa59b110c8cf52cb8c2e0802964c40f0c414b1e40e8834a58b17bc0f452c384fa0e9417d52c18a9e149a95fc5b122f54af61be9118a577050407952b980da061404a52b78bca079a95ac5590b414ace26d83dea5631ad427c52af8a1210641fe52ad8be207a2955c377076e4aa61a58250a54f478c39a52a58be2079a951d2590a121d7e3af87f8a48b01140f1523f807a0f0c072800d24893c1e038923e8f971f2c16d478384d21e0a780cf010a123c1a92cc06724b14a86340852b0d8e20e43f74245863e0eda119c2450c5208ca1dcc39f07714a7e3ea8842a53b19c47b5529b8c2a080294cc22f0b994a5e079802a89e313c41f852958b761912119c09d04654a4e37585a69f1b3e3477f4e979d2e3a4a946c6b509e53a5e74b928ca523181490d528f8ab213d2946cf631ec201c4243915b0c1e3daa945c4db02be1502944c3a706b94a1e8a187f8a4ff4854283927ea50b44a437152838b0a1c8a940c2b509e51fb63f687e8a4f3183c8ad51b18b0613d28d1c6ed1ee1448e01c91b09d2f12147b14e958bb20f7a612c137026a309263ad27923463a3c8918c7524ee3a5474b92811d1d3a5e0b28e96a5032a0c2848e96a4f73d942858f6e9f2b011c74dc5e307d93a661bc90de98eb49dc93c8e9523463a3c74b85091d32448c7b1859918ea169c8d58e9a9d3349dc891815923463d8c93c8e8f1d3249ec74b4f078a1e3e52780cf010a0e3c1a93fc7f92286150a43ac8751eb949f62ad85a09f1b14242858f8ca4f73a5403385090bee0ff43fc91430b32150a93cd27723463d8c24281ad1dfd19ae278866aa4ef01c4203485d80e2217293ac60b0c4134966918d250ad549ce2ef8620a46f01b40a750e5a1ca0ee28d8c46f2361483e2f483eca41b0e9417c51a380da101c8d151ab8c0a18843a59126a347468c7b151a9a24e49328d1cf61090a3a4a8b7c0b50055448e2508f62a2231d5c1df510f8c0a45ba881c74b0b4d44062c381a49d3712142418e9a9103156427b48759ece21be1078f508f071844100400d8f060032435ca7903662882434c6f1077d102e30b840a90bb182420547738e0a1dca34dc42d0d35215638291a290a7065488148518e0a448a425c371222121261e2920c907f1c148d447298e521a1a38dc49b2355076e382871a838f071c0ed43db87860f6a1f0c3c307c120f6182910083ef07240fb43fd878a0ff239ac7070e691cc6383873090771c1488747178e0a1c5a38cc7050e311fa6215920e8f371fa43cd47918fd21e423ebc84b0fad205642588489013212c40a47df909620223b2c7df0ec91dee3ef877a8ec320fc3b0480790ba201a3e2c86b0f891f5643a87d48ebb21d43ae40e990ea03a2401c87510051f6644087d88f9322043e4483990aa21a23bec86f0ef916be42985ae906f21442d7454d907a153241ac8370a9920ce41c854c8fb320cc2a647d7907615323eac8350a990cf63eb833c8eff1f6419e475d8faa0cf2074c77f01d100363ae800c8ec31d8400647658eca0032910c195246d481e2109220a33f0f3490344bf8e1a12fa1e7c3cf233d46861e591a0a4e30e8488f5189879646228cdc3cb2335465e03c9196a4df182c8cc40f3832e03ca347c70d0d1d08ce0e882328e771c2c39d473f8e161cfa3a0c70b0e8108060e7820083ff073c0ff4465879e11920d1c195034506960ca81a4835706540d541eb839a07aa0f4c1cd03d107960e681e483cf07340f341fd839e07f21f5c3cb07d50fc61e583f08c5f1c3c31747278e121c9a392c7090e491c8e384872288170f34205428983a60a22264c3d10991078e0e681e28e571c2439543ed87960fb21f4c3cb07d121b603c886ca4a3184c928521780f2485a8abc07d22ad461e1e59186a4db0d441a582f8a4d700ac2df8200a4d312f4291425580da4592127c24f06860952933c52b22721512907c03d241d499603892638c1e45ea930c6250c8944362f482ae8fb70e94886478f8f1e0cf442587daa4bf01bc90e47a78fbe1e9a92ec5510a450b8e171835ca2d3164c8ce486d839e0bd48b447f58fea21b43ba8084a4b7073c177861503fd48760e7921c903721d440d520f8786174c9075259878a4962439c07d22b113be277887287bf0f0c1ef420580f2073c17a8204a4af073c92b52598a120ff28a3c1cf05de451a412c54d104a21ac41b525785da451a92ac07722b5494e421859aa43b185490e47378c4a1cda924c6270ad548a60c392488a3b14749145251879a01ec290840aa49f1824204c3cd00e21022926c6050c41492e2ec84df0d3d49260218094a48f08b413647d391021f4c19e524581ca057c26d803d0209490e2ef921ea483170c333523f879a18242238408a47b073c8a3523b8db60bf227ec181012913e627c855109f9)) (q (ReplayFast.packedGroup 6 0x4ce4583859102762c3435f82daa5eb4e2418187cf271629c41948be704f64fb497a869127f2310434c8c3b22c24fcc57a53f9870a1d442c28726a7e70dac348827b0d32160461d8583279613cc1e993f3092e30e431c845d27ef1c649fad32d08e94fce2c183950b4248142c88c3d18864fbe09d93e58d7e0b6c9eed1e10e614f2e38293dd10e24e1438c52f586060ca45f3827b27da4bd41af83850706310457a87050b024dac07a810118761c5c4388879100e4f749f252f586060ca45f3827b27da4fbc62087510b0a1c9c99f85a30d5a30f42c893cb187230ec2598c4315ea15fc22e93af0e0e0dac3ec92f4a7df0c0c1948be704f64fb4382836d27de30ec8b08af50b021c5c9b5887901ea201c9f293dd10e14f962c184f709ea1bcc1e993e50b4d4fc622e8474a7df09ec9d7857926d54fb65f3938727c245846208c3b0af24ebc9f5c69926d54fa608e84f690ff21fc33a53b186fa4ec49c353e78b221d1c2d153e5892e30e422e93e38c7211d29f0c385270e163499353af81ea040457a8383275d4dae1b6936b0e2d4f7e2f683eca7a318440ff53c38b0e437a9e0c38327954e263e793c327124f449e053dd89624f4e3ec845d18714f461c193d0a7871f3c9c593c3279646d49e993c0a7b716442d053d9898203ca9ebc2091f614f560fc80cd04d94f4e9e593d183660c8c57353cf8cae1cca9e5c587264d4f0e9e18a7103762a129c3d38715ea06ec58453c3a7860c8c61353c383764f061918c16977b263c0dd89c28f9f0ddc3e78bbd07460cac1db53b3817e4eca9dfc2d7035a09729d9c1a3279e09425decbbd0f9e4ecc9d48c7ca7674ecc63f8377036a15cc58681a7017e31cc0d180f5022a2fec1b686990e2e21dc3e293bf076e0d2c1cf824b1852075413d82a0a77f0c0c18f829f04f630a29dad3cd04954ece9d98c7d036a4edc58653b38eaa4e729d5c3a30b220eec374873ea1df43bc3894bbd8f9e4eac9df927106ee0efc1db875306960e7c9d98ba3177e2f040da8573158a069c05f8bbd1776068c125863901ea04540ea8b9504f60db434c93b50e314ece1df8753073a1964399888321da4f0c0da93cb276618c405f92aaa7670ddc1df875327860edc1a593c127664f429e0c377076e0d2c1a491b90d224f049e8c0bf03464aac9e7c24b02264f362f581e8a79719645858b03279312a431c912ea78f07bc12f53c386ee0edc1a48c7b2786319a9e2c3730b0218c438c53c38afa18e438c871306e60db43488b0917f24f0608a82c0a77f0cac3e753bd86ee4d329ddc4bd0a494ee663d81b516154ede05f9134a76b21dc3e282a0a76731ec0da8b0b276304549d742d983de0b629d7c0bf03454eb605f8b08a7571f3c9d4c75727394e9e2c2933ea74b117424953a3823a0b029d0c07500554e7e32c912ea63316d498c539d86560efa9cdc7150e2e18e42bc8c628f9f4e2c1bb87cf150a06d450c93270b1a29fc54384a90c724e6c9ca8a88a7370e749c7c657225d1f3e9c5837726be2a241ce938f1432195c3ab83bd077e4d341cf8a4314ca03243e7858514fe2a1c31c849d06e61dce3b987328f9f0c0c1ce8327267e2954541827b03de04ec35f82dd04ca1eec3e7539790f64e4640a859aa71705640db81b103724e249c5939116064e3c6335391a7224e5c1ce939b02b21d5c99f937b02a2309478f539b8ada161c2c28b0b0c72195c399888321da1c641b6935d15ad4e5e5849327017e15b42c5858d034631bc63d80f50c724e5c1ce83b724e20e7c5df8c270cb204d439988890f324e6606481aea72f0c0c1908327184e2fe413d836d0d324dac38c538ba36a4e2c2c38c3ea7234e4463e939587461d341de539380f645929c8d35f161a4e3e05f930ea25f44bc39952858c1a4a129c6c39f06420eda9c5d389264e46d29c4c377070646d68da81b3036229c29c3c1b5036630fa9c2c63918714e0e31d883b270347e411d537f84f607bc3bf87bb04bd4df638386bf04f64a9a9bdc39f26f30c841dd537786f64d329bac61308094dce409848ea6e31174316536fa29618c423d536d81520754125517382760fd48b981aea66f4cdc249536ba25a0a7a316c7331026124a052c251014a18b42325369858a4d9e1a8824ca6cb12f42795363869609329b0c3d326c218c423a536187a6461c23b80a9049d4d7e1d1874f07794d763ab9358a6b7048c86f5359864e0efa9abc7df11114d563578726a6a71f5c4445351903a13823c6c0b10f194d3e3568726a69b0e841de534b874209ca9a4c5871d314d1e35f8730a68b1d5c99c53438ab213ca9a0c27b0fa54cfe2c785a28f1b0f5499e878d08f14cf61b4857701624cee080819ea673160c2d1443b87ea10ea99bd171035d4cd630581fea6671efc40b478d900e1e32998c82911114cbe3098408a65b1f7c43d532b88ca15aa994c879100e11ea993c0bf03514c96125932384561912990c4f7263f13cc98ec051241d4c6e0ce8ee0a633170c32250e3873e0c64871531786420efa98ac04f03c544461909110a6270e740d7873102661af417d53118bca0792987c58722814c360f281e30b62003c100530b8b0e06a2984c07b080d4c1e1cf831f077547168e283fca60b06048f953038bca4c0602281e690bb111c42e50f580e643d297fc0ef00554bf640c84e8a5f703b414452f98b22) (q (ReplayFast.packedGroup 6 0xebc50c8729067a0de49bd8b53072a04d49a68b3314ca2da219ec729037228641bc937b075e0cf43dc8c27269a4cfc5d18c23184a2a0e1cc8a658192196c22e849d266d1ee61bc81a914aa437c07a80a9061e04d43e587b9269a4d645ca4a43864e0eea3dcc395043a07bc3dc8a4294ab18c431d863d229631a2521c0c904b91ee63db87b9228a1f34a1c833105ad0cf60dc837926f616342c38c670c96309c63d863d269a0c3c09a870506e22efc10e81ef067a09ec5fc83271e4e3f0c455c07903f91ca650c837926f60ebc5178a65072a1ca454288ab0b1a29fc325863d095212bc86048ab86f24d34521937b14ca06a486f90ff015203d453f84a90f96295419383bb07464e7c54447cb86d21f2a394c37926f629941ca8587261e4cfc86f80a902a22a0c07a813b145e43fc99f8a8326f629943948a8706e21f2c52a832707760e841d18a43151219643348f4e8f9709ec18381d7053650941204729915622a4394872715121a4435786bf14aa09ec183836927621f2a87fc6310c76452c5434a19875e516c3ab83bf06420c9ca2b93bf072a517451781d7143243fc9a6837b150e18ec76acf7120622a062f581e49433286445588a90eae0efc19383a30e52164439f8a8726721ba4540812b0d32040476a545da8b61d5c1d783bf0642515c19393bf036204d455881d71e3e3dc490581e2a8b7516c50c81b51509516e0d881b9161143fe5178a43151208740f7865921fe097a9c1c1d7043a4e0aa2cc6d50e7d515e53281b115cd51560f7833ca77f29540d88ad68eff1c1c3828c7e867b0e5419e877f0f9a1eec9df4f0f8d7e3c3aa29c7990f795146896829ca89f160c99f544d83ae08ec19c829ca8970de4a24c0f50345511e43890e7288b0e5c9e7544386f20eeaa20c21d10e221e43da87af287f216c12f823b041619daa1ec5ef0bd61caaa1dc37b0ea64d32a1cc21d047d50de31f857d03b550d63a89433870e452aa18c63b271550be2c8942d8e96168aa15c57d107d50a61c381a6a84f0d8c9d887e307620cdc19a823f053e50963e287aca76345143e193b0a8470d8c18881d70d320ec419a829ca84312bc7b1541f902a5076251859aa83303d4271541788ba11ea9f0c58f0b494ec611f8339053d4d563a89354a75f179c90f538b87224e3a9b0c719160f2c1c43852f5903a1392122c39f04891f3e24d859a88cf0db434c8716875f4e2c3e792f5075e29c44c793610706458461c8c3b282e30fc9f093b118822f9c9d79327017e154c0d18113020e4684a0d869906da1c142bb8191283230f429684b309ca206440e87d910ee076c233846b1d09506e1c180bf0346041c089808723ae4ecaa0cc36d131e262c0998145028e00ac8eb8c17014e0e5413d80c5035e1e543e190ed0542076c0ea863104a5505e9e09360a82721c49e9d0e727594f2e2728819270b11743ec536195ea4e1c9b093cb18821c141b985810e2e21c48a690e7275a4f4c621874b2826164499c9384a82712c49d68c430b1e504c36983f30a45505603d819088b702f422d5413a75a310ca09849d1871504e2a58491091e03140648651175a089c1d48272a79716149f38c39188615fc22e8707275a220c3ea858527f21d44356933f270b30ec2598c3ca6c34d8462083730b024e14885c7050e3221c443c88072216160c61c8c3b093a11743ec84d308e9442e38c8879100e21c438293cb221630e29d6c39d279d442e348849d08ba1f6423a83d322154d8634883850b0a4f9c3958c39188618c42bf849d08ba1c1c1ce86570e66220c40187d508ea4d84258910b89a613cc61d43afa5ea1f3c9d6910b075d5046445940d8ee24ff61b093fb86220ec2885c1b3270e1a441c793f91616442c9fe88ed0e3221c443c90e710b64e2424b867d0cf2186432b87030e962c329c4d3fb0b4d23b62be8b02875f06cc9d6938915ae1f3c9c391b5071e4bd41d788eca7ff0ec43f08b07a1ce4f3a476cfeb0d6a1abc585910b222e4e6a22dc0b700550ebe0d983af06fa5034582941102320424a0888e911da0e3c9ff830b0e0a15e4573871710e243aca0981910266050c0a381af0056475c58380c5016e12cc053845b0fb1504e0c094130fb212c42598b070b1e1b6c293541388ba2c0aa08c8e911da0e3c0c9818d010e023409993ff06161c142bc8ae70e2e04fc0a388710056475c58390eb016e12cc0d787d9018a116c053540d823a0c2c57386b504fa0b029c4c1b3275a1f3c9c3940d06222c141c79389281f1ab49fc538996162c0c1b0857d271150361b081b3275a1f3c9c3838f06224ffc2bc9388a81717a41f754098fae21ea9d6d38b27820e0c0dd838f03664eb454281a9226a068c8b0856d18f604546378bf90d320c449f6c3672713445c38b52f58f9e4e2c181938925ea06cc0dd93ed270e4eb4542838322c206a489a81a318de15b463d80f5022a2fe4a03c27b27d54fb63e793ed278246d29f6d2f503664e249f6827b27820ca456b53ed86524fb2a02c3b1220e1c629f6d2f503664fb49c45403893a19d29f6c39527da4ffe9e08b0b070a1d442c285a72296168c24b86310b224e3c58653ed872a0c0c9f693fea80318e438a53ff86ce4f041d887e321da1c549fec63916054fb61b3839527822b5c34c8b0507621f8487387c927da4fee3a593cf16194fb62c18395267e) (ReplayFast.packedGroup 6 0x44d405a80bb0b1a30a4083802b0152117461f84a9010e15c423d880b0f6650e45d680cd222b12bc06f50f7875231d636985930e7d09d661f857116b64e1c382845d095220fc5a1887110f21f64403847508f613340548c6b187509c613a834b04e131ae08b922098d3164c369852698cb0dfc9e44b438ae24e5c41f48ed867a0ebc47681b316b62d0c2b68c390b0a31042c18c3b0c7e1c14058836f107621c443c887b100e1dbc0cf8bfb88ba1f6426a847c968706cc5ad8b430afe02c422e863d093a11ec6358800968706cc61c4a5590e2439c2d08591275a310a476ca55067a0ebc476858728c22d0c5fd8c4118ca31a463a4d478fae21ec2334c798e0a30e4a1b845d281131d66208be718761a645ad83690e2e31ce4388c6ba1ce4eb4a178c4298d351845f38b5b0b0e045c0c981a528ce0104068920303c6075c63a4c658afa30e25fdc587070e44d40d38c3b18724fcc2bb80a916b6125c31e845d08f620043a8942f267e310c61e870716e712cc3ec4b43875e0cf452a88ed16e62d0ca308587285e169c5fd87510c9643dc635849d062241525b9cb43071e51842c38a55075e50bc5fd83110b0e50bca33811718e631ac22e8b730c7a46841b18c6528be31fa632c577092e2fdc4008d471fba51a47f14bf3a8121c625dfc6e1177d2d0e52a83af16852dc606281ae96d7045c27a4b69a4da09ba5a1cb43071e4f3c89085a70ea2161c2d0855928c22dac5b48bf318d218ec8d986910d3248046314b6b8cae445424e8b6d10aa2dc25a1cb430b0e1c1c1c79467022e31945b58b6909664f3c2bb845d26a5319624b8b6c97ef161c1c391350ea202a49b74b6d8b0e50c49c586310c7a50d46344b438b0e2d0c3a885a7267e319424b938a9687161c1c7946116862fdc5b68c770c764f3ca188883092e43b42d091b30ab21a4434c920118d92d0e88a8587071e5184901849728ce045c63c8b4316d62dc434c8b07273531e6a188c7918d151a626687d8a8cf064c06b81a4a71305140c84c798c7a4e2a57ac63d158b12749c548ed95ea2ac41c788ed0b0a1d44a1785a7161a125c63c48ed95ea2ac41b1838f161618ec56288ed0e312b16438887921ce216c9c484970cf219449e7865b161a2b14a32c5910e96518e1d4874094ab0ca452a54618b0e4412582c1151851295619e83af14aa2c12632cb6d0c7a319252aca5527e71d442d345a58b0a16443a385a4a7df0e3c9ff4c29870e437a52ac49727de06cc2c2875118522d0c56b8387285e29549c58bfa9853125c1c781b30b0a0c0c191942f267e30a41c38ab1161a31e658186570c7a44ba614d14b0e4e18c43488c79185204ec9f980f521be4e2c58653f384f60d8414f87c10f9220f435f8b0d16e644d405487ca98534e2c6144c79a71631e29f7c58506062f9c191942f0ea2305c621933f072a09ec9f78c3c960b0c8c19e83af160a4fcc8ff8587060650bca30838f27fe43de87b8c7ea8c347fc1c7945f27fe31faa2fc3b10fc21f8c87390ed279e1c642be8c6aa7e72c142c3830302b22d6c5f38c41182e0dc4382863b072a09eca178c4303ae2d4c10f819b0b2a07143ce93ad0cae1df4441912f228a1f0c24e8241053600d40594b0586062c14a2f8b5b17ce310460b8af506de18ec1ca8581285e4fcc6218b0703b5517e0d9838f23fe0ec43f090e7285e4eb45864b058606160c5828b5b17ce310457a8c39184a30ea582c1b323fe2b5c5858b050d322ac45738b0303ae09eca289436a6c30e8c3a79360a8bb18540ff545b8d320a7aa2bc107289313140795443865651063a983baa7571d3c1bd858527561c9aa1fc37b0eaa4c1aa12c32b28854efe1bd914aa773075c14d51e9873a47a250cc39d0d7e28629d8c5870e9e2e529b0c375064a0eea999c07503f94bd610e93c684c7087406482629d6f3d1c0d68eb697874bd443b4bc18cb22eea5dfc14705f52eee1ce8732972b16442d14b3387461d241dd433d867a0ebc999939d0ea61d345ca8b33284a50fca2093ad110643b49dc863b0e3220ec2b98b088ee7195c3b94b3386560de48ea8bbf17862f045dd85731666504c41f4b95a73a1d343a993b106f2069ca24821d26c231f463f8b9518d615cc1b8883f10f21ebc11f823b0152075c0d1811517f54d861cc9361277e15cc2bc8c6ea8932dbc5b98b710ae64d829d8d39d0e9a1d4ca12943f276251061b8836f16154f2608a81a2a6c30e6432c936116de2dc49e48b68a6c319649df863b06e24d829dfcc7b18d24cde31e9336a76319641cc93bf161231ec2c093b0a77f19641cc93bea87f2dbc0da8ab0a84b2c340da8c7ca77f06d45858573276318ec9b0d4410e314cde254939ea6674ea419e52418732196c22e80c9266d45d61cc821d0cb6117406490ff84c64ccc24950e987424472612c36f267a1a643c8887d286d308e2be8718974708749204b9596e618f46354a8785da01e48b2468d8d1a4bea50cc13b0e6a1dfe87481ae867b0ebc50c833d0ea61d5c3a6877f150e06e45b78c7b18fa0dc431d839d172a2efc10e86590e66220c44391450f7650fa5cac39d06f20e841db830306420c9c6138bf9026a09ec0eb8b5304362e5487590e7035e1ccc0629174972b1ea43e08241053602a4a244b538fa61ea411d4a87945e2a1c5428a8914cb0dc42b987b98c761ca61ce9360867b)))) (q (q (ReplayFast.packedGroup 6 0x18841e68d4f089e329402f83cb1a96355c20980390c461b246a2817f01091b266ab83cd1a9e0f2c6a5855f0aae159437a86ef1ad213cc6b6852309b219fe28389e2806f355c1ee85f900aa177c33f8ca5006e353c22386208d3706cc4d2403787ba17e402a85df259219fc6528cb9039a347401b81cf1a4e0f7402a85df0d361fac1038d450d92352c29586f51ad11b262ab8565089a1bd41f7922909ed1a6e0e78d2700d2180c0e68d1d032e46dc92c921507fa34046b684ff02ae0bc41038d448cff073468e81cf0412349a2fcc197033248aa1eec0550bbe0d5c1a2802d07ba352c3f98ca51aae10b42fc867f0b76182c30486070c92349c6a78d6d04960174903804f0ff633ac3bd8175010919fe6528d4b1aae10b42ef86210886353c02f862302f60212311c42d0eee1dd48a491b72432481c6b486e71ad917e61ee8d4b0fe632946ab842d005a005400b80550bbe32e46a9846f0d9217e431285cd0c8a19fc38886a31ad2176434d45f99aae352c1e185df0aae0d4c2b28d651ae21bc43758d6909e61a3c6b685d909b214ac34085cd0bf2271c3f586230eb51b263048b490d92353a5a4c357069a0664302860b04de033a3f9c3dd00aa355c6a5804319d632e42ab856509b613d43f98d5308de10940478c628fe7177c2af8565089e188430486071a9e35b429184130a0e31b21eec05506ae0d14029824b07b91b266a9848519990f761ee85df089210fc6a98d4f0906487c6b243dd80a2155c2b2919b0c961ab427b405586ae0d141288c3b1abe32e402a8d4b008e32940288ceb1aae05d40298d1d047206542af8565042e084c10483dd1ab63514693921d242e182c6b685271a02080c2858ab7146a2dfc080831b16910f760238ca500a6347402885570aca13dc10b82131ab61bd46a240559972357c61d802d0aae15941e985d708e6015411c8d1d008a013c6528ceb1aae13d421681750062136c54587f318c61dec042805f00ba016c6a78d271a0245641ff81470405015665c8d5f08e630ec1a2835704a201540278ceb07a6155c2b28c791aad01561e98cb91abe11cc61d802d068a0d5c1288d1d1c66329402a83dd194a34741098d4487bb11cc2eb90fb02b2060c6ab8d01085a016c36483dca1f711cc51882091a4e2a1c68081691aad38ce0ca8ab3008606746754c7989ea136c5ba4c7385da482a637c05b02ba48b2621c1cf24d530ee1a2835704a2357c65c8c431a3a08e40cb8199187611c42398d531a960f2c01581cf0b72349c1f6844b18cf08246524c43868a0d5c1288c3d832e06640f381cd0b6e00aa61dc19703322494494802a98531b4c2914c27836a24ba3afc5070ebe48525fbc3d1079a14925f9c5e90bce13ca5dec70f0c5615aa092c12525612db689a804916dd2a2615d939a94ff08b413946b78ae2505a354c6a90d6e1732517c45908a618248ad49bf8eda209a120c5610ab6149a11ec241066608f2476c1bb118116967ee8fe3085a38821d7c411085238ca19ec58b0ea21ab453842758b4a06dc13a8a7f16da0cf413a83af0b4a06dc31e8a2e867b0cf413a89bf11da16940db849d27161d2c5444b6d8b4a06dc13a833d236a26fc4768587075e28bc2d3849716da50bc5444b5b8e0a2fca2d2c33d0b4a30e241fc5790d32076c8e08bbc8b4b0cf41d78275137e23b48da85870b4a20fc5388b5b188218fc2be83710c96442c86e483f867a2fdc13a83af16b626fc4768751107d2c1e3138464907f310c1ce8c410afa2c1c41f4bf7867a09d44df88ed0e960cf413a89bf11da16448da8be78b0e168a538c3870e4d29569e988008b4b0cf413a91b50b4a26fc476858718721a441d78b5b0d5e31041b88c73286d1696348833d04ea29c41d78b5b236a26fc476858717ce0da42d28c39184e30ec52a8c3d267e50bc3a88bf6984f1a44356942f17ef31046219413286d295661c845d092e0da407f84b30a6215dc2728c79103e31044038bf68b4b1a4419e827514e246d44df88ed0b0e480c61e8a5518822dbc35685a501ea30ec6218c39096614c438385772795295619e8275137e23b48da8587075e2d6c5f386910c7629548d94bbd896614c42724b058cb240aa542c57d265250da3bfc39d0efd26fe0dc81bb14e123b661f81b7150909d619e83af11da2ef49c38275071e06ec4df8b0497f31634a194b6f8b1a30a24dfc69116de0d8c4df8c6f015202d405d8c670c7a309c5fc837f022a437c2c68c7b286e21e443e87af0ee209041d881d506060af413f802b010e064a613cb6f18ce18f434889bf21f631ec2c68c2901ea041c0158087184e509a87dc63d06c650dc43c87af21f531be5b7869106c644d46358c7b18de18ec38a887710fa1f143b88c6528462fe2582c27503762dbc1c79387177a2c149e4913518f60d8c31d8c6b18de15e438c887d0ee221dc3e29422960b2dbc1b189bf015202d405d8c670c7a50d463d858d18522c140838bf90056021c61383b10fc6451487dc1d70481309e181830521f6309aa1acb6f18ce18f405483630afa1c6443c887d0f5e1dc412083b103aa0c0ca1a81d717f150d608a82c29f3338347cc82111eb14f266328bf8a25b44b4151427584ea30e29b7c5c30d7509d69c38b5b26de18f413a539b8bde07aa9b7c37106d231045f38bad8b1a2c1213acb5b04ea31044c58bbd270e) (ReplayFast.packedGroup 6 0x462a2fcc02d0082318c2fc8c3d032e066447f802b039e352c4de48ff805a0d3402b8345076e0f3406b809304ea353c1fa81950aae23fc9018b4996922e9e0d981bb120d2d2667588e691ff23fc0d989a089f7065c0cc806d005a010461e84fb137a073c4368cb900560f345a483cd00da065c2af85650a46053a5a4c0931b8115a60dc81b7135113ee036802d0082065c27d814f029a025436d8cbe89f701b4016804118c617e46a540578abe159402b818509f615a40e7921d1972149c5a48093081637025a4c60b0646080a2b4c4fb0ad20344016456989f6015c2b48093011a17e4939456989f6015c0c28569187a00b22b4c56919fa06b46634569997a15a40d68cfe8ad3082c0d68d1489f7015c045827500ae0614045806b00de01c42b4800f030e155c2b291b51b2613eca0583c109ed1fce20f82748ad3157c2b2852506ae0d341a988490dde09dc1808b490fe615a466a8db51b62369412d82d50a162e9a2b4c34d0abe1d0c2b485570aca30cc0d68ce09867123466d8ce50a120b545d3865d18652d266628cc91a15015e02b8b4900da34025a4c057032e00b402080950bf2035c61e8cdd089a2d24673814f029a0bc465f4ce78aca155c27a855f0b42343c6828d1119ce16648d74cdd937a465c6804c3d849230f2664c48d1a3132fe2af8565088e148a02bc057001e01040164c63832e066471944fb98c613ec65e84851a4634ca65eccdd04163322631c55f0ad2155c2b28f6318c6349245bc41b04e913ee69b820b1b71015e27d8057197e32f445b8d56997b13ec02b8cbf012a32e40e78cbc997f01ac0378071137a21246a9910b199932f622689bd937a356a27dc0570bd6079c12491c90059015e6ba80d7005a0224037807109f617ac0f482b100ad13ee1a28557239a13ec2ef86210dea1bdc2dd87270c8d13ee13a8d5b1a4e348420a8d2280af035c016807100de022406a8d750606155c2b285eb078207a427d802d00ae04cc2af85650a4a33a40e48d57051632f466a8d8b19e632fc04c923e997b32f46778d2f882609d265ec509032a057c9408cbd143d348e6d5820b1a453486690820b1b3133a62b2855709ea157c09985251a7234cc6978ce92503142426d815f152949ae2178274a45b105c13a522b801e033a8fdc075019d47162c083730e3146d66ba80711b25462e0cb819904ea023c049802b032a23b647688e3111a070c48148ed91da45de0d888a291db06f4476515980fa4b2a885c487090a36c287dcd270422356a424c01d003e1814424400d801a041246cc1b511b1370613a8d939b26370420a842b1b49364e6c58d99083e364a6e0cdc11b5538ce2db85b9005535d62f4804708960fb265eccbd1aea06741588cee9b83104c6e04d6d8ea60ef261ec045187935a630592729a97024c3104d3f8646051c36d82fa99d706d44d4483f81fe20fa65cc19703320f2c023802a98f31d143934c63890a331a61dc8c50362241a5fbc093036222c25bfc41504e92a263518726909f1a8c34748498bbe0d4c2b286250b9a1bd4377868e8feb182442747f39a7e34cc2468cc88eef2d8c0da8aae8bab013c54445218c0a198a02ac357069a06640679177233d00de2f4921e806301448fd402f8c4a472a016c0371ab600b46a2802f04323292017c0371ab600b46a2802f039a085468e402f9aae00b40188d45068a0d341db802e806300dc6ad8d5700aa09d421587f30fe900be0be81970332024c017808f005500be0ca88910366229a016cd57006e356c65c8055032e06540cc802d00621fd42ea8d6d005e34043bb852124be061c6938ceb033a212401583cd11fe14246a7452180aa00dc6ad8d5700621fd413a8197033214844e3c3cb079a11523bbccb9006e356c01680551aae00c43fa85d51ada00bc0cb855f03322fdc290c02b006e271c6ad402f82b2065c0c282f1194a055c01784ff0a42353c2fb805f238a02122eacd5b032e157c2b281990d7a175419181570a460f345bf45d58d7a356c0cb855f0aca066468085270a1617543bb8b7f8056271e0e681cf137b34741058d268eef05641e583cd1a96353c22a80670ebe061c26d8cea8bab065c0cc89bb137a00aa018c02d1aae00dc6ad855f0aca1ddc693921d1ada271c68085270062103c20f840b1a9d00c62858031194a024413a40318baa065c0cc82171a3a462c0278d4b19d600c489c928a938f065c2af856505da055c92b8522805b00dc6ad8197005a053c0a682ed05e2349c3bb85650abe148c1e68197033200ac424c1cd109100b66ab81970332340401688b70796271c01581cf1a4d22de0cb85570aca06646a58b4919d613d426d815f116e22cc0154b49832e06542ab856502524a0409349c7806e356c0cb8199231621261058d1c8feb103c215920f1a9500b66ab80371ab600b43bb8d268fe7011c6a547778416084468e8045194900b60168d4f0c2e157c2b2921d0a4e456a016c02d1a02356c2fb841f24b2019c3fb87fb22921dec3bb8ca502d202123bbc0470086352c3f48cea8eeb1fd442446238b7619222eac5d30baa352c0298d1c87bb07741254037997201540cb819907ba00dc01583cb1a96188c6a9846f1aae0f2c6a585c50bbe155c2b28d710c8a1c746b484f309b2272a311ccb90332065c1ee8037005617e402a85df0c451b2622782748c47)) (q (ReplayFast.packedGroup 6 0xcdc13054d78db6051c91d91590a5153562f2824ea8b70404a2d54d38d621a9474f54d18c1646d29f5c58102024faaa67c05325591e2e3c587c505355336a668be10622307aa66c30706162fbaa65c6b10b99523e128824d00964b12a20c3d1079613ca350c04b00920af21ddc381291e0eea34ec381064e51022d5c6a10b561a72a64c391279d531e1b1823a9d3f197c74f4129801e04a235cc3810d72162439554c586fe5302a61d49f008a0af2a60c11525e63192a33d467183e0c3c53c4e1f841e387aa5fc3ff08ad52f62f285e1058552ee0e881cf04dd52e642d8676a96f47e438a4e759fce3d7411c8e74a93f0af4a4f81e6a96b1afc39a51c78e1e471aa59c5bb0c8d52c68738bbaa95f52b403c826ca95b09cc13694ab8c22080a63cc3810d5e31e2a47d48f14e152a6357874514e1529e0f78ec8a94b13142b554a3939e274c01552f3a93e4bcc15e541b8d22506aa50c7bb110e2f02a2cc3a728b1527e15e85ef058152761bf811f0586012c0d1549b86e208fc8fc81daa9330afc2f592749d533aa411c8e929c37010c0944e15842a3ec2701ce151c06085470d54978ac6155427a549590361392a47c2b516dd4f5ea478f6727ae38a2a47d48f0422085c7a8549381ea064aa48c06b00de09b2a44ce2f1f7608247b842a586fa0a94a44548f9c0a082c709548d87e24b94026824a9a8b130c36686a71a89522e13e82f6a913090c1ae548790e252168738d52a907329c6a482191ab94a9e036814c85970b2c953548186a2092aa35d46b1c3d51fe154835ca54f0e4c1688259254d51f607a818ea8f73f1c70f82131eb551e613e86d505f151de9e8945d0e7951d6139826d0c2251ce0378202a8e3407480c866d203550ce1d49432a8df04d416d41238b16048aa36d45d22ae07f403c8528a8d738441058e649c6709f49cd87db0e1a38ca12ec25d06720b5aa33c317061629aa9f4d3e91869517e37087429c6709f43ed83a50e1e38caa21c6b5023a0b0aa1bd2430e0550d6330919ca867198432f9222a8471d1436a81550e4d506e0ea82bea8173e9c99a8fe4a7d307bc5ed53e7a47a14a29e5c145080214a29e4c3d508f14e860e99224a73f1c3c115835ca7370df40ef86b3057d4e3e31d821d04754e1e25e9200a6cf065c13f9108a6b7187c9a3c6b30dfd4c9e0ee811905854c1603c8200a597043408f802aa59316c491a52b383de0c2c7d352b186a20d0c1ab91c8a55f04ec54e52a586a20d0c15f5299821200aa940ca6b026e30c26a2c2810d1d23fe47f8d44a4eb0afc160924f809e079a925c63b16f145f614086a722f948fe2be8581162545a63699168a44b09fc015522386fa442488d82810b9948662fc82c4a3a709bc8da8272a39b013422c51c9a2364a641ae51b3871a46ca8dac075040546ce1c58ba89bcb379416251af809a0fc28c5ce2b1f6645fe03781fca2e70774127510b854a0d72091c123035543ee158824e9f2b0d9c6114e9f8cc21732693c37f1a4d308e31c8c229d2b047427c4e338b9a37040fd82f89bcb0d441294dc18d9e1b642e64db988f636d63ef87b09b630dfc86f4dab872a45ca6d2c39b273d3666680941a820b00ec0824d93889e49d2633c42d18cd1fb621587ec9b1717b41f44d0b8b16342a5dfc3a7177d20fe1b6883e9acb0deca214d5f897a2daa35bc49b0d6d019e03392ae807b00f4959486f842a21ba6a9c397268d33be1c08cee88cf15e42334b3386f62cca6a7c42d2431351601e8e948a3f183c28f4a8783062a1a69cc06d260934de1b894369a670e0c9934d278b164d6a692c58527cd348e88b91b299cb0de40d342ab85563392278c5ed09e1348602992a494e316345384d19889a3e52205c07d08153456251938e9a23461c886824a9a1f16441d3873e9a17048c682c6b509ed340605f8c6499ff1b5417d403586fe069a006c099006a003228ac52d0a2933f61c8939e8a9b11742bb854c99e71ad49f44cef8d5e1c92675c26f04e6026c9d04ce986fa4d9c15f4ce78da61bf216fc6d124450b7616f833505b9041626e829902093396076868889e301442784ce1889a493a66ec03f0bba0f7a66dce931d3e08246f24c63832e06646314cd58c4a33363078662999316543ac4cc783663122662c945036a235265fc01f23a532f6224920e997306d450b4c6782ea45fa631c1cd009600aa61ec45904e91cde21e920e8acb10f48c343539abe015e424805721f6318c2fc802d00fa212402b90fb18c617e401680750bd6003c61e81e90566007c1a2855706a615946a78ccd091a3594312861123961a3c39b87270c89318e6ad82171a39015e02b8ca4987b356c10c8d449093177c63181cd0bf200b400f88490c0e48946b2805718c617e46528c3d005a319c03e8d4f00ea12346664c3d8dde212661e805718c617e4652802d00f201ec0398c6710923594666848d1a9d30f665c8057194a182c61e8c66997330f42ef8c630bf200b400781e9003e015c65281cd06ae0d341a9856505f6319c03a81ff04e618942e686a70d1d319e693820d1a8917e602585f898c7015c6528d1d0426351461ec6f71ae130ce6938c671a3926f602480da91ff1d8c92544fb8c3609d202bc05700d6333427d81ad1a0117e62f5824903cd015e1a68057068a0edc2af8557005a01042fc8095081e035c2d081951692) (q (ReplayFast.packedGroup 6 0x187c13a513f807e136414a913ea18b3e1c1099046a0af3d8c83d90c520ae00fc26c913fa27e0f8282bcf63218a0a5482b55e380de0802833d0671f42081c7eb55e19f42084c83355df8db648f2933c4d924cd577682f8f9704263982094c01b0251576e29c8274abb3434c26c908cabaf160c9b255d58b0613cc2ac85a29f1f3e3c2098f869a470d8431d8d22aba71d4453855d18eaa1c9aae7c58321e54926008800f012255c25f9cbf30c8a1c3c924550184f65402ae6c37b0eaa0ef29dfc753277d56ae35795aaaa7b1d4ca9e55cb87521cf2ae4c6090809478e383821d23c62f025e1c4670d322f0aae3c075232157161ce81aea5df07fc0fe85b125dd567e0f181e5001e16c41015479863a51e25b5c58b16d5015697b8054aaa70d94acf54cb870a554a91fc3952995131e2b9923e850f0a1c263451f80f6147aae1c35706a618c41a2825097f715dc5fd4ceba97633aa5adc36716b551361b4944ca7670e0c9d951f380e647ca448c1b50372224297fc6db0a45049635a9441024a4a3497f84f89c8b39142138e5aab830dc438b558183765602adfc147247156f62ca8b48ab3f0dbcacf5289840a1bfa649c1bb251131de6498c770a5a31c2649c5330a72324aa21c329288556ee00c800f01854a660849298ab73388c7d4820d1fb956de30b85ccab6b2f4c2968bd6ab67314c2968c58ab6321b429155afa032389c10c8fe29bcb37941f5559bab323914acd8e5aab5b15842a984f6ab570e0439555a986920cfc15f55a7822a064aacec1cd2b3956962c6872aab474f5c1568d5d194e084469555a186ea4752acfc37316c9048e1bf8122885f10bc8395599ab3241f420b9098ab3b0744126559b882a393aaccc423085e41aaacbc5710ade3112acac5710ade2f1294cc4c525314f762f085e5057d047e08f83ea85c30e5c9ee82e0ab27564c53a8535189d564e29d852d14ed5646ac88a990a6a324aac8c53b0a5a2a7a6f2c0531bc9563e1c086a90e55047e1bf811f009a068aac6c32903254da61bf93a105820afc0e692caa57717ac980529984fe4aea944c1b511c546be2b985750ade2c72885c34901e53f2e84790af0846395a7e0c1bb036a2bda7bbc37d26d132e60dd81b919713d5e2f483e89ea717a48d74e3980864a6404a42ad855a442a705c70b04fa4a22703c18b05620642701ce0b1c72381c10582171c0538e67058219041e380a703ce0704223d4a705ce0b1c72081c1098e029c733f041048e389c173ddc7ab820d1c153e467c88fcb0416085c70c4fcb9c1208447aa4f919f22396c1048fca9bcb0df402680511bc9562eac58fa71f620864709558bab1638a41078e20ab1708441068fe4ab1301cc03a948aab0f15cc2b88c4aab0b0dfc0ca9225a23648941ae558380e2037aac0c1b9114555fe73e82391ec90b661c982d8aafb15cc2b8856f190955eeabd8e2702e63b3a0aecf151c4e0574767557b9fc638840ba8eca950b18fc1b88a84aaf3162c69954f38036003c09754cb827606ba352c6a529951eaea1c87ab17813b662c494f29d073a0c0ce8ed8a97352e444353af94e24ebc5fc55778bce19229bfc39706d21c1c9bf557584a2013c9e652f58cb24bd2ab9c63b16a555c68ae8192aadf0c7c1df54f98aae53e41a9556d83ae3dc2ab5c1b1146d55a65e09567a242308aab2caa503622ca2ab1d1210e314dbe2f3936f0c89558613d952aaabf075c5f7555d83ae3bf217ec14303f20bf2aadcf1915023bf2aacd1fd262a068a957c5df0bce1bea940d2af2501357e2c58d5eaaaf162c0d452af826a4abaa83d507182155562c584f48183030408981a2907f18e441f4df38d3204046f954fd874653f291ac6052469554e32186ab0e494cee1b5857b267555460fe917f00f20622aa7c88309661f52aa6c1d71735552e1858aee9dab075c76a47e78fce354a87cd0f904c14e8e35a93a2aa93220c5e05547a90e20eaaa2c13b27c952d61cb94b4aa1303e4a8454e786d208dc14a828d29cd550e9788a810e4955060549134aa7f0dec9bcc39f26f14dfe32c821d26fd54f61bd934eaa77096c7dd553986c20a7aa9bcb9b060a2ea2a9ac7e12a67439ca64553186ce1c62a97ce271c52107c712552d898a03cc1aa856aaa5708741b4875ca8df09ec184946e83b70db40ed552996de2db40965527a1da1c54a92d1450eba0a4411d5523843a0dc438291450eba0a349c7524ba496323431e8b8ca49718e49254a89870a2a22a90c38506b9547e12586252a3b17ac322551b8da64842a8cc6d50e854db69b6829a85b70c2416d55178e9a4dea9a0c393268154563709210aa2703d414d429d84f60a72a88c3a52255131e263868eaa1f13d427b86b107d954362e085c70cc5542e34c857901fe4daaa84c0ff1635541e1828c34aa0b0db461153798ea64de29a7c589269d53b619c827929d9540e32b865b17b9540609c93e4a9ff0a0c17d54fd86ee0ef2a7dc6ad0df953e631893bea9ef07b4136545f874e517aa7ac6090b9953ce3568722a9e3439c5e050e5873e1d3436a90e4a9df07b4062826ca6fb0e4c32c937ca9db0be4a75c1ed04bd53a613681ed05ad4f961cb93e4a9cf1f7443e8714a9cb092ca71c5eb04c953860fc826ca9bf0a0c1ae54dd844e4464a6dc24d009653662f281e8897f0a1435284be84cb01140f4426184ca) (ReplayFast.packedGroup 6 0x184035806d0aca0d641a380d71956330420f84151a26334c6908d7504a1334e0d68cd299831594030806b00da035c6558359068e330468b930304a235d468484131a25337e2468d40998306b46674cab99ae06b468640618aca103c03083cb0b6e16fc70886211b8636b42098d9a80c30d642b38061195632d606b80d5014d0186022840f012a05642b28359068e0d3c1aa8563039a00ac0718cab01ae0354661828b1c7203cc0c2813f298652b412895511aea356465a8d351982335c6c78cf5039201841e184db001932d62098d4c9957103c02280950aca15542b18cab299e33cc96e4cab995632d46d484111b6d32d621284131b4532ae6c78d910832365a2b2c40f195615940228071012a0f341ac8567039a32d406b80d5014e00ac661929924ed330e1ac834703c607a42f58250996b32bc74e8caf137a183c80b8d54995732ac657cfdb1ab932ae66184371a9a26f43078dc90be219b48234565998632ac4de860f196a3f6c65986710aca32ba661ccc308563562661cfdb081e3e8c6598071257e3f6c7d18cb3081e01c402283cd039a415c0f48d3d198636ec2128dc299870724145809502b20f0c1ac856701aa035c66f8cc3014e01840158e3901c633dc00684db1b853f6e0e685e51fb5415e387870d079a56da6eacdd30dca3752823c70f0e1219146b150178ce2359a80ac04f25bd3fae3768dd49fb71c3c38683cd29e93f263878ccd8e1633327d2c41f19613e8e2168dc29f4310dc6d44f8f884609d27c3cdc3084632c27becf7d196236a420b8d969efb3df465584211b1d3df6209842d19593a7674e8d97084e36da74ec42b08623642435ccb910d63a060db81b115f939c636b85229c23384420a841f1b2d38466d4842b1b1d33a66bd80691a592f8e2228274937b1c3c38681cd079617c42e6485f86f6574242ec01908c920b62f695ce8d8f0de40d145ff8a0e17fc36347a385524bea3d0c043137917f638594328b5b0e042c293548a834a8c28485ad0a821a7c42f882c89fb01b402184fc8b9f173c2fe8e548f3f103c0e3c065038d1d8ea3d820d040e38422fed071085a427a2e7c5cf1cc2105c84145cf8826108472545ab840e3eea2d2c16525450f860b485090a81076637586ef1fdd071e30386208383180c8e84065abca178c2f2861f0dde181c37581c700ca4314aee842d0826576470886db040e51ec72a807d0405019637590210bc61bac7fe81c103b218ec31c81c72bca178c2f2861f0b9e1bbc37386070dd6109420990570b4a1b6ca398fc90f423d6c928807101ae4b349318f871ce23a7478480651f4600e4167825b0bfa0f843d181f68b4b104c2e7885d1f1e44fc85641d9abca178c2ef85e50dde181c375908d20ce104c037820321561b6c42e41c7abca178c37786eb20be411c2168e3f2bca1bac377905f0bc6411c209861f0c0e57ba0e0c6ef0dd63fbc0e381c12bca3f6c2f185df0bca1bbc37386eb204207645b28ce917e20c1c61086db18b214bc2998c532baa31720ecc5e50bc657943758fdb0382071c81085ab03b216945f881d7060e3d7c61084130db621747b041d98bc617943738e051efa07622d5c213085a3d7a2d2c6ef0dce1794ad492a50586071c0e095e51fb6178c2ef861f0086169404a944318a6508462545a580d601c4036806f04da522c5db8c2103de3eac2098fa8838f0704af285e50dde1bac3b181c71fde0c441858317169a2d6451c94430db62e0c5c4852f2041071eaf285e30bbe179437786eb049e3a040e380d70b49071e2ef86e70bca1bbc6748763038257942f185cf0dd60c44185831717c61b6c6078f71206e3ff4810821309b2104c0e385331c5e16ac3cf4e819ffa4084212901690c338dc0b28dfa838f00fc0e345aba286218429f85ab09fe217485647638bca1bac7d08f7103b357942f185df0bca173c37786e70dd6076480d8ff91fce579c20982071c5640147d995df10b907660ec81d70c7a08e47d28e810ec63ff421290208ec740543b18ff29f4b16941098e231c5a1d8e1f087630b553a0674080d71ced3a061f087ef10c216ac06b8e809f0f3e1c7d284d91f2d3e862f186e70dd6408481b84d91ff93df671184d91c593dce7f584d91fb90706af28fdb0bc6177c2f2861f0dde1b9c3758bf919de3b64a6587230b0a3df40e08fa1210257c41888f72abe33004a10c3d50c7a3fe2840c53920413e867d08bfd0c7a40c27d0c31103ae3dfa0e0cfa1156a07045c04fa19f422de45a285390622417a7d0c3d51f420c445a5853921053e861ea84a7095e40f27becf7d16822d7c5b18b5d0a720f54840903f052a3e0a7becf7d17d631140eb863d1f413df67be863d17d231240eb84ab28413df67be83d517d231240eb85391f253df683f8f850a72557a7b9c1d71efa3dcc26c8f749f1f178c2f28f971f0e3e3c216885d1c2157be204904eabdb0cfc1a0925108160bda822c48d208957ae2c184f29c2f081c70b55e99c46104c71250c5a18a392aaecd5d91c22081c71f55d9a8f6392c20584131ca943761bc9556a17f163c9dd4fc3a16242fc26c90769eb3576486e4e0d9eb2383471d82071c393d667e18213041a3d627e1cf7904123f0aaf3c2131ed13f6e37586ef077d1e8601f82072bce3f6c3d084d9230a0f82af3c1c7040e0a547ed4fc99f1e3f24103904eabcb))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c1e895ea8a431e442a6444b80824732173d01f0a1e3c52171c2e705c50f86312862904e50ac62d88622838301bc91441739de605cc82d418f80b61dd208ecf5309e206aa035c3710c7615cc38c40618982442a01ed00f042a3f82006c58510bd001e0068d55000e533c01e86b525c900f6003803d0be204942aa856309ee4b9201ec00725ca001c4de94cf0516018426586070896112421e806b195236046bf8d851af6174402f803d1b0e18541088d2c80d7001c3038449089626f40358615023a08641078ca2823b001c4de86150bae32ca035c0070c0e112408e400d80d600320bbc6bf205d038e034803d8d0248548ec869e801b00340038607089a3572006c00d007a32bc6a8403d801a354400389bd0c1e405a006c70f000e0f2c38685f1007a472c4de860b202e003201ecca7000e26f4a6780e30c0a00f208ed18d299d038e040835906b60d3cad19482801b120c6e74007800e00347ed8d50801b038c003811d1b5a00343398dae823b04746ae8177001a1c3c6668dd682ef19c4071411d879a038c387870d0aaa158c0e6811d02ee366c6e7846d0c1e17342f78dd11b8613cc26c8dc3092e15742aa85a10b32320a0bbc67301c5047633780e3823a3f6c6ae80e3023b001c6a840e381c63f246b340e39aaa19b40038d511fb635740e680e320ae17ac6b140e380c234ac1088be3194d001e07180071aa9038e387870b007a14846ae806b801a19cc6b1403d8906359a006c70f0e125472003cd59023a0fcc030870d0e12001c22a800d1b3632cc02f803d0bde4baca4b8cf70d76319c0ba84db0566063c3af8d811ba608344368d3c807b04740068d9b000e32cc6ac80611ba213646a787eb0fde46dc8a1920707c2374c68b886d1a7a08347f58d80801b353408e80070e1a1c24a41800d0bde4bac15994970d75003608e8d59000e0fcc22a94830aaa158c279800d0bd6049465387090e1633b4633817506561fb46648d72801b35642b1855509e6047400383f308aa17dca4183c500c235ac6b1870909b226e46388ca70ba6353c6b986330fd61bb43ad86811add001e00692eb1a9a33b4030811d1ab2011400692eb0bde0f04962828b007a525c3f484db0fd646dc003806b0dca3622035c3f30e1e1c342ae870b0ac6148c6c38507242a278c64a8ce92396195c6c1400780c204746ac8045001a4bac1e092c5051600f42fb87e90fd646dc92c84db000e35bc10789ed0dca350a01ecd9b19ee360426d8dd5000f05dc28380070ebd00360228d59023a01841a3855506aa158c279800d1b36374401e80e31a2e070416081e903c617ac03541c1808a0d1c2aa8181235a035c0d440e39b0213642ec83f3068e15741a78563026614240b585250a820c441db8c4e807b176403080e319ee00f43f587ef236e450c0e08d170a124a2a0e0c04500c20d641a3834f0aaa01b465681851a7a025406b81c1095a06a466184ff02a20c64435400d801a35aa071c125056217ac0359314801b16942ff800d01c61bb46b940e39ab201842fb80e31a5a34c426c86c8801b17fc2d28d590ac615542798565001a072669580e3841e3522006cd591a0601141ac834f0e1601b41788185202a035406b8cc304da0534145866901c6003466f8cca801b0f140e48069199e33b465d8171001917fe2d28d590ac6155427985ff18da159626c84dd1a1233c42b28185202931b62ae83f31ab2158c291855509e6047403086ff1ade141c65b45ff9ab2158c2fb855509e6047403092590ff220e42ff84d918d917fe6d08d310d020b542ff45a59ab217dc2b1855509e6047403085a5195649643fc883918da136426e8da119e21a042ff82c905a651cc6bc85b1024931b6284855d07e6158c291806118da32c437f4cab8aba0fcc6ac85630aaa13cc2d28523023a01841ac834f195632b468d8d090a0e136465bcc6d196332c437c40018a0e00043af4cb1808a1c2438584ad01ae1d641938cc2995b01bc17680d5295a45fa655c5a5023a1bfa2d2cd590bee01844f68d4d09b216924f6c86d1a051b260b592a28baf083469e45659a62083c6bc4125809e4b4a08ec70f0e1a15540e685e50aca181c08e861d0b9a32fc012801729b204942eb870b0e1e198c6e481cd0e1a1b242e649cb8b36117494f45d7839a1c3438785e50b9a009465f8555002e5364092870b0cc6175c65589cb0d93195c36449cb8e12367c6eb84d9139618e44f64cab99561bac3738de09957377c3788de28baf0fcc2ae870b0ac61af428385230bae195c4fd45d780c2367c6e48dd71bba00cc2eb92070fee4524295803d1bb64bac67d4a698cf652c442b46c98e121c2c4ef8a0d13e218e46ce8dc709b6136467c92eb1bb1181e03082748acb01843648ca680d70d641a3806a823b1c3c384864480c332ac66989bd0c0e182ca67840f25ba01842b2855d069e0d542b18cc125aa047417c8523195a29a465b84211b9529a666b8cb11952328c283817d05a229a266bc4211afe083469d4cad995a34d41068d7a99a701842b28f7c998315542b18d04995732ac0308565196636b42108f86995715940308cab1f4a32b2655c4231f4101ae06b825080c315940308cab069e0d64035806f04da1c2c3348cc11b46335c2438db299830d3c1ac826d0e1619a46608cd90906338a660c70b0cd212342428dbe9957) (ReplayFast.packedGroup 6 0x7bc78546b582e626a4489890706f24e344c088c50b7e0f34014801f0d6a0efc1de86e9029a0e8c1d08203026a14a4503894903de3c3c4fa46b5918a17244b481731352244c4838379271a260418483cd0052007c3a686e5140e54044fa814d0a51172646281731352244c48383790b8a16fc014801f064e0efc9c683b72b421d344c091db1292281c0a68659026a3d140be8f288ad31abc3a98a7083431ad474a41738b9225a41d68b49034215a44628c6502e6441233fd3b7116106862e48969075a2d245d6867e82e7005c0148025003e528c0b985c50b6e068405f864d11963b4a33fc569118917265d3893314020a2c0b985c50b6e00a400f80170b92009465589e90d761a6433f812d19461934a5188cb1df119fe4998a01195627a434c828b0b6e172435d85c5079a0f2c3ba89c301261154322867f1eb20c4437b9064995706dc4628175822e05d2499c0170052009400f8ba7226a528c9db893301520e1c2c681730b8a16dc324863d0e561a4418894269953075c7ae4ca38052005c1c180bf2af204b40d14c71a1f64aaa636cbf90b8a16dc633d3b70c9130a60548bf7893a505a4e9c649277d244e0cd81730b7e00a400f801712262fdc4a489d306560c840938201294e26024e9c3bf13a61d4c50049d39226274c2db801703d624cc38889690b8a30a261dc1d71ed1274e2c0891312d20dac0b98c3b0152067c3c8887d1846274a61dc3bf17ee25243a68a070cb24aac31891c522422eea5fbcbf7077e0cac0d888c497ef16dc00b891303d225a42e28bf70ea60c845009271126630a63238bfb83ae18ec7b44bf78b6e005c48981e91302244c4b4830704f6066c0b98029002e0f2c3a98a010b024fac9b589e90d222fdc195812709f12fde2db85c5140249c4499864703ae18ec7bc4913a6b21d3450385bf0b8a244c1938375003e47544a482010cca19649718fb503de2602489c19b0fd905ce614817317ee03d448988c513d203fc4b4837f13a602042e285b7002e2dbc0d18a01015202fc06887051266079c32688cb18761a4469b887110f2201c5fd4c3b803e0b0c162831d06920d444c094ad129207bc8c54c2992261fb25fbc0f502e922c63248bf882e7244c46280f5079a0f2c3ba89c308aa22c4483817513d203fc4b4817316de17142db83cb0c8a19fc72484db1cb905d61e583d12aa905ce48988c502ea22c448380f507a2342c4f4817316de17142db83cb0c8a19fc86884df20fd05ce48988c502ea03d42e285b70dea1abc322867f02e522c648988c501ea0f2c45880f909f21ad44b441ab870e06aa1dcc31907712dae611863910f2201c23c49fb87020b024f8c27d074e33fa4bad42b1265244e07a87751386244c3ba89c307a20f2c4ba8b6b13d203d41e689a916de280404987050af20d9c229849713a619fc611845d10f221ec3eb880713bf135423a497596921dd44e180f512270cac47c490d86da445c23348f98126064a479c58909e9239e83d84731d11232e500863f126522f624d8b42916327a407d88c48e630e9ca3c46238652181e04995a68ba712cc6e69384801300242cd45418a1a15044d8858d1691150628689a907960f442a085d30a1a153c4d48541132a18e42e285b70e2219141e683cb07a2174429186230eb226dc35e8975211a0e5c398888321da46e48e284d911ce162c4cd45ff8a1a26a41e583d10ba2174e4d0852d0a6a266c4538b6b2b7915062a0850d13521c44382856d0b8a16dc1e589950c8a18e483f90d30eb217444d0859b1082210c87691b9238a239c2c5899b0966137c3ec8ef308d2068474545418a1a128c4d4450d8a1a1d442a085a68a1b14342a091028a1b14342a0c775095a09d2286c50d141a195c1e683cb13c6114c2d385c50b7e198c2db864513b2127485e8541121a024c46581bd0eae26c22a0c63d278224da286c9e30b4e17142df866313e216dc28685870b42163c37585ff0c8a4f041e689ed205e181c32b85d30a8221c2303d0bd2152121475e45d393be50ac49e45418e0a439c9d689df13f615f422e849d0fb2140c858450d879a0f2c4f184530b8a16fc33185b70c8a22c431c850d0ba6244a286c6070b42163c4f885a713c60f341e58453012622c42be86390b8a16dc3228705238a21c487387570de222f42a0845d093a1f64286909291632fdc4794607879a0f2c4f184530b4e27c42e285b70a9e160c32280930eae1bac37888f90c0e26540de88b08c0f18e424e83cd0796424c8588fc30c0d23e61e588f311f218e424e8fc28ba712742e94be38b1e148a4f8c3cd0796278c256845093db18e431d892885cf0b9c80049e38eea09d24ded0051ec208e473c49b98742470a3bac775137a107c4dc840f0b7e16dc1e586211fed26f64dc83cd07963fc24dcc775082610ac20785bf0b6e0f343109002917b22f40db89a08fdb224461d4775879a0f2c3ba87ed2001217e246901c8fdb406420a8ff48fd7123475a4775881e16fc2db86208ebf3fd420b90008eb756642108437085a41b2364c413083e391a33fc9d30c7228022e8c5930ba118ce2158e508c470f341e892fe8c0f0f341e885230cfe40ba2ffc3cb079a11442298029002e024c06888530de251022ebc58127ea47122e9c657217917461e683d118511436259850d0e5e27c22d2c80708e915961ba83bc8a83)) (q (ReplayFast.packedGroup 6 0x32ce00b92249963005cac24caf802e4b2a352c0170d4932b600b8e9e9957005ca6945fd802e17f2651c017244531ce00b91c898db005c9584c63802e38ca621c01719d50b7e00b82de805f005c0174c03802e37025fac01722b91aa600b86a89787005c8af445b802e116a5d3c0171b312d3600b91d69693005c8e54131802e04c22e6c0170b9900ae00b802a941b45ec2dd8464831f00cc20b818e940f164c369873a890f120c2438eb2940312cc2bc8bc2936f011c1f541c9a5360bec0fe41c1a9e221c201fc275007e07046ac841f136d070601f81c1039127a6890872e93a74cbc29248a7885609d22b1c5630c7618e45a24563980618f45a64355885a09d201fcd5d007e35cc0e083550de215542b188a70bc613cc6ac8d6b13a6329c6a684d9085a2fd2453c8a70b821882453c0170e1a1c3c2e6860b114d0d56003834706aa0d3e37882be807f35cc0e08d5d1a320d3c1a383b70e121bc438587590b2a001c6a48d1f1ab235ac6a6817d007e499c1038413136e34aa4e9c0071a92347c14a8d6a9363177c32349238c1651ca0e0c1c1124635724cac05f084249fa2b3c42104e9102e0b9956b157107064ca89b11a56274c65381c1030a31cc95c41c18382102c13a41c1802e070403781cf06b2159c1a783550ac6011c6568cb5252d274e10b899a936f45ac6a849b18416266a205c40b1c21266e0038d1e932b09d44918d5d1aaa10c46ac498f884e09d2205c55d0ac6497c293840a9293001c1ac8347049644344a449238dee35ca46cc03f2541229e0038d2b1a3e082465348998cb6195c5ec46a1802e0e94113827d0fb64d9c0cc95c30d4200acac494e08eef0d441a182bc80a7014c69092bd255905d60ba877703662ae2448c1d704791fb600b80bb22dd1e8675f8def02b637ea3bac0170f4200ac05a812687a3564c1e845ff802e17ac017450d802e318c016447180264822236c50d08e23a1c2368e8488e311c423990728a1b42c4745846f20fd0f466288c570a6229e21e6cfc1198e2c4a1e5c63d157105d60da81bb155d05ce0da81b9141d009618d92c2802f143400b81bb02e5007ea0f8888802f009400b850d02e6007c0ba89b6803f005c1ce872d0bfe14340128093079a0f2c2298455003e125c30c93cf132a221c42d8b4907a219d22ffc0170eea263a2e2d41916dd16de40e8804801312ac0048bc087a3005c31c863d13624edc49140298b221cea012c0170a1a17fc0b9401f802e195c4db4017802e0f4428688a70fda00a42db4017802e2264453801f004a033c32d8eaa8b6f05cc44883d10b8a16dc05f93b70d8e19149558125049d2266064801787a214340b985c50b6e06e446c8899017e4edc32280168b7f1d4c9ce401787a216dc00b92ab049e0c940f44319873e0c62014c3d1114e16fc01483a1044e266c8e940298052007c00b80251885271e756953b20691fb61d0912a8ba302fc12543d187a2174428687ec926f3bec0b68e6a8bbb1d4c677431986324b3a1e8c5c50b6e0f442c689d2889f3f9caf38e2a87a314342ee84af06f24e3449b83d10ba217742df85b7079a00a400f80170796113c22a80d70d8e079c101812d064e21d2227c5c50b6e191c2df801f002e113c95b82031c1a1bdc81843d18bba162c8a080d707960f444f484f3138e1bd443449a9a8d6082410b8fd290eb21d44d482071c29278e1cd91e28ba317449ce493d87461cf22e8c75313c6024c49b89c70b8a16dc32385dd092e14340b988a70c3217445038a011279281e453867d10b243b40358a0d1403195c81549f5a72e01aa4f4c5dd0a1a12ba4ecc1850a51239e1bc82448bbb278c1e583cd08a217142db864913b2103c1e683cb08a64c0c7b188e7126e27a4849907721621bdc37886eb0bba41547e1902f02fa0002473c9d907960f3422993031ec617142db86490ea6239a494c2392021239e00b83cb004a2fe486080c311ce24a474449e98b8a16dc32489e893db18f46d249e9926e43024ecc50d094605ca494c239125125261ac8948938715e425980ff178526a67d3820b1fc92686296859a93370c7c93843b986ea0ee24c0c37112eb558c5dd49698e92454249bc9ed126e18f44ec495786ee4d7a4a4c007049924ce04980de9227134c3ea48a78b8a16fc4538662920f0de48ea86f72699232e1bc83b6914f14342e881728cff024c25745d182ea17442ffc1b90376229a2e8c74d02ea0e8c8aa88908a830e8c36a832105f60d04a8b41758bfe4e740dd85ff0ba217142db95bd0a8226840ba867f1a66266c465864513da14b486945ff8eea09d41e583cd0126114c24b874d0e8a56f448388cb02ea06ec2ff89128cff17142db87450cfd244e2b881bb0b362d0c4cd8843124643b4680846712ad241e0dd8994919706ec4d848c587461d34a1248b1900e211a406c3f5091d1726406859a82e705cc4d48913120e17241bc88b110e2439c462832b0e9a47545038bc1129123160b989a9273a1722458c1731352244c48388b114021d4c63648b1802e00a4012801f294625d40b989a91226241c2e48ce513d2340423389688d6b127422e93288b9317244b488c502e626a4489890706f20f2c1e8938d130209ec18486b511621d4c500950b13d2162c27948b182e626a4489890706f24e344c088c50b7e00a400f83bd029a0e8410181351292) (q (ReplayFast.packedGroup 6 0x226a34dcc930d36240a456c5c10b7218822e5cc93120516a62d489910b72172c45489bb0d7635bc6a8889b1166231c34c88c70b8e16e40e781cd0c8a22b431c8fd51f3e08247334d6f802a00744ce80949aa316a44c889bb002a009c096899d0b8216e40e78015003a073431080951f22073c0e68d4d82e205ec6f48df1041637aa633d57b02e205ec0be8dee82bb319c0ae4cbd98ce3afc3d081631bfd319e0b8817b02ca379a4edc17902c23c8a4ddc01d13221d5ca2785c122b616a42dc8015133a09d404a83ed0b9d26ce1f684f4933b12b48f349978c8a56724c8c991036e265c2c388a90b8e16e40e68953135a4f0448f86470c7650bc4d9950d0cae075c7ce4997932206c46a649918b52228c4cb874b119a26442d488a9118e4f044499431093a22b24cbc5a91152231c4cb93c111262f9c2c888cd0b4e125ca1849978b5226460d9888c9317173c13a4963872254d49fd495b839e074c90648ef921218ec46845a9915223bc4ce85c10b72005400e89630656254c4c8895b095a169c37b845708b216a4901915a92b722a4477899d12c60cac4a989910b8216e400a801d0b9618844c5861b13761d2c2c8942f172a4ce42d4895b11c645ec35d89970eb637ca4c8c5c70b8216e40e680930c42262c30d89bb0e9616445ca85a72672238c06b899713221914612824f123d26ee2e385b9136654344c886450cae18e486a49638b8216e40e781cd1376024c4b149bb8b8216e40e7801d004e074c0e681910326380c0998621095a169c8f3874b0dd626cc4ad920302ae4eb41ce82f911120e943cc93991285256e00a802712b526769d489ac91df23bc454896b06c20e3c188899d0b0e06cc484499da85e4ffc504495b8b06161c09749598b8216e40e781cd10ea3d747d386210412024c71048ef91de06cc4ce85c1003a26ec2c393c1062225bc4ad8917110e18ec32b943110b6125c25086772406256430c915b0126115a4ddc31111b526763a58ceb172a236c18288dc91df06cc1c7836707621f8c8768c23133a1d2c5ca88ee933b0d9c1d887e321da1f8487394c91846276a4add4c912dd24ae2c1942e85b71afc16d48a991521d4445ccbf90b8e16e463348a992b60054013892b024e26746a888a9036222ca454c7510b0a32f4454853d0a624cfc2d384ad137522a665e87510b0a4cfc2d388b9095a14bc4544cbd820216140d8942f197a23326a8c027002a24ac093899d12b61d442c2801d111a23d407f8d51267e23ec0a781371d81354629e853111d223ec25693e0997b543432b8ef4933b1d442e385b9269e3b641c28648925716143a88cbd12560c8ca1f899d003a4cfc2e0915b0b4e35ec827499d8ea2161499f899c92571614a178751267e3544195892b133b23ec0d9899c92571d442c2933f285e354419585c10b961b8c013801d02ae456c2d3895b002a07440e68d6f12564fe41c286ad025e062c06b824a9adf35bc6bdc4ad1af30fd413a4d6f9e6204ec4b881b311b924ae0e6801d0ea2161499f85c122b635bc2d384ad04ea34c429781d7125535be7808f8d1f11359e183831112e132f61818cbc9aa3170400a801d004e172c0ab86e3031a53ec0974cbd8ea217042dc81cf039a169c25689638c4221d24afc1472475256e6a883030ea2161400a933f285e169c4b7895b1db21ab4aea8cbd0e05256e2c287070b4e125c4b1895f0966359c1c38bf9035218c4054895b0aee35b622e92d69acf359c00a801d004e236c097818d02ae50fc0d989529ad722249e74d67804e35ac44d4d51804e354444d8d671ad754a40d888da9acf1d442c28015004e1ab419e81271101358e3a893a69aab1ab48794d51a7e61d442c285c1003a009c2e5933f285e258c6a8896f0646456c4a886e302ae1afc09d8f3507ea358a6a8c7511aa24d3c4af93f312c635542978d63895a25626aac9630ea216146a8914b0c624fcc24b870903a2007401381d31afa0d746b18d5502ad358e0e887091aa2074c6be835d0ea216148a5863127e6125c791813b12a235561d283a7287e24fc4b78cfd12a535461bd8953070e06cc46d4d4d836e238a6a4c1cf039a380a6a1c5932a3535060ca8709070e446a69ec63b12d50b6e13d82da84e712749d2402f84e600bc1364d3b8d92390269ac1a1230e510a698c5830d5a1d443918881263a5752696c7050af21f5268dc4770a96138a68bc3f30962148a689c74b1729343e3a885a29a1b07042334cbf8042006c65f45ff844e17fa685c22708fe17fe13691190bfe092a684c3f50a2534162c8874f07461cfa681c631234900c627b803109e533fe1ea847499f716345fc8a710c1a55da67cc631277d04c62c885850e7e04c43a04b958b0e2e5267bc4ad0b4d33d690b925708a1091e121824706b90b4e2c88668859f0b4c1678fb899e33c741688f0a8123127442a408b8122022c0154ced8e4e153c2ab873f22360b7a04dc09b0092005a306c3851512532c8a586410b9904c6306914b0c4a04c2675c6d51a1d33a6113912b067e0932671c60524e5337e03b840699b3189430785cc99af1b548ca4cd38966144a667c58f24d133362c784bd1ce1332e1bd8d6c9103220499c4cc9809a3d4c1f88cc78bda1caa661c627013f027c2324017802e43d2660c017249132fe00b93689977005cac74cb7802e4e8265ac0172ae1) (ReplayFast.packedGroup 6 0x1c156494186524e8a49fc39528dd24e619090e4926b0d64636492f850a1a3a492c745269d24661d1874d18e91d1e26084f48343510c69081a082631d1c0984057870a015c0e881d3112e245e3849520922b0ddc47148fb87520d722e8c3830ba1238e2e385b9132d22e613d95448b97238c0d985ca912f23ec44b88b911b623b4487c5c10b72242431081cf039a024ca444909839e26ec7dd820b2051225e19f85c70b72225c484858d276e1924379872a91c745dc471490991f6240e46d869a912f23ec0e781cd10ea1bc446d869b0b1a4edc44b48fb8ea623ea463c8c7018523ee1bd870903a2074c47d94f906b923ee9bb85c70b820e8c332839f1172073c47d894d130e07bc32d8fd891f7171c2e083a30cca236c6628659206923d6182827b2a7123be18e82be91d3359c4a9830b12a123762c8874091b716b42d448d58cae1274897488d8646535a34bc5c70b724edc3224695a9722eea2d7c6970d2a16ba175c21d0cb60bac41d405780ae5672272c1b309ca172e0db888c89cb172c27288dd1212235418581d891ab236c46a88f50af20e2c2dc80151a92024c47483ef0c360c2c82093ed09b2416246dc8d511ea0ca447788da8b97172c46ac1cd28860eb44c889148b97172c48484e511ba23d42bc8691071623549f645cb921223d427288dd0b9623bc46d83290df923be1c588cd860a24322e5c90911ea139446e838b0b960c0c194890d11b5172e2e583ad119a26443ac48cd9212172c48788f50af2074c0e682bf06fa23bca0995308b97242447a83ad119a1a4434c88db06521bf43a585ca919b242447a857909ca237448483670e2e21f43b888cc91ab139418588dc919b0e2c18583b089cb24241b383ad039a0e3c0dd890313221394a2188cd11e913960e7832312be23ec0e981cd13220df43989443057a0afc48788f501ea1a442bc84b30e2e21c443b90eb21ce207439784e50d7a142c4ad81af01922352466c9090af2233448ac1bb120523360e78323075a2644398890f119a21c4873872f0d7a256c5e088d4919b242447795309183309c48c48a98c9e160c9a148978b8e16e41c386490e55224e13d950a90d306dc460478f84b63daa0d5c58d03550b3e3c782cf19e23c42167c2d5059e3e9a3c7cfed059e3c72061c0c30f1e0cfc0e781d3039a0c9c15f886910e916ae0e781cd1ee216ac7f7478f81860e841d189170f1e24e446689148f1f245c06183a107461e3c44b896e8f1f224c1b889170b521e3c06183a1124a24fc4a2827b03ae0c1ca2888a8924b245c466c1ef0186073c7dd83b30f1e030c1d083a30b8e170433288cc922f1e3c061839f039e073448c895103ae3dc47b683b30de221d2466cd510cb240d43789032915315ccae0489381860e841cf83a3112625bc49c8987112f25340e781cd03de075c7a8489381860e84449894b0b7e0e8444b81b911522512449d5490e0e224a459c65d1137032450c489381860e7c1c485a91136224c9ce8753126a55844c1489391665584449489b8b5225ac4b287531135224e449892e916725f40dc889e8f1f030c1d0839f07461e3c4598935141225ac4c1937f129522ce45980c30746245c492939d03722332492c9171166030c492939d074206e444b49259782245c459892511374e740dc889a924b220c876870501860e7c4928919285625da492c88301860e2413d952b273a224e0dc8892922f030c1d083a3128224e448b891506da2f0444190ed184624924a0c5c70b721e3c32385c10186476c45983a1074625044b7893f1a7a2c124a0c0c307420e7c1d1838912820dc43828987129a09ec03589cf843a46fa4a0c5c70b72191c2e080c323b60e841cf89cf184e2c144a049cfa88e01aa459c78f0b52030c1d0839f074624bc501897d128a25944fe827b06da278a3c7c5a90d22030c1d0839f07460e243a9953d14e222cc4978a0312fa25144b2890313ca273c383827b043a0da43c7933c91671a443a98a71036a4e740dc888c8187030c1a383bd1166030c468c6f7076922ce0618347076d0ed60e781cd1aba347c1058d2a8527275449a8639124906fe19383b6818707440e980c306f60d742ab8cf906a5030e0df80c306ea0de41da8293037e030c1da939c818700540e8801d03a6008c1ae8195018600b2149c5a9116506fe46883b706f20a4c6a883bf0b8216e43ab8d4b037d35460e781cd10e90a4e14983b693ab18ec31e89d485270a4c1bc83bf0c7624243ab81b513f9309e31d898291a323446134c339aa23812613c1cf039a5222468c293039e07440e981cd11a230cc1ae48d1876a0de41ba81cf03a6073443a85a90dd60be46c08c2711a1360631d81cd12d6260c6bdc1d7060e3d72149c35322360a4c6bd83b51aff171c2dc81cf039a191c7064d7ba73a35ea6becf6d1f6e08247164d7b86ea16a41ba837911650a4e1a9911b06f20dd414983b50b524e74459cd7b1166236a6bdc1bf039a55b20dfc8d1125e06fc4494d6f8b8e16e430d8647204526ee0e68f70916722cc4b242978dd60be2149c2930b8e16e43238fe68527073c0e68875077e171c2e085b90c8e1bc46a58015004e049c4dd81cd02de226c14982971f3d26ee0e68ef3137605f444d4d51841a3d42649cf5d1c4208247d349bb9db63be414a8ec6918f07440e983772b3a015c1ae48b3837e)))) (q (q (ReplayFast.packedGroup 6 0xf1409b851290cb1a440064547892e169a275c375239d139e273854709d5218e1c086af28451fb68318e65041a3f4a3bacab9164e50ac589476784fa27ea39cc3c707921f52354c5850e551a9608383468d4301c422392288d3f0d8c1d8469b9c5e08347dd415382a64ae234bc22d014d1a063408e3704123dd2340c207041a3822306cf5504263efa2edc023024e04b405c95568b9b013ca6c45cb8af2171e18394068b830ea489545b9a76e0ac45fc45ab8e9a24f22d4c74b005114ae30c849d2992195c43f4015802a34f2272c01519d5137600a8a0888b70054631409b802a026a045c01501150ed600a8cd88767005430643ab802a33ea098c01502610d3e00a86a0868f00543f642df802a1dd200bc015002d0b5600a8cc08533005465d4297802a32d2149c015195d074e00a86a483a3005465641cf802a32aa0e6c0151289041600a82de81c7005460140c3802a2fd202bc0150d5100ee00a8bc28057005422d4027802a1732011c0150055007612381e6802b007400a80c3063a16a200ec0c3020a015c4344015804e030c02b8105002a1bdc01d80e307561d2c4344015804e030c02b81050dee0ed4196801503a200740118cb10b95038e0e7827129760cfc061810500ae225c43485cb0b8e16e40e881cd0ba21914149930b01a2355201dc0e32a1a030c02b8105065a00ec2e540e3803a015c00a80270186041437b83b5065a171c2e081d1004619943a58739196223b2061c0e300ae009c0e781d305320be414b84dd01861d4c48a4299839e073443a80270de2015cad485a910d2009c19f80c30ea6238a14bc1cf039a21d401386f101c6015c00a801d1aa23f8c7ae8fa71fda025422684471ee6103c7ee852b19ba01a4909921481c7073c0e688750dd6009a02bc027039e074c0e680e310ea0b5419f8297039a038c0e788750b8e0b541a3829907020df44d8834f0126383402b830b11810d3e07181cf039a22b443a434781c6256214cc2d5067e015c1d681cf039a038c43a802703a60a6216ac02700ae073c0e680e310ea074c4ac84e50de20c4415f81bb12c9015e2e385b905aa0d1c061959d00ae19121a3c347039e07340718875004e17042dc89530de2352c0e781cd1aa235f414a8c32868f0b540e781cd01c621d401381d3069d0b5619f8347118e0b541c089ad06fa247c0e781cd01c621d401381d30dd61bc417c82c312e20ecc31d8d7e8767073c0718181059d0b5619f8347118e073c0e680e310ea009c2dc81d103a61bac17c88e912e23544049924d04de3e9c0f7894285330a5c47440e38652038c082c02711a20eca071c0270dee04144a980270de616ac0e781cd27ae038c0c285db05321bb41918f511dfa3dbc16a89708bb7073c0e68f6d1f6e082c81343b3804e0ecc46345ab804e073c0e681870b55041601381cf039a04142d5c6f727ad041601381050dee16a41d6869b01261a5c1498d6f04e904160c38b6f075a240a013c90f004e35046c140e3839e07347628ec904163b42013c027122a030a01dc01503a20074011870b075232c2013c5ab0bb600ec2e085b9039e005401381cd020a2424a4480e30dea18842268127025a162c9b241058b5600ec191810489bb227c26e89708bb716ac2ed85a901c600ea2edc5ab0b8200748ad803b039e07342ed93d7030e21a22edc03b0b8216e40e781cd0dea1bbc3108f711f765224082900b206e40e4810840f0c061134164850711b23ff2295c1cf039a3d847d582071fbd137618788a2820b073c0e6948901c6061c19640e3856a0a2c18181cf003a07347b88fbb121252240ec90370bb648a42268447207240842078ffd2016136407140e58dea3db201dc1cf002a00740e68ed71ee224242d5948900761bd437790372072408414c84dd0bb61a0434f886510c61d9c8c2852b012a4ae40ac8f1f01ca0412295c40f089a14ac7fe4d859ff2401413a84132035360e02b80c30b95350644b8d409aab073c0e689a59f3226947e882091cc5269610b820b1c3921a64d2958110d1236e31d84a30ae643c234bc6971aa9139646d85a928c213922afcf7b1c7a08247e2434d869a157c3a04d5583a2073405f8d54934b56044d247638ec63f1c7bf82091c7d36061b8942b0c7e4e024d4c9a928d63d6c1088f9a913f0c2c18b889e9acf15cc9cb846691bb0ea446e4d558706094a6a8c1cf039a324a69ec6a51a793526690804f09f134f62c58bc321e534ae91e95b09a3f1d449414d0b83ba32da67cc0a901b133c6141944899d7010c27e802b01de149a669c5c30c9133162f881248f3f1bf43cf8702997f0e1cad24c6d8bc2177c39141538026003c0a94c63832e116cae14c278f222c1607a819e8d6b15f431c86b50e3100f601e8f6294130e94113826d03f21c241c28a0908b6065ca6f4a09870a1c241d282272b86463c6854a038b261b4c3a283a90e7d27f604981909377164c4dd4929925239ea4f8cd01276527962968cd2848f001c12346c988421b224eac3092a0126ee0a3951492bf0c8c4af49978b1235524c8c013197d261e18e89f0926b0d2c49a405580ee01524c1c74b19d525f62f2826492ef1114932496f86d254924b5c23929cd0b2e12d82ca866b0cd4a76495b9eae37924a8c39325e925361b9945a854b001c152494b86e24e3a4a2c31d18c5047e693811e855b) (q (ReplayFast.packedGroup 6 0x233c21c88c3037622941bc9516904b0f241e388248b9310e446183c5078e195c25185c9091d2196251897089cf06e42734827895211da3ffc63f08f91d9e2b9953d1215139e2738439120a279c3b38a05036e04dc4d38379074610e44e887ff13fe1d241de47ff8e0a33ea3b3c707087204dc4348a090ed622144e8857d13fe10e4a9e94c9134d16de2db847c8baf0e1c2c68cc90356014427883f10bd232fa2a3c31d0ecd0b760f782dc89cf06dc43488ad1046206c2a38439078606e45028905134e27fc5b7874901ea29c434884e68a8f04dc21c8ceb037212562bb89d08873175c24a87ff12b2151c21c882710ca24442c3930f1d3202a407a89dd112f0f0c1e483c719b9219624a8547121e10e224ac7ff12b223c441384950bae14bc4e28b9511d51ffe3ff85d78bae10e44ac89f9275627dc34386510a8e209c1e483c5078e34b4407848e8fff256448a889710ca1ffc09b88ce8fff10e44ac8915112e219409d8989073e04cc413857b11e20c7c983943f0682282c3ff82fa90cb209c2bd843907860f241e285131412208c382881b141621942704897904e15ec21c84cb07860f241e293ab1a0a1af4288894f10461c1440d88971192138c9b0810112d9245641384950a5e09d2487c687137e3412478c7570871151e21c87570a8d1ffe38286bd129d10e64788915114a25cc2eb899f121e26d43838827092a263429783c307920f141e38cd90faa33ac65787ff0871336641388f119b125ce47884950942263221cc1330276206421c897309c60204191947c937f194435e89be922b23c42eb899f122a2394413857b01f60f0c24a898d0a5e0f242718819078e34f44d787050fb134f647885d7133e245447288270af603ec1e18495131a14bc1e484e3103232bc69289b4995f0f241e387070fb1245641385d711e2267c24a898d0a5e0f0c1e48915195e208c40d84e319b315dc4c94caf8bae23c44cf8827092a26342978868922b161c41388f101ea03fc6d88954904f209c4788959136a24ac4cc482792b2209c48a8caf122233649d488ce99b312544e285d713f214dca9e8a0b0e0a160409b8a08995f16449a249bf87920f141e3848f137e14424a7c3c9078a32ba48ac95913de4eac4f5870523ce125c48a89c8904f256466c8827276227ba413c75719ca0de424a83c5078e2e542d388cf138a125c29b8869104e1db424880c9269a253a66cc9590bae4ec44fc495992b223c424a8cd9131925663ab85a7092e256267dc57d141125661e283c712b133de3b68887275933ae3838a0899bb15dc23b85b709c533661e283c709422562487c8f11a4a26bc3828495131a0f0c1e483c7285e15b44c984a7121d32ee4e48ce5115d175e2c785d70b0e168c3ab858f0bae161c2d084970b4623c44c993c1124218f446c8751135d23661e183c70afa4fd4a1545d78b1e2364478849507860f241e38cbb0bae26344c989b5094e34944d78705121d175e2c78cbb1232277448885d71982282a2ebc4950bae271265dc58f197533062c287550b4532ee46c8495197523662b688d90b4532ee32b8707078a0f1c39c880f091e2fd6250827491b323c446c875511ca15fc4c948d991b2242c2bf89d694130f241e28a0891e32fd424a88f10b0e50bc13a89dd094225c265ac03f0ad525c61e283c712e132c620284070b62003c1f64caf8e724ba2655d2c709c5240e1e483c712052fd61c78953093a2fd46558a0b1a2623c2656c6310d2232fa655c8f11956127424a83c3078a1d4419e95d30d462fe46c586910bce18c483883b5195a00a45039374995b161c4f78cad267e27e2656c3c307920f1c2bb852f08ea16dc2704cab892a09d25fac3c3078e2fd24a9c3c5078e12744a993ce98c71c1c1e483c726a6354a2ebc6390bad23c663188f10366242c4b28d25122123c60d988f082630ea40984c6391b20d9c24a83c3078e06cc47588f1184618e425393f48baf0f0c1e384a70bad30ce611953310e1300e1b3849d0cb621525fac3670afa18e49fb4bbf84fa0c6c5df4bc3893a18b2504c7391046144a4fdc879100e11f24d8c4ad220526b63aa8cf6892b33dc3a8849492e3254ca644965878a0f1c24e8959a75a254e32b9372928b22944cc942911c922b61e483c70a6234b4456449599ee12544a28757036e26ba4a2c757092a1d2c0db81b111ca26d49e08921128a43b4a158992928b220c9d648ad904621a244fc5870b41125644f84950e0a0f241e384ad220626744c988ad1369250e38283c307920f1c2be87d9100218e423e48ad8afa22b248fcd2d101d24561e183c9078e15f4487c7d9121320049f14495892a33da481c57d11db18e45ad48c18126062a24ac1b30e96227c1e483c7092a24449e0893b0c762d6c2be89dc892b06cc44f8495111e4f0444a863b158a22ba24ac3c5078e195ca6488870eda1254256809311d1227e464889f0b22282c2568093118223a606280de91834eb4443876d078a0f1c32b849491471c1c1e483c71159227e1e483c7113e12b42d388c1135e0e3c3a58a0b0e0e228a44fc56d113d238e370852891830f241e3874f118123662c0857d11e1234631c91c4918f18e42eb48c194161c1c456c39d11471f5c6b5489f895a168244bc1b710360f0c1e487390e0a27ac4d784e3036203d49a4890a90ff4d4441a48698792) (ReplayFast.packedGroup 6 0x163b3811d000a002c0dc81030ae61c1c1e483c703761f6443881c506be0e0c1bc8719124218fc4c941c58ae60f1c1e487070fb221042cd8871034602fc24d806b124d040e38380f50206138427381c489c3045c43441c583762662081c0f50ae61c1c1e483c70fb2139c42087cf1975002e005811d000a1d9c08181c50e0e2dbc07a81b90a2254f445a41c5801600140e1c1b91191040e00288450016047400281030e0e0f241e381c5038615c494f859a838b126c0e1c1c3115d040e0028767132615c41c383c3078e12a42e2859b1332210c4018d0308e9002e005811d000a1d9c0e2811701ea1c1c1e183c9078e14444f5913511e227240548102838b1c1c1e183c9078e2dbc4d78e990d8e15b405489d702071f64400871a801706ec002c11d0ece10e440f88c3000a269c21c800b13fe274444b8103038a208c63589e6838b10e405480bf09c222b2081c439022a045c43f400ba852138a002c4390ece047440f88c30e0e002c00283ad19ca279c0e2879d0b6e1e0407a810316de17244ff481f8872207c4ff81b7134e24ec498870708720f0c1e483c713a2225c31f87d9100211f405491410d8e162c07a85b6927710e40db89a70e0e55e405f944b0b6d24561a580a6903f10e440f89a711fb0e444a989d0903f2dbc07a87072a7a16de21c83c307920f1c4f384951955138e21c89e70b1a0f0c1e483c71a6624c45b7913501ea02a44e8849509c618f42db47ff8fb224c440087fe89cf0f241e38579258e0f0c1e4857909c5138631f8930823b1d9c2738439023a138440f88eb11fa27cc48c89a691fb23f44cf88c5037222ea47ec9190ae61c141e483c70fb221042cd84a9132523ae4fb8919135d207e40f8439037627fa40fc4390376240c4e8481d836e230a2d2c3c5078e123a270c4e70ece047450589dd087228142b9870507860f241e384e1136a20cc41a8807103a16948a086c70b1603d427189ee8b4b10e4502857307860f1c05480bf08fa18fc49d411d823a1d144a184e1887206ec502411d823a277421c84e111fa29c45fc8387269e23ac7a9913489c30e1c9a7811d092a0e1c9a789c914e21a4421c83c30792138440c914d139a281c48c865111be269a08ec3870b1a10e41e183c9078e24544a18bf914e24d3c3188691023a125440f88eb13e616944f049438ea61d144da4915887224543a28a0513f212a42e289ef097a1ab4900891b8386233a2e2c57107860f1c2e2954108ed17161e183c9100a20742e24915870e163421c8bf914e24d3c3188691023a207c47588fd837627ca40fc49508720f0c1e483c7140a27bc2d2c4e10952169440f48eb8d46179c1e183c5140e0ed483547678ece0e74475876691bf0f141e388de91d710e448283c5078e195c39988870eda237e251848e8ecf139c47e891111d62464472473d878a0f1c24844e78e7a2454472876709ce246c488870719d6253c195813302761af446f839f05f60d04122491b8e7a245447283a30ece139c48d81330276237c18f8b3312161c144a786bd05f60d043a6930692371cf448a88e50ece2824382890b0e92373248ac73d11d523de3a28dcc8ecf1cf43b388e511d710e40dd89048ecf1cf421c89050ade1d9c47b48ad87860f1c4fd9530911f200c929473d89ce10e439e8ce528524584635888f112e275c2b889fe912f10e42b9857d13a1223e054843907860f241e3888f13fe274449887050c7e1f64400847c911f02a41e483c7108a1c140dd87d9100222b2413c13f02860d1a24ac43911e212544f3482388720f0c1e48c650346259c1c18699126213848e08d368e7b139c1e183c9078a1cf44758897104e223c4eb89150d8e02a448d85131046200c38d491b8276239c4c2491581ea144438388c51415223e47588f107860f2489a8b6f0bae03d435284e3111e2062413c89709ce23ac478873d02b20f0c1e389eb197644d45b785d701521a944478801104d223e1e483c5078e20843ec888f0a25225e27388eb112e23c62b785711391225e27388eb0e7a056444b8819108a0f0c1e48b6f01ea138c0dd8944912f23ac39e83c9078a0f1c41087d90a2623c444b890f8376264a478d1351089225e44b8b6f1089225e05480f50d4a223c2eb849b112e27aa447c3c3078a223a475c73d08720f0c1e483c5078e27fc4f389d1226a2dbc2eb85770d4a03d4271881910421f64289888f9b1a06b403b8cd08e7b10e41e183c9078e1c1439e910518ca34042b680a90fb2253c504880110e21af4099813b111e22b40dd89310ffe2742456c3c3078e24843ff8992911f0c644bc942b12351cf6388870507860f241e3888f2afa1cf43ec8379103221c445684e30b9203d44ae81a30152250a456c15912c2541465d488f887221fe4f385c912cd21160dd89ae8e7b06ec39e4825818a124239ec99912aa172638283c307920f1c2bc869910fd14461e183c9078e15bc65544e78872139c461888f0a2215c445745118872230c1e283c90b921af4288876b108a20942cd45c98b92232445688cf0e8a1cf2456c43911861c1c456875310ca2292456c38707860f241e38a71269e1a4443f88b48e7b10e4461873d074621a60dd88a48e7b2fe431883c3078a0f1c39e8651104a123c407880308ea22ba412c4390946230a2e4c5c911421c141e483c5104a04ec28945c98b92))) (q (ReplayFast.packedGroup 6 0x1d14a6583b31512074436895ca8d971b2c0e848a1870e52a4492812c913b196c8fa468b8d1603c426448978c86190401348958cb609ca144d129051121fe13d93ea90d313c422c48658af215f4640484f87aa11da060c383018121161959270906f47e442548238ec21f3a40fcaed060e2b7240ec2191c3d206656581ef15d91ffe31c863b16ed1fc632894648ecb1c348c745af81e6008a002c765000a16ba3b2c0050ec91f3e00288368f3b00143f84761800a1d823c0c0f901f630120edc5790d32076a3b3d2e72342440239ed0ed0e0a25bc8dd473986e2236a38cc74d277917fe1bc93948b930e8c3a68a42850b446412585ff050a091a2dbc83b220e1a7a2d2c391020515ee1d189688a231d349ce44e98d32348a270c63f28564cb435b44958cba126c9b844398eae4ef21e4c6bd0d221bfa0f1c1e325e235221e3c3272b4109763e487b5071607bc12e43c5812645ea005c38507d23d5c2f68724800b00140da800a84c70a1442741c38dae1bf208ec6d70d9a009a005c43904c610e400589e7078a10e40e18a050e0e00141e483c70b0204743eb88711112511441d897f126211f61bb938c878b54f44ff400b800a10e4005847c823b10e40e18caf1409002e0028439078a259c080857b03862814005869913fe1d4c08e43c588720cac002857b0386281438383c9078e0dd43eb888923aa0f1223ec1b1118510066da94388787190c39541c38872070c131c9a7036600120e1c74d023b001421c81b1273a230a05cc65b0732098a005c3c3079232bc97e40058872002c482800507920f1c08e89e7038627fc3828579080227cc29785311382230c3ec887108fa2814631846712fe259c191827d06fe0454632818d03264bcc09f80b9011511f621c800b120a04744f38005080227cc29888c3118a269c1e383c9038627fc2bc87050fb221c4a98863913a1100621c800b0802230c23e8a05123206dc4d3447d801610e408e89e7038627fc2bc88a2880310e4005811d13ce070c4ff85790e0a0f241e384011a8e259a200c4390016139c48243c59782251a0e1c439001604744f38905000a0f0c1e483c5078e274424a85d7080227cc29888c308fa2814a548745118a259c5388bf90386269c35186ab0fb236341da919312fe04ec1828d071aee060c5b7447d8872002c08e89e7000a10044f985311186125448283c9078e1c1c3eb888917761cbc6a986590d7a25fc4a38323226a2dbc17e86a48803002c21c89d108021d144b28a048803047424a800b087227444f38905038645346578a0518ea281c1d48651128e032413941c397f218c4538869107860f241e38801103211f427480a901ea06aa08ec00b087204744ff89d1038624142c58e991206269a0e1c00b087204744ff81c301521c1421c800b120a0f0c1e483c7017e274444b87fe838710e400589050b16070c8a089a68387002c21c8905022e207208ec439001624141c3953d124a269c47e8a04820754d434f400b8016165c002400b8016040c46f880f023a24440e181bb11c9070e00583a307920f1c3ea870512d2242a08ec7070e71040e00586510cae196c48888d703762394081890b0e0a128c00583c9078e1f543eb880f10f61cf403580c523ca234a081c00b037623943a493768017040c383811d0016070c4f5856f0e72203c4eb849b0cae16920e1c103023a00140e1840110ca266429d88a488034edc89a80a916de03d41c3858d277e15a43a9863126f6100429d896112f61f2c4964401913a22843e588948387047400281c316de44d420084e10d4a1d4c1958087282a16da200c1c30b1a441489a8b6f02b2047400283c3078a4edc35285d7010e05140c8832b262a25144aa89210a72075c4c684011f01070e4328103823a002c00281c3020627bc29d85390a5a233c4e289f90a2216dc0dd89428a2310045b786a52269040e002800b023a070c28881030b8b1d145038bf90c1e1712081c1bb020613822e2c745140e18941d545118e8a16da081c1030a2116de5fc83c3078a44d47a99070838b0d1c89a41c3941627ac29681bb11d504760058005023a070c50581c51192339442241c58a6a06dc47541c3870e2494a9e89b52852246a08ec00b023a54f44b28865132504760e18ce510ca26ba005c005001604740e245118a2214ec29a89ef12322782288c8cf116a246429688ba838b07141bc83c3078a16640dc88cf12321d3445d937b0a6609d4450815102763cb479b843d1e7d07160dc8868823b002c002811d038a339448741c5823a06ec0e244e3a38213a20e2c10313ba24644c9410389c223144fc852d13dd002e002800b09c6144429685350ae6166408188650389040e0818cba838b26644c99161038a2482288c5350ae622bc2cc810289c7273408ec599023913864cf852d1331002e00585730e0a0f241e384e1034e4e1c1af869128121c5a270c00b000a138c27044e7822a4a646328347028a021c0c544e38a7215cc2cc82750126138c2738115253231940c58145068d139e2b9870507920f1c3ec887108ce06ec4aa44e38e0a0f241e384e30fb20f0c1e3880110e2119c9f1895c89c70c94ad344e18ae61c1400283c307920f1c2cc87d910024f8c4e4400b8372002a0e2c63f11b1002e00588af023b15cc081c70507860f1c48483c9078e1f62005c49b115d) (q (ReplayFast.packedGroup 6 0xa241b687729b074f4c4204d7f874a473a6bbc7df0f8d176e1c180bf223219142e8c383044e02fc4c94285844e17420d5c3a5032a0e0c11380bf039a174414281a3000e013c06687850bb50486a8981aa821f04840878d6f81960334011427984f20a6a142c3a5032a0e0c11380bf050a11fa6b5c3d527e1355618e834e9aa3089c6784d4b86f243748ef8346980b02fc1564773818a1dca4e3cc051232271a3dec8150f79352632d87389a8f06e40da8a1a98c712a469187b12871271e4e38d4718c606e45224d47938e06e45494c638372271c0da8a1b18c64edc5188d41843a31c632c80c923d1318e0dc89c7036a286c6028a911782220c876806b146202fcabc86c71516119c52b8c710c62128c6d249c7938e318c0dc8a4e98c7271c0dc81b51422318c89a93b70152289c69ec63d1a6f4eb49ab86b698c7271c0dc8a4d18c629945134c638372271c52681b5142255e452383d98c7212a4383857108ba4eb4441880321da0f624e3c1b9092a12a44e38c63276e45d451d4c63837212542548aa71a6e318c51d4d378372125455389c72af22a6c31c84a90ae20324640880f0eda200c876884727e246e426c859a9a4715c49c84c638cb6318a4e3cc050372340c32c8bc1110e1db4691837b0cd209cc062875326f6271a691c1b91a0606d451184a91a2318e46d249ed895227b24e3d46d138d341e0eb8b529a0706d45124cfb894a166a678c379017e1744aba86c685bb0c3c16e4ceda30a1f3a675c0a921b93376308930499b356ec06c4cd38c7218f451c4b598c7218f45ac4cd1869252620f0c02b112e0944127822b169a07840134205840a148a640c2730cae196c5274a0b86c60d9c5bd46d7893a3202340c3850d01100e36b84029387065ca96425d861609720a9c18502a500762f5801c925b282ca3642b7856e24b2457c745115d13ae1cf84ea872f14c44e14139872e04e2131c6cf04c517261ba85c8855b49c411383a12b860ddc156496b8e8a33b216dc70512d50b2e38382ca8003104c000413982720b6a440c58311010d3e1be834e9873126c24f8c38980b128c6024913893629ca1ecd3f1122646e2091c0bf02450f5e1ec83d710453326114822b08c932ee610942b16a132be3a28a069903196c6404caba37211d42698d2c990318f433c4c058376301263fc3632379318e1b88854980b301465c81b92b0e290453d80c914e6117431c865b04e6203c3b6880321da211c23a942b2372166c51684d92af229d260bc3732acd301660281b917c9301638487450b26281c65c858d226a2dbc5b692e112c222825f2ca731482125453e46b38c722e420f5cd450d66009a025c1eb009e012c0d54b498dda14a2576c6ed24652a2637685268d371a6c7f74a43911a51b2505d15924b60bb42944a0984163d8a502c04707e127fe8c38d11049927ee5a6824a93f318943028664858b179c162420b9f5a082c807471f8e3e190499542ad855a092a4fbd15928da238e0a388e291e712f447949f382ce3ce24f7c5df29a927ae1a880f31699199e90d8666841f083c7d649e78b26517a4f0c229014d277638e894e92b3011c02184f48ccf256433346dd80da01c49dd44c389861b72102c2050a49275e12889930c8924be0a48cf08dbb1b7449746cd9eca3ebc10590188d031b3434049d18c1e39c24e6d4db04a1245eadc89cd09b2136c48b92eb1ee638b41068fb6939b389c7f1820d1f5d245e6f68ecb041a3b22392cfbb2052082c7b846fd8e4a245c37e49a78aa2153c738481d832613c422a46818dae1ba44e642099ec61a0471a82091f791a061098e168c1b269c340860c8fdb1fb440e8e3f04223f1a4e6c8970e49272696885228f271e4c8e249c58b624a524e0c3210dda26fe8cb93e69373389c0b58df88f0b065c3c249b5a64a093a4d9c6b1136526be2b985711521269e3408e1885130e841bb91e513720a248949127238e2d22144c3a1044e52b48f2801b0511100e201806d0a51267e37584549333154449d93930a45264e12885eb049526360fc814b2475262621b842b1c85261629c8c7e92ff306c60c83d5182d25ee228804708ad25e694c83290115256e1f485ed12b525ce25e852300f648424b8c45d093612424b7c4bd0b120e143568997263e46924b6c5750ade2be24b4d2dd049d259e023920e92cb42ec33690c092c3065ca52495d808e01440c543c3870a1aac1e149598456094247dc70b044e23ea4aac6392a61254e8c385e31c05253e128824f009e2d32039c07322c918ae3158947814611924a2c5391acd250eadf916b12bd24c64988d5e927715449604931a7be4e1a40ec81d0fd924b6003947e924f2d34053491b923629bc1828a609243187430f802692370c341898be4922f1b3444b4911a2d64bdc89548db828a236a487c283122d242e6258c4508ce2fa2484c6e914e124160f782d692071c1431c846711fb359c478c87110f2201c475c45d28d211d2472c02327961bb404548df894a469a46dc141004512561cc80c90929022e011808b2711171636985c50a512366125824f0bbe4c8a46bc36d2ad1224e1848892911f223c35b48d39782196487c42ab85564bec65f85b519a5233e00d800f02592326550853b1929230e32b862c91770e149a748b5900611e2457d4cb020922b608295ca914b0d941b08adc9147) (ReplayFast.packedGroup 6 0x1d4499f88bb0366289450f8a1d0e0e1174a6485772a9d18960d98a1085cb06cc511413182621c4432580ab05ca29cc518863b0366286c2c38625092e50c4549874b13064cfc53381510dae2a32312c711141628c431d8587071e4f6c54994c90cae222c4ba87710af22a2c69393fd14ad0cbe32c897485cb02ac098857d0e22334c1728a2d065e189450b432f945a161ca15887121ce4eb4a178a7c85cb04c405582e5065e15f44aa887121ce0d9c0d98a11093a532442a87f114490cbe098857d12aa21c487380ab2992161c3888cd3071e0cbca178a3a865f15f44aa887d0ee221e442d88070d3e0cbc24b84ad0a4313ec33e432f8b0e4f6c5fb80a903520dfc1888a6085cb0b942be871119a61964179898114590bce1b3956885cb15f43888cd3180628b453e837105ca0bcc50b413181560cbc0988a731462291454887090366286c0ca8387226a2dbc05480f50ea216b419e95d317f216e452b95290d221aac351863101da509c6398305074a299a098c0ab0a4204c453d8cd31589091e2bb845d0932213a098c0ab0b0a1484383832f0ec228b4520863d08ba12743a885ad02624cfc5298a1714ee0da42bf80b1048e4b5c23d8a750962202c3568791160a13da3b0c5850a421c1c0d98761141e0e1c89a80a90ea20cf499f914b146628d431885770966117424e92d68ec32bd4290c32f0a42192c5538a4d19a61d2c4c190f702a229b454f86d782763d32290c5211a4a29f2290c5211a4a28ea290c1b30a42349451245218c7a1c240ca8387226a2dbc05480f51a4a293c3a885ad067a574c2dc8a612a521a4435586a301da509c63983a512350cbe1978a31152208746928c7115250cbe197839b8736124632c845d093a1242197c32f018e28ea197cd2514f628e40d98a2305cb161c9ed849722e90ab622e8499101909e60a88f1e848f4cf42598520815702ac1198377151e0b941d0822724e230141818a210afe50ec551863906e623441a9887710f21f144038bf70152067489e82ad049629740ea8279048d0b960558a8f1496117424e86d71546196c24e863910aa19e4199832f06da215c52e87b521c60b9236bca4b0af62a941cd865b09230324316423384662a3c51b863d01561244510857f06de02c45fb880710f250ec6118aa2892312445528a8f146e18f424e86570dae2a8c2be837121e11b5e05582330ea62c62248c0ab151e28dc31e857b154615f42488a210c4b02c425dcbf7100e21e48e24491846602ac1fcc74d16310bce05894390f621f7c5fb42e5a78e29aa119ca8f149628dc063c49d22e902be3a482e4815721ac05780ab14f22a3c1c180bf276e34cc0d191191b1a176c2a788710b861894873838f018e4f3c55240c7850a23ec2e0919d05e61e8a057ca79149602ac54780af18062a8a057d3b710d502ae53c8a8f146e18f436b823314f228dc1b18a8f0c7a22fc435845d093a1e145518d8d0afa2d6c42a887110f219443298655229a201c42d916917ee11d454e80af0156453c25d84b907f21f3c24880c70ec11e163a28da08daf2b145524233949629e451b8363151e18f443582330f562a92119ca37149629e4547863d0466363443c885b0dad08ce3858a4b06c652a41c3913516da2dbc3a28bf914e2297405488a101ea08cc34894390f0a1eb41d387c511ea29aa3d5d5690f5655045514dad94762a9c5308a25184a2a6a6d4c58309ed366e6cd84049b470dfc6d8810d068e06a26d0c3a9032a0e1c5b78b6d0b720eac45080ed238d1cae3aa937682631d442c28387067a04c453a9135267e29f42bb80a914ee117424e870725b11ae61c2872b0d72523a6cfd075215e10b472c4d9da2f6467cac14d9b99be365a6ccd07d210e142c795490f844e0e944874d3bab361d6c69d4d978c1e45ac13842c5936a0d4416248fb832a0e0c47d4d918e9643da6c7c6d30b5130ce1b38c32982f305c9d64d8d95463e5453c4d89962a18ec55943fb8c7601ac8fc889087f30fe41fd882299a3448403543bb845a008a172c3a307760b9258cc379269924f68c9873119ba261a3c0c37926f1177666885dc8d1b128c31e888e85cb0de41d181950e161d245fc8b6f226a4ddc59985b9243608cc49e835d05ca1a3207fc78115ba03fc58c43d787260f5a4b5c37d0e161d143578cef299619044b54d5586ee4e526a8c3772a2d351e1b081d7298e0ce414d49058f0a04b22a3c6af0a8d0f5e187890481d303a41eb4d2d896634b268bd485108104861b4831503ae224411d80a906720482602cc051aa1340e1bc938c92270a2448981b9037629ca1adc1cd06b635524e3c36306c22d12489c91306f20a240dc89c70742232c66583271522295c6a895591462192c5fd49138512351a1ecc1d704750a264e382891406271c1448593037606e42b883d91972244c53d870508ba45a436986510cbe176c516806b10e245343ec8d17091d0f6648c8289837606e414483d9197229f49db9135145a18f431fc0a91a6d0f664e383a119960a260dd81b9051232e453e8a7b0c7e29ecabc83d914e918fe5328a2c8513271c1d081b90512232c1bc83271aa2192caac8d031b1218fc6c38c3b14c1362652f8cd31875361ea09942a9a0728ec51c8a2906da1dcea098c22851306d42ca8d0314460e74254863905122994205428986a60ddc1e3938d1426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c1c794050366552a39bc677044e27c41a9870b0fb6137c1b38c2310fa1dc4361c38f03664ff456f4677871e1cdc1b3857d280a06cc33b94cd1a02552a33bc30306ce1b0c36a8c2310f2216c6998383174e02fc2a781a30e7e194442a8677092e129c30c827510d21bfa39bc38f17b61cdc1b2c775186a4fa41b287e10f92137c6998d01182209ec16c82d70d7a04cc09d893b19391cde3ce831103661cda3cecbdb071e0d943f2885b09be34cc2a7873f0ca2127433c4365a37a4ff41b28c111a022c9a39fc3a72a311b0e6018acc89bf06cc59341cb806e02ac92581cb19420d9c2be8c2310fa1dc41b3838f036650149fe8b2906060c2c60987f1186d072e0e5803724962e342be953110fa1dc443c8807071e02ac0d98ab917ee4ff40548c651695072e1c780ab006e492c1b181cb09be06cc36187e30d3e1dd42be953110f2201c5fb80a906161cfa3bac30b18691b0e40190ed18461dd46088c65220a117424e80a90ada11ea342cc651322569ca4e80b50beb021c01144df86c60a2ca66869f0fc645143e1880321da308ca2688911a8e02a405880f50eea48840d28c970ada137c24e93f083970d8c1c780ab006e492c32582c90daa40bc0d987cf0e0a15f4a98887110f221f4403885b0ee21a7c22e849d27e21f6442a867d229e1a142fa8653042a1b0c6c0886703961e723f8c27d29891f3e191924b0c961cdc3d6c28b03ae0c447bc8765a62a49140c9473f97c231945774737964e30446328827130d1a260638ab8806f00dc34493b70dfb06cc59441c383861bf2395cd3506521c8e049884c8d131a2436bc3a90e8a1c8a0f0c3a9044e0e1426e80cd08b6243c3b281e103f619842e04689a76e02ac0aa868903662b321dac52912760ed48a54689a3661d1445d81b316362bbc2bb845d093a196c064889521fe205c3b6833b0f3620cc0d7923f096204cc6348b2082ab1d141c286d5232605548a5929119ad0a7e0648894806f02ac0d9829f006e2ae45c783a90f9d00de14f849d08ba18f401b8b290b1a44d488294290152304c64c857708f6100640587b3112100de1d4874504c60eac200803715bd10063a28c790d5e0ca4677854f286e518a01bc74504c60ea41d58aef14062c8409d849d08ba100458d8589124a3b643568343006e031406680cb1b56030c58484f909ee0f8c36b403785620a2c1d483631502075c7b184af0d1200dc1f1873704ee080c03c8e8f1e0a123477f4689860a09ec27c84f301ea156414d873f0f821af43e4883c8803127422e84b30aee0c1413d863d06c6075c34487ad0f621f143ef829d08020a6a344c1d70aee18f41b1823b067620d441987c5100e351ca26840189be11d21d5c1950b1a2dbc88283870b7229c41d581070d110a7e24e845d053e2f745c783630c7a1cac594857f0162100423d472b8c7a44d4a1480a9193250e42bb8db8853f06cc24e845d053e2ae459d9429071e196c0648b81112a43fc2bb88170eda0cec3cd8833035e12cc09985c5170d0a7e1b1863d0e8a031c566858d226a2dbc88294290e5629c405480f517362f445d495370d2215dc13d829f1aee2fda3e7c1950b1a2dbc8828387020e1d1413185b914e20eac344c689238d1eae09981908f1b129c9e4410982120464011472b8b722fe490d91928e47228c2a794630e7e197c457472183a2518a131d4590daa464c19185590a9e198432f8263004e1aac95787228d1f154432088970e4222bc34746d78982008a343cb6301622bf2316cbef04360e046bf443982762852055c6d7015504c61b9897481571a1c09880ab0c5a4f044ab8a2515261cac553878d101e10e43d1ca4f019232023c6d0ed11a11cae2c78cc08c5b18b448c8a928c5b163c395862d07421d5c9a289190aca2c646d6462d923218b2395c72b275618b63168a3a8ec30db41b98a128d0f1a1c36bc1310156267413a86570942186c53446b58cae2602343c13101561a1c1bb895715421d5c4ce847d26ba4ef41de827502a229bc527834b0276186c0f78f171e1635a44e64687826202ac4ce82750d0e2a345498a3107ea4eac2c88d05276217243258a91268a4dd450d8a57025618ec54581011dd51a1e4ce82750d0e2a8451d86b5094e18e41fa91750e22293c3258d9b20091a1e4ce827527561a1c2c88d05276217243258651268a4dd409586d70e0a15f48f3849719a61d843c687cf0f561e8c51a47cf952a2fdc8f782ac8f5715f43828c2514b61e8e2598d6c8f1b02c40ce8a3507ea3baa3b0ca1f143a0ab4259845d123d1b5e5118a391532297c24e8cd30f191ad651d8aa70e5618b624e9175149d0b96a43942a826302ac17281308c4b117432b8bc2899f0d9c35a42e5a7820b943128a73142e15f431c8373099e1ca453e44cf85ca4f043128a1706e629cc31c857d0e0a16443a58983267229d422e849d220612b413a83d527e2200440588070fb21e4443c84b3280229dc26b8699099e1b4c99f819f14a626644ad931a8c4b0b949e0876106ce4f04611887121ce18940d994c9144918969e085910e964ce431c857d0366287422e8c030c4a2d6c87b84b3143d0b961728a7314f6349453e839d0b0a4f0450b845d093a195c31680c5035a032452084dd0ea216b499f88bb14a604ac0a88a7502023b0a172d3c105ca1b5c3b0c1b314351b5e69285852782) (ReplayFast.packedGroup 6 0x2a444893d30f510f2e19a8a791d021e140e5c33516c6072c62443b597ba07bc61b43ad9fca4c447ae43ab875a05d2042c40f01090a8e2dd86611159048609081d705450cd60db83ad006d0a8e65682a28667129c67f4301a4620c02025c3870b1a50f402542f390260ab2017c34906a20a0401741f1a67a04043c54037815600dc02981f08543089c4f841f1991a07c41508c011a020f32150cc49071e0f348b08c83062224320f9c31b0fe107c662483cd071e492c0f88c2b191a2de40f98c0106ce44142b6830b280907ce1b383050b6e24341d88b1319061f8c6359145015222420f8cc492496192c19181f10fe20f320f8cb790f5a3002029c037189202ac1c783cd16de4edc5d680f516f230044e381c518560c1413d83b10fc61f0c9dc4037806e014c0f88c5d01561dcc1b6837306e22fbc57e8d0116c507c601b8053015607c4396875903e6089c4f884df0afa18e44aa835310fa1dc4361837d1ae635fc3ba41f3a4962b120f8c03700a602ac0f982a1036607c2150c3911a6634042b682a106ce18e4ab4940506222e6a150c39117b63044a088bc083e71cb43ac864b249640c20f8cb2705e62b3208ec6390e51014e01b80ab00a60ccc0f98657073a0a8411393b715fa15fc1c28bbb1106221c42d81f118ae047419a8c510b12265c35c896f0216046c9e6824b016e239445d411d844e0e14357832925324c9c1b79119132618c4320811d0dfe1864a01436f816e00ac46d808703210cd63e18789183e2fbca66836b04f64cec080936c83e3307c0f88c510e56307c5f794cd117107c622e81f086670ccc5b1863d066a307c1d58afd0d0e195c1b7857f073a18f45dd912f1106129c3c49145187e067c448809301ea56345f743aba26a2dbc5d680a901ea1f2c5f7433596c618f419181c515fa1a1c2bf836f066a1ea43d890e70ede1cbc0cf86bd01ea151c5f7933d18a21ab40c984f91a321bfa19ac3530e122244316823e86672d8c5da821d0cb218f46d291e9092e129c0628933187d07ce1cd8bb480a700dc02980aa83e31c1c25993532969014e02981f303e24edc0d983910542552a0f8c227070a4edc1c881b305422bbc0f88b21093a195c9f78ac514d20d84318861b15be093488c827503ba02dc4bc41f1aa8a0cc40f842a1844613720f9c1f300a507c61c887e680a7014c1c88bad038a5334a9a869f03e20ec20e2cb6f020e071404381c32269094e18593ee83870c8c0e1423d84f60c14aa240538366014a0f9d3b703e5088e062862483e70e440d98491159907c61b08b4a8387209c0c84155870a070a029c3cb158900de055803718be08f40aa8c5d0afa18e422e849d06a607c45da8227075227c457e837303e6307c111805306060ca45f78253054203143c1916918ae1e4c91f42a1a95a036403c80a917ee062c613880a84c31e440cf425384f60e541d482270b8209b432880c504e6203c40b87c30f3625340d7923f18a204cc6a18c568447307c1d48227010e023404994ad187e244406280cb1b56315c36988db0a51014e62e863906a607c45da822713e22bf41b9857d08ba12740f98223089e098402980a917ee202c3c8825280a748f407080d900a612bc8da860b08a909861d4870b0b82562c330865f0bca328c112c5cd0325088e60f82a10bd6177c2f4958b007a48f422a84ae83e7127422e86390afa1b5419181cd05fa2fbc19a950518a221c443c89bb229a201c62b8bf7015207cc0498c3f095e0fd441280dc83e70364065829683e3268c073c0c90cb6127422e86390afa1c141cc827321fe203c40b83330446089440190ed0faa1e6c3df8bf727e250040d782610072176434180e703e207cc41142a187523174322865f07c245a406280cd0196315c14b923f18a234b43ca4299912a45b4a824253a926067a0aac0ab006e08f462f838502aa307c22e849d0e8a532c1ca86d7176a196c0648493102e1e6c91f81af18ae04cc65786d303c316f41da41df870a089c126911907521c2c9b381df1886198432f85fd0aae0a620aac1e102a908f662f8b630c7a094c62e87050afa0dc411e82a115fa1a1c22e849d1ada2fdc542880b0f221ecc0cf84d7112231443958bee8543307c62e845d093a0a845f7832918ca02a454286910d090a8624e845d072a15f4382863d04f60a846b68a8509621a4434c920118a10a861b8857d0e0a18f40548c6b18a21a64a00887110ee21e43ec87d30f8a201c11b89df054108f65b18c5d06e215f431e845d093a0c8c1d58afd0d0e2fdc542880b0d221e443d9819f047a224407a81d505862fba1d5c32316c60dc43f88bef066a31441b2cc6b022e209c0c643358daa11742be87050d32500443887d916e612c462b8593028e149a129cc5f04a6098c1d48b630c7a1d141d58afd0d0e15fc1b78bf710161e443d9819f01ea22445f78c790d5e0ca4677917d0a9e0b0c2f5872084c71d14131425396c6072e0638bb4806f02ac01b81cb0cee094c31c8ca084bb097418587e12379094e31c8253044e27c426f42538c722f6c1c683650c722f6c31884df071a34cc1c18d01017e153c60881a306c24ff418880f50fc21f8c3da87c3074e1b54191873f0ca20cd414d81d504a6086ca75926c8cef19dc3ce822713e21bf23cecca118062f7239bc87308a919de33b822713e21cdc26f857d0eeb)) (q (ReplayFast.packedGroup 6 0x1ed453e4805837206d450f43c987461592144c1550792088c0dc81b50512438c4028d01223a0e8c59288190192234a402ca1f276e2a3454f84a90c7217246d28aa0851306e40da82890466201455b8d49164520161928375223a0d24a604289946a031c54641558792088c4128289064a0dd448c8155100a09141db834906964e6c4a0948d0512290c3d881b50ae212a424a8835963e2cac579863903de3ea47d38faf09b613647648fb721de0aec437480585120c943d881b51232055440284951579201614487b1100905560aa8288904b0f241118913036a0dd448c8825162e19641228ae903de290c3348fb4904b0c943d8482389461cd48d38133101b27f413a4805836a35043f8cd4916551f2e4c28c9a8f634a6408a8c65016a02ec1a388db010e06220aac3250ea61abc0aa82328ed31da403545f5811a17d23d6c09b03211e2600482748c0f087441b806a806b00d43038c768e2706e45464205a2ae08121e4c3c904461c4c3c486b583761ad23c4c1bb188e14ec62c95870952340463280350c722d840548c4f043a0dc45a18b6b09b2526a389c1bb0d6a1abc5d694a9197e06e429d8aa10c621eb454646b5836a2bea248c08d00450f260dd822312260f2427381b515fe23842ca80e707990f260da891306520e642ca86af07921ad41e6849116010cbe31d8371065d1ad63a28ce68a7706e453b43c9975a244a111c11903762e4c0da8abf172e14ec4628b9f073a0f2405f8ba704450f2608c853b036a2afc0dd8b93118a2e7c5cb8ce52b2a2cb431e85bf0d6a2e7208cc53b0f620dd42e481b50f96340423e8ad1158244741a4894115920464565836f9aa61afc09d878882331f2c68081b50f620dd488e834912822b24194939b06961724568839d100a20342b98ac7291a18e408c82750a72237c1ea8841108641fc87390ed138a1cbc38992730791046694c85c91a022b44194809311f204641b78223844603623e5c7b10b9206d440685730f962aa456883710f711f2e0d087b10b92201440685730652045427387f111f209d441187cb0a6615cc25587ed0b36345c59747cb979a12a43e5482396722f3c409c5390fd9203640287b10b920ca45ef81b5159e339468084e70fe22f2cada8bd7175612a46a98d23111120162df87b1865220143d881bb036a2ee45618d0109ce1fc45988baf17660b945d04805900a06ec0da8ac3006a34042738bb116622ebc3678bb2900b06ec0da8bb729522b0a347cacf2a7a2b22320c6af0e8a31e44b58cef2996153c1a486410d1e041437d86050e751fb62b9806b09564e5a3d8c1bb036a2edc5d68ac28a7714ec0dc8a3c8a771fb40dc8913148a29242b884a9036a17245088a4f1a4e14ec2cd88411a06439c3d847ed837206ec52047cb967e2f7c3e58bd48fcf21d4922958a8f9f1d8c98887ec8f9714b44fa47c395fe352455747bf9716352464f47b79082210c87390ed1aa632ec60c47b593da28b229ac5350a5a2a6a3d9cadd0a5a2b6a3d8cd53147d14ee3d885350a762f3a3d8ca470a5a29222a4c54921fd1eb62548cfc8f3b20844f247938a061f623c5c4a313411e2699885148d9f14b445e44bf8d9e12fa024c049008603623c2c72d0eeb192c7b44773846a3b5200ac59322d21b4c330897300291cf609d86bf05c11cd61cc93988e5b0de4aac45af811a061c2d743ad875a3d7430c9245261a562a395c4670d320404896472186d64e0a35dc6bb06da1c14a93471fa46a493237ec3a70daa0c8c361c13f29fd1aee3db828e85b706cc56f428f81922272146c21d0c761c14147828d05b62e8a147c70516a60a3ca5b823a8d731cf43f146858d121a1234ec013001e055a344c6891312367a344c425086210cc72346879cb23f2c20f8e4c8d0b391472b468380a20fb22dec5bd25921aea26bc0112455072e04780890045014e05e9172806f135ca1d803709ae4edc029953f02b215ecab281cb03622bbc5898659026a032413991712b8919de00781268c5b056443540a58ad61c7c05245fd999215aa26bc05302b2135c4354143828604fc01545dda5d607a4046819280a702ac2df80528b833ed49998eaa85b309ec39a91e105b116de2d8912723a5104620882748b1301e40c845478b121ae226bd3b7006d12d625a88228933032c53f43cb962612645844335a3fa491406c40afa942254201bc0af0b7e00da057c0af006e08ce193837b0d3a1abc2ee41cb83622b32057c037287602bc11980370396102c59d8b8f16de2db432c953f16ae04d40f7953d0ea647b446793af03fa3c320e5c233036202bc19a83cb2a06072a1e5cacd15be2ca49bf8aee83970cd4119803716de44d45b6804b016a54f43a991ed119e4ebc0e580cf026a3c1474880c92a990cd6a9f803683972ea40638c2a815f08cc01b80af03622b343448b1280af0c8c913403780ae056401b41218646064202bc33514f22d8c74091350152312431e83cb18be015c0908d2718a215dc52a8bf6824329e460f8c5f189218f489a80a90b1a2fbc4ea8c5702421ab425e84f3093a4eb41e988b51105048653c8bef226a02a4624863d06d20c245b780f518a215dc5fb880510161f143d9812080af0cd453c8e81070e16340ca81cb074a135c13e95ab238e0ac432480570bd623ba26bc33514f23a045f783cb18be2d8c624863d226a) (q (ReplayFast.packedGroup 6 0xe1c04546a3a47a4f5a2c6c571094a0f5429c92531006206c68d438796de041c5b693cb11ca2422155c1171abe488402680b51262236c46042a38a5a3022131c58d0e8a0e1c39386ab0d461c2c0ca826307520a8c63982ab16dd19f631d8c9086cb0c8c1b2449f893e251214ec307053909de0da82768ba70644075812e84ef09dc0dd85d315ee2abc0638ac308ba15c4062867d11922bfc4388705117a45343ec897104e6140432891690d6919f613b81bb0ba62bdc557863d00122b543a287728ba72bdc0628b01073a18922cbc27b060e51522a4c39d11850a3e30d876884ef06ec2ca8175036a1e3414781bb036a0024360859502ea3f042a4827715fe232443c8807075218f42cb859927e20f4c0eb87390ed2360432886190856086c8b4873684ef15240dd828f0ba619f413a8093075206d400486c10b2a05d413189250e8a280c57283431db21ad409d82b11502075c1838f091efe465c13b9243135119f62998a030d6915262ca88ee851f06ec0da80090b2a05d47e0828f036a15c43608549075212a42b8859b108e216c4218803228a22f457f863d06d24fc41e981d70cfa19e411d86190c36194410d8a030e6f09d413b80930e6d15260da801e851f2b0c10e83990946196c14780c90a911ede9d68b248ba7174c1ce859511a605d200fc01f1115174e2ca8175037606d42e9878d9586031c7e0428f873250743de828e8ba706ec0da8b0115f20024360859502ea25b47e084a90ba614b435a91691406194439c8afe8ba7359c2cd8aff1082280c3a285d30d691e2e1888ca88df702a412346cfa79e2b8a360c1bb036a2b52358c32305fa0e9436180228d27045c2c5920109ea1ac4157468d96ba18e45b245eb881a267a28acf3d216e142484b44e1aa0a126e0358ab288bf2df422f8bcc88f31bec568446186d2318a119c23317a90cc61988c8888bf3524648433197ae27b45c44233970a352464d41f38a5a28020e0c52d1acd047e456941c801300242ba856f0ae2047c0dc8a1b1a4e2a2a08fc1bb034200242b69105235e08cc4b640e980d6316201ad257242e1152004c1b5037206ec2f5811f001228b450b8a7b1a4e244c24d8a728013047c0dd80091a4e00d40748b5f188a50ac273862310f6313c13a88150a6633ea074c035001203a4311881304e9046645e8c4681d300d40048c650152349c08f81bb051624745ae81f309ce2d445b088ad027612cc38284a90c72166c69192d71082210c43d846108be43ac4108803184646e491f85150a261e3423c83310d2623fc360806301d100d60048c650152047c2f581bb16ca312c19484e7006a1a32004c1bb036a047c0d08af9065217ac57f859502ea0024035881310f609d440a8119113a1e2c57d4119837606d408f85eb05161f0c08c411f8b9200262f581bb0372002408f8d27038228b45398a7b1226126eac988bc8383047c69380090bd606ec0e081f309ce126c5af8c4518a6306c1728c4e8937047c2f580090382139c0f98c65015206ec367874909c21edc296836f0b36126c60c44e189c2311a3a4cb5106de2d82367cc2106de31620e0cd27037631845b38c4d18aa139c3678c5a823f06ec0da80090b2a05d42f58aff06e21ee4580400985160dd419387490bd607041938d270516045436390e911f204641448275023e14cc00480a90fe2326c3038b848fe302a432587f10c0e508464847f18d662df446f88b10f1907061ba828b064e07043a4d1d50ad107062f581b5051643a40d0811903822ad458f832f1639070614590e902320a242f592e303811cee99b8bc119a22c5237dc7f1157907060da86af0df622d40e08af28df714b40da836f165622f458b46af957a0dbc55645eb8bd652a42f58749070206ec0da859510d61abc63c89250e8a218c43483290a9e2be46738fc115ca2bec254813b0a5a166c42088210a2a1af437d92430e751d261458b330e920c949bb85688bd706ec0dc823311ea2eb46938a7d122629d42f5853b06de298a477c175037606d447748f5837606d4119859502ea23be580839d11a73f0431e8d14919301ac57f48bf98b204ec61048b580d62bc2457c7ff17111ace3598b7c915b2d7c2968b6091470ca46a286d322d2198432f81d103d652f437f48a1988e14b4622489d9a8a1b4c8b4935b03a1226e02693de912f48f4101860b08ad185691e86150405225678f90210a1640e229ac535119122461ce839514dd17ae3578cbf070209f418e82bf0bd60c7413e86af070249d2445d3ad160121be1c7839514c5185630a85288eb73f7c712821920051b2631c8bf68c67566c69d875b0d9218ca434c74519dd219e8bc9254909f107484c484d9cbe37fc2878e4e907b4f7493a43bb877652b241bcf390a1e423a3dac87304e209b489491270c1e24d21eec22706fa0f722b4c28904461ed441b81b50b9206e42b48a250cb22f0444190ed144601ac507847d1136285241bc3270f471d4c1df45698f6a17240dc84ff0ad2349c3d185990a5a564429a8d1115151e8e3da85690372172441b87a3135e50723d1c84121ce2f04420914d0b921e8a41bc9af1526007c5e042938526068a3dac1b909fe165465c8d270f6a26bc0dd8a7307a229d425981bb14f61c1425489ca8f6b32e4a5493b703761ed2412c5b50b621b8a40cca930a6a22f451d47b594e6) (ReplayFast.packedGroup 6 0x1cb4706440d806a0de419591d5118a1efc5ec42a39922031c5ef42918012158c11182910b323692148c2231a923052035c03501d223140e283790656475413b95db0c9655f40d3836904ea01ac146c39d0f72321499b8bd280d712ac1b487cb190e2f54382863b00d608741cc887d0fba1da41468d81052210ac8328d8b2085069e004856317fa302c111811f89523692074c1a7023e03a41b48035065624641e282a3235e06d458f87b916390a8e388837b23aa06d458f8aeb26fe1a3a0d3c1c50a72047c074803500120cac48c83c5034e576c47c89fd01ea0504097804f036a15bc1518a65070f35ec57842a39656171c57941a7806a0cac004837b0ea64754aa18a4304ea024c3b1411f81d2071401a811f034e06d4131806b10e2439c9d68511163d098e296846710e2439c28887b6834f06d458e852d1645047e074803506f60714004832b0ea64de4aa1811f03ae3dfc0da82750a66207a074c035001203a40d38919036a0dc42b987b915c5069e00481c5036a1eca074c1c501d200240d38035078a2464195800906f6475411181b515a602bc57140e98012098c01a832b166603a2131c2a3181d03a601a800906f64de407441c5806a071448c81c5006a0cac1c382630c961034004872d111a290c22f847503ae18ec7c944758c96075c7c98f75060e2d64616445f8c96158c82d8f93040e3f32131c387038a117c1e28475036a098c1ce849f0e7622f4563447588be00d419591d506860e840e283c5070e002423a809311f227f4ad79315295e18748da860c893f2bc49bf8ace88eb06d413a87ed1fc60c1c578426396562c7c1318af288bf0e1c00481a7036a22f456c4387838a00d41bd800906561d4c8ea954320be290c7cb82071f9d0cee0eb8784838b071431e803502320cec1c3864b00121cb40eb8f92870f0cec01a88c50012071408c833b006a10341c38222881b0de419591d4870f0e6445e933718290cee01a81c50232192c19d863d0e9a434a19dc1b50ae212a445e859b1b062caa0e2c035038a0cecabe838719120de4462832b191647541978bc6870f00d4abe8379070e3214462832b190e47541978bc4870f00d4462803511ce00d41bc832b23aa0e1c5d28c2f065e30b21c3c36f08bd0cee0e28277806a1e0401a8b6f226a1a94043800906f20cac3a991d50b7207fc3e741c5823200d40e28277036a2c3c195833b11f203d40f98b108677127c13a4277836a2c52131c69108cd08ee5918af116560dbc58e41c5801206d456c41a7836a2b82074c1b501d1047e19588f9012653cc0c880eb02ad04662df803481d32b8c56d8add06de2b4a01ac1bb006a09dc08c82ab16be2d740748b6500122d042338879100e21c438285710c7212a44758d66823300d40dd80e916ca2d742b88009168209dc31c84a92a0a21e443d8807102a166c456811718524882074c03503762d742b8827728522dbc5b6913516be03d408380a9016a1a942c6808704ea070c22e86b516be2d84456811f0e9212cc4208b6711ee1f62025c21d0b2d00d613b8035055606ec0e28009009603a45f5942b10f21ebc43890e706e212a40eb894b10aa2ec43289169094903a631e88bd285621e440388710e0a12a42b888ea8097012c13b8035055606ec629800917e20714074853904ea024c02b8c21072a0da4254863d0ae2075c08c8d1518c104662c986d3018e2edc8ce86510cf2215c42c9145100608ec19d88ea81d306ec0258277006a0aac62981c5095218f432585710012166c13188430a96200c23a84d309aa434477985d5023100d6025864b04ee07140dd800901d2045c0d3922106be02a48fe803518b20fec5f640358c7a02a425481190a6609d404988f903160e1c5b583d309f200d437986f51fae39a410890d6870f30ec5f84119917a3e4c0eb8bf081d306ec0e2804b0c7a15c41c38c4f18b203a43828119095223c21c3c1bb038a012c31e864b0ae20e1c6298705285612a445e887110f214cc403827508ba4fc43ec83d30a0a140c28085c51e9a40bc20690aa8b8b11743ec8503205e1bb404985eb032112969d68c54870f14b42598263838a012c31e864b0ae212a42cd88411b8a4e12025c277226a02a45b780f516da50a4004804b038a06ec05a86a5010e098c02b88db0b8a0644181838704ea12942c68beb18aa306c1b4827b0e0e0e740eb8f630536034c3e090e70fa61ccc397821d0ca21af45d893e704e1098e13b9135015250a400481c5037634f42eb82630e8a128c5fc86310d82031c5d946c18ae2031c5fb8bb1100614b492945d78ae2315462d863d095214b444741c5801206ec13b81c50bae1b0460c83c592be56fc02b806f148607ec1e246c185562fa46258c4512161a4634c88770f8a0a761b481d70539175e0dd81c5189609dc0048be9188e175c60c83650646311445081f31ace03d447c8c388baf06ec0e28c4b04ee00245f485d7022e488405483fa8baf311c09d8be9072a312c3829587188a242c45084b310e221ec6b387d721d612040d741c584ee2dbc89a86a5010e02d407a81bb285231142eb959716da00240258be906d2071460c827b0d22236c0c88303070e075c13a829b0a721f1c7c18e09102a10a42cd469183763114acb8c47114212cc0dd8277001204ec1b78c4d04c61d145d78a710e6a1a44a4a87948d6b)))) (q (q (ReplayFast.packedGroup 6 0x2a40dc81bb14e612441ee847907520adc516863d0ae22fdc00f81b9037629cc2ca886b07ba124423c83a9056e28b431e80090802294a15bc195003e089c05f8383050a11d40d182b714a5124600f81b9037629cc1ee859510d604645208a5308ea031c5164475803e4edc23a8a7a88f306e400f8595037621ac5398a7d0ae211e42498a7b0c7212440048a2d14a60da43944491803e0f740dc957903561242249c595003e21ac89a81bb037229cc9db8a2d0c7a18fc53e449194c60dbc53a4479803e06e40dd8be488eb007c05f83832af2068c53a80f503e50706489959106da06e40e0852d2ad2291a0e0c1b915160704548401f836a007a206c5610aa626ccad6434f896e12d218dc6e712750a8e06c824f011a07a214bcc451836313c22e8daa82170c6c1a74035a8ea036200fc01f006a042c0aacd010656232c1a58cf082170554085829703c2103400f8511052e0e6c5954297803e14442b8810b08ea1034567811d15a1077e248829682ab00d400f828915d2007c085832b0a22055423a866903bd08ee32c827b26fa1cf412c8a1883bf196c1838fe882ab11d4563410b806a007c1bb832b076e0d2428882a30ae211d4111840d051211e40aa894102162bac0ef823a88f30e6c571410b854600d400f837708ea144419583b7069205542068289128208ec31c939b0696523425485710446042c049819111560e6c41a42a388ea00d400f82890a220a8a085c4a3044611e42b984930216250409d8275094614cc3c4859b163e21041fa879c8927369457144799b4a2caa23ac035108a007a206c5bf003d0a8e1118ad915d22c5c459810a803f007c0dd8035276e02fc68082a122c234cc2b6838303460a8c07a854f0aa2103423a803522c20784254856d07360a7c63088170eda1e6c42387350b3604ccad986d3127511d62548bb712062ec2206c90b18962ebc622887103e643ac8738c4717823134369852702661cd2151cbe917e22fac11181df8c7212a422e829f101e200c8768caa803f06ec2068ac303be3f0400f8aff03c3541423a8870803f06ec2068ac31f8212a400f8571006a0e143a2892529962be414f88170eda1e6c42387350b3604cc296882315f60a8c0f08a06881b3f040dd801f006a11740ef84a90ae2165436b8aff0e0a18e4a82887110f221ec8a687d9100e205435b859b01521034062849312e21944280916915f511d68a6829e83bf00d40dd8ad51f82007c23a8aff03be2b0c47080e683bf0ca4385822707520a441a793671ade51d4a578190805f1c2c1d4829126ce077c6b786310c8600bc1a9910888eb0ca4320401f83762c041ce87071f8215c401a85951116007c441845d0c4a0e6c40187d5018a2b0c113840d01521c6c69b84cd0c6218e457c854715fd117e05b822705224a6401588db010e381c870440d81b219fc06e43dd922614ea199c57706650e1e1b5872a86630e945b441ab854206aa16ac9130e250a8e3768680852302f41ee428f86f247520aac4ff02a90a261bb8244846726bc05541a784462e6a08cc28b0ad1042e145828880af153c4cc4035823208cc04980350216015c67281b515662aec31c81a70a222af2119c1190c9600d402b8ce50216165425184af046606d45598abb0c721d3486042338232042c01a805719ca08cc00481b515562acc55e811d157508ce2ba85711565069e1ce86251a6e031467c410b836a00d419580572a7a069c00480930c9608cc085874d03c618ecaf08e688217042c1198d87006a015c67294130935042e1198057006a54f40d38093065623e408582d519ca00245718b1709c218ec43c880708f235bc67c86b68467015c01a953d034e024c19588f902160b54672828f04662caa147cb150c7a0e7439d8acf1ade18fc06c428d92523d8a131c61b2265069e0da827500ae00240f18009006a015c6728119034e098a13bc0d528e9069e19584ab0c361da41c383c5164614cc0d3426395c22b5c255828e8467144401a4205832201e48c8411b8326064408d810b1ade52ba0e2c63304e9069e0eb8f6480af015c0d38009168e00d40e28b8306da08145ba8379065623148ea8b852ad22cda102c057034e06d455a41c580ae069c0da82771569069e02b81a7040a071401a832b06f2475413b82330ade098c08ec36d0239098e24a8b3c84672dec6868b34840b015c0d38277006a0714462856f17222df4359870508ce12a447e41c5801200d44628b4f06f20cac8ea8b45092a088a0d3c1b5006a081448c8057038a069c1958abb04c62adc6b381f3095603d447c8ab0840b015c0e281a7036a2af455d941308cd071602b81a7006a35941d0832b16660dec9bc8753036a00d41958aad15521abc18381ef156e290c7e341a7801206d455541079e0e14a2074d57f2035022e3d6819280d7024c3d688f880af00d407488c500ae0cac13b957d06f247540d38369051a08ca02bc1c50a5a03a401a832b00d623e40898107012609dc325957d06f24754462800905220da4151839d0662022c02b80b5228215442a782050e5a1ee41b4840d13c64cdc13d8c2c881b2f2c31e8e0c866307140748277006a55f4035852d118a0de419591d505220a8c1b483310ffe22644ba42a3806a0cac47c8113020e024c325837923aa231400482a30c7610340458057016a45042a8854f040a) (ReplayFast.packedGroup 6 0x12742d380930152036c062854907ed11e60048c5d095a169c38383f688eb002462e84ad069e15b42c38aff0b06314c0908c5904c2312c22e80930a9a20cc3c8876d053e2edc07080a908be4cec5f84261989612745b295530466192c0588dbd17ee42c46b6880b09a20982090c00918ba12b42d3812107ef1d2c630434f80123174256920318b216842c88c610243195c5dd812111110cc60048c5d0b064b9420792e71eae093c0048c5d0b0e2bfc6258b65046602c474540ad8bbe498204cc2330c9641fa031ca7b00121c1c6298c4110121f7c4d58c5d0662125c625857707aa091c22e865727e2123c1398637046618d403183f701324f0457f80ad069e1f5a198c00918ba3104629853d06623164901858718962bfc1ea84a701f641cc8d08eec866320a409b8330824320a43cc870708ea314c259812114f614c409b85132b8a12243eb8577189504860048c5d095a1e64049847909fe048223ac79909fe11d40498491024304cc09088be892300240498c5d095a11e647495c488eb002462e84ad14f606c457f8d2727822fc45b281e303ae3d8c24e8c4a88d71c34387802688d33ecc715820d1fcd10063a5840108c107ce2c281f288c30ea497c44018d9651921c8c33f25510cc6259852f1a110b6e3a785a6851f08f40048bb5019200dc62e8bef053231220edc5810e0a076a11ec00901ea00dc0fd84de844704ec87587c9044507ee00480f505b6002407a81b3071e4ff43f190ed1f2a2c4a081c6ef1edd03d60d980f50e9650bc2c185a7095a10bc081828f1621040e07a8d25285e160c3a585a7095a15b44c1842f071e040c0fd8add1646207c48641fb88ba12cc4768af1161604ec1ea83f50a5e3cc4835869d07d5040e56d8b1d06c218e40fd40f58016040c2c287510b4e168c24b84ad0ab208f421781b306622c945868b17163e0fd431e85770a5e369c07a433186622bd4588433195ea0a3e581828f161d040e00581b302062b8c595863b06c60e3c58b857d03f70c44a02410388020e44188810281c716ec19180e30db207ec3028330885f4c24203927729e6062a1e1c0d729c9002e0d9800a85e71604394423d8d5a4c8476c400b80162294592896315b9002e21785850ea2169c24b84ad08c208f455e8b17161a0e1445d914b00162c7c31885770a5e0f546ca80f4847b1d442d384ad047a0f0c5598ab105e653221e1c7510b4e12b424b8585070a07cc1e1914b0b7618c4a648657110e1db442d86750c32038c57482ad15cd11865718ad915ae4eb4179c65705e510e6a0893ac885f10041b0842f0852258c58b442f86c2258c5954429871e3e54a06887c88030e3c5708ad91f2a21c487386ce87f701dc93c43f99ade037a0edc1010966119c438887b0fb21dbc0ed933a87bb279c4bb88e287674e1c635889b1abd0e2e0048b4b171a24345c0436f8d0a1a241b78d9f085241f21b7c435085d0cee004955f16c50b569da92aa856f3d240d68eb8852f0024a83428f87ea14bc84f423b871613a211bcc410a5e314a119cb650c7a312a0f8c00906da2d5c5c08b8f0d3215e40f84223a47e53bc16b41f38ea20eca0f8d4870e2d070600481c083b715e434c846908d6138c0ed41e18c7618e45ae41c183ae2d5a0ddc3071171038e19180e30e0106e68fe9315034906d646d9457004505de1b481d702ed012e1b4804a82ef09ec18381f082e749dc203811f80ee036208cc0c9052d03d622e8b73100235aa00fc69318d5002607a800902320fe408c801f036a06e408f8a23143618e400480f50e9a4ef408ec64b206104660da800901ea0e8c00f81b9023204740b98a12823b002400f811f01ea17fc08e41738e9a455208ec1b50372284451181e1143503d608f8009003e244c0dc80f505aa20145508a9f0c7204741478327180a296c19d8a34823b046452488d714b503d608f80090372007c08e837901ea2c64147938d0dda0c9c602864b02e62984528856302ed05ce18181b9003e05cc54988b914cd05ce004872d0606047c0dc801f02e628ec669833a82e7192c0dc88b919a630ec51540f5823a007c0dc811f0466046407a8a5714c2088c1ce84a917824cdc4448a29102a55e42cd852d14b103d600f81b9023e08cc00480f5148a2a4c548836d065e08ec518847d14cd03d608e811f001206e400f80f502e62a9c5278a3b103233ac3034173803e06e408f839d02e60db400495690372289c45e83fb095202a486e81c082e7293499b8a3881eb047408f80090372007c23e9579017e0f7436380f502e62a9c0f98a9a82e706e41198bc1095222240e09390823b06d400f81b9023e08cc0048a23144a286c0b9811d078e284a0b9c11914221d84ab4411f801215ec004943b0012007c48981b9037608dc3a9953d056e047c5498a6706de2a2a08fc3dd112204640b9913517f202a4318811f14c228ec29a846087bb293c51f836f148d05ce0da8173144a4cdc50842b7803e244c0a881b503724edc21c8f1e846f007c0dc81bb1122244c52482d5100a2a849db9337146906eea9f800988f2007c48981b90b2a06ec4358a7307ba15c424883a9056e00245168a5306d218f42008a7b0c961c1445e8c232b2621c443c880708ea21bc0a88a63027609ec3e98bf7015208dc91093151e0511d653d87050daa40bc22e87928803165400f886b226a)) (q (ReplayFast.packedGroup 6 0x108e21195e91c4d108e3af842d08423fc216ed52f05ba400421b900285bb1084211901882733d5c4b440e3806e11da041c08308be1d5c3a58751155e2af455d94c9110643b47ca8ab281170344045408388be020c5078139155e2acc0718aa90736300c55e8d251575038e22f8aaf01c60c0c1948aab01ea0d846c893ef1579038e22f85a7095a2ac43cf861b20523fbc2f0830b0c42038c55641398106283c9d4845e8107117c041858f036e2abc3ab944f19822ad455d8ab30c9618e4869853d133a2ac2041c675157a117c0db8aaf156e04dc4ce8ab10a6e020c30d81390ffa117c4ce8ab10eae169c24b843a8273117c3ab87c905ba2aac09c931715590b7622f875706ea0c9c1dc91d5155a2aa435f82dc8ceb06dc5578919156e117c2c881b7155e4eac9a285c915662aec55a883f1555179ea39858904050afe2f382be8cc716644ba46438b6252ca320c6b30c7f18f433e46379d5606b478d46359da605b4715461d8a9214e444981a68083010c02086c68c2703240d3460783660d3a2f5c3a9044e02fc1c1809923a50d761be835d1966342c05e83f48baf13442eac1b30a89171e4e292728b5f0ab40f7852e870f035c262808d010e51244f5834107860942183c307070d0fd61a09480828306142d7413185460fd409881408b8b021c10043ef889a011c1f7459b885644ec3f44009801254221e5c009079516660049502876b00241da4037801200da055c0090155165e00489948b2b0024933458d80124a022bfc009299915de004924a8aeb0024a33457380124fa22b8c00922a515be0048c308ad3002451b454d80122cea2a5c009149515260048bda8a8f0024646454580122c9a29fc0090a7d150e00485428a7700242a2453980122ea229ac00915dd14ce0048be08a630024615452f8012307a296c0091869145e0048c368a270024641450580122a5a281c00918a114060048bd089d3002464c44e380122e1a270c0091641137e0048c5689ab002453c44d38012268a268c00918b913360048c48896f00245a544b580123002255c00914b912a60048c06894f002460644a580122fba251c0091821127e0048c128937002454e4495801229aa249c009154912460048a2089130024551447980122d5a23bc009171911d60048b7888db00245b1445f80122ae222cc00915f90fde0048b2887eb002458443dd801224021ddc00916250d3e0048ade8667002458d433180122f2218dc00915990ab60048bb48547002463d42618012317a123c009191d08de0048ca0846700245ee41c780122e3a0a0c00918f9048600481b10155046e8669083082a427a06dc1b700c50266113951f2231018e0048c5d00c6316406d811b046e160ca17809918c1046e004806318b2036c62083f518ba02646308c4b0242050415688110ed6046c28b414180123174328865b28ca2eda090c00918ba026463085910d7a0484328865b233a2eda090c00918ba0264630806318b20484259892b18a50486004806318b2317404c8c611896036c62082ad10221dac1fa85130237260c45f409981b631040318c590cae33dc1568c4a80c7002462e80630b1e168c06d8c411896046c62983d5013229ec29e8331210502660048c5d0b1e312c03185a708ba168c2a8849701b6310408d8c5307aa098457f8121176e0c6c0a080a925ce035c1238801101645343c8848f26760fcc5f885252532051401582330c9602642108e48828300240318c5d0b4e036c620858f1896046c62985a30aa204845db831b0aa6125c1ea826115fe15fc0a0880f10064fc43188233054603540e342a387224af411380d928ea0a8c23f83dd224d050622e8273091e03141f980d90a4a0234043814702820eec48a88da8637002462e86510cae237463041c7801231742c78c410c6208cc1c8824f1222461c29181c70c65048614f880f102e200c3cd82470e6a02a409985250a4e184c997919f01b1018e0048c5d00c6046c629874b18c2312c06d8c41094e11749d685491106031406e88030df5018e08d8c5304c22bfc62580db1882125c22e812118c20c6c1a78bb7044e4eb42a488831112031440180630666091c4a1863101520e4401a434f8736312a08dc00918ba513c625874b18c2046c1cd8bb68237002462e858f04c22bfc3278497289e1d2c630831b0cae312c22e80db044e4eb4443876d091e0fcc9dd8ccf0db61b9437695d72b9e06c44ff8a7b067e060408d431b989611742bf8b65046602c452a847a84c3002462e858f1896036c62081950b0e4f042d08b65092e18f4325845d04c2318432b93ad1106221c401876d10b60ccc247867518a60fcc20f84bd199a433c5de866284c3002462e858f0b0e50b20cfc6df28690486004874b18b9036e0048c5d01b6161c1a740db95fe036c0d88a7a81b7002462e834f0b06314c2c38aff189615b404984ad0242316424e845d04c211e406d83f717ee11dc31883d3033e11d422c846d09a602f405b90b511b60c6a1fbc00901b63174256834f0ada161c57f858318a6048462c82611896024c400880b229a1e4414f933b176e2fc494c829107f1067e00480db08f23174256834f0ada161c57f858318a6048462c82611896117424e8475099a134423b8801101645343c8829f2676067c5db8bf106be117c88c40db801231742568c4b08ba) (q (ReplayFast.packedGroup 6 0xdf423180f700f201f406f84ad043e2c2a04cc02f07520a4438593671ade11fc32f85db044e0df423180f70e5203f421982212922194404c8af715d20e3c185836707621f9442d80df092e12b433d861b16050266382802f07520a4438593671ade11fc32f85db06fa03f421982210b22026405492e10afa133c31c849d06a635b4258856b0b062be42598d9115f5088607e82910e160ea49b38d6f044e09b4017837d08c603dc03c807d292211fc0d880df015612b413a89ff1c0e18cc671824c843f27fc1be8e070bce062c319824d10920a9a0fac1b300c503f6148870b07524d9c6b7802f06fa11fc04c80a90cbe176c07e83c70bae131c25d83cc81fb0a4438583a926ce35bc017837d08fe0264054865f0bb60eec2a2857d0c722fdc40388791f2a0f1c22c40f788b60d72002c15910d6087418d83a10a6a04d419c833704360c5407b87c1000903de87587c916e253a2002c0370a8a087418d83a10a6a04d410f822106720cdc10d831507ba075c1b4823505160a7414d80050fa21e645b88335295e51d40b68df6800b03dc07e827b062a04d449f82d70c0207d400247378a6a07bc18d472f86ce0dc423641c1838214ca386c7650f151b862bb87748db7024c20489d88d9f1b4c4df461186fe065413e83a71c161b844f3926d05f618441339304872f0e5c26844939b2e102221ac493015510ce3ab84008843219c3da4141810e050220dc421086a10cc20d8e4e8acb03a40be8e7488034e740f243bd8362020a16dc3ed07d617b444041e58db60e841de8343000202ac0f285b7123205440ae82db28e9079620093bd074215940f280ab133a1b6c1de83430002169c13b815d02a2163c99f85511a5609bc8d486ce8db70e841de83430aca0efc8aa80010256160ca27899d1b3650bc2d385b70d06575437a8277038919be31e8d8885b70b6c06a815c8b574a747b344938256319a000d11100010c7e2358c7285eb1c3404982638116037a0c4c4b7285612d2000cd0308fa000487183210b5607643f382f50db619bc0c486bd07420edc13184930362138409b8f1084c71f9c17a86bd063e1d940c880932bda09d4131861b09c63c94825850920b119be36a80008b5716ac1d08303077e49c4465818900021af487186d50dd60c7c3378765038e1f9c13182f5101919be397888321da19bc041942b077519be87680370aee471218fc34f096e0c7c24f45ab860649c41d088cb0312000435e90e30daa124c18a8694892712442b48493063f27a441d41898312438c01b84a3271a0ddc23b8d030a8a000418f82f505de0efc0d884890dd60644049826305450c7e0c480371a06151400081b1091255bc18f86eb10e906269c68377006e340c2a290e3094600049889315248a0624ac5831f036212220c4c2f505de062424483150f411616811866f20490f662c2803680030c84000437b88e20252000c3a5119600041df91d506820d0c17d934b026603141bd87570e7216ac1fb437b800247541a1934b018a0e941a082fb02661ce41df8757000249c41bd85ab038d0dee00091d506be0dec1d2834105f60d0c9a58737077e04cc062873b0c7620ec438887921d61ebc0d7833707b11cee39c87570b5608da39cc77f27591cde1df8757000247541a1934b018a0e941a0837b24e2438c25184b7107621c487590e7262616ac24f400180020efa395c4ab09122fec2b4469583620d3a000c75704ce1ca48ea837b06ee192c2bb902f21c60e941a082f904d20cd400085d99fce3da410a902280031d3422786510de23f9c68c86190d2a3e147cf8f930bb205f426c80ab000234fc7c5882f1d2d1a5681682950d2a127a394c3a527a9099e133926c86030e94180442b836e13420b0c16d02c23b0a20fcdf502b6380220acfe102de3b32209c4131dba3ba42158ee68827105477884131dc5105620f84148e370fa47ab8cc68d271a4c4b2866f0ce2435a0afcf1f2042057c76b4415882a3b8220bd25d0b450c4e81e9049082e38d2186c30d062614ca35cc4a509a2140c449852e8c3b224c29a459b8a96187428044a981f612a2213ce7f1cda39f473b84db0b350e361c6903d207e10c4820438d871a41442139058871b10ac2129052858b0e3410e86b918fd07763ac842c80a70df402981dd058a092a38bc57d097510ee334843a8e270c44255471195ea151a387c581016212ea386c093095a038237dcf211c6a05a4828441b886a106c72d4435884210cc21884191ca110ce21a8433109d1a1e0db82ac88431a1c7e5843708424242348c4d309a21a441564121824212740db8af68dcb1b640db85fc8db31b6436fc17d02c63d1236cd05d02ca3ca236bc55125691b3e6a68f908d97141c2848f4a8d8306dc0d88af68d6f06dc05546b58e861bb43a044bb8c7212ea073cac311c2039c57b46b3855a06cc18d46af8f561cd2356d18125a2006c007819103160ca409746a98bda1aa2352c6570cb62f3234cc38f07320ab2349d0db21b219cc861469181ce13322fec6570cb62ee21abc3570bf91a3ea0780368d13154c93e4685989a2ebc62388b318311a0649d920288c708a405b80a708c6275a33fc087011a035c06a89270be919f63a8934e825b12f4262812c86eb00ac4f741bf86ea06fa33cd4450a5d19d632b83f688bf166421dc759206910b62cc86692069) (ReplayFast.packedGroup 6 0x108a104c10d01da164c0cf91690cbe07ac6a281d10da609d437f85e5020e1284257820884871a1c2a541c984864632086c1c901da12bc48c86d3021a46348d0886b0c2209d42ba838c821b03b40e480ab095e09d4250859312321b4c12191a110d6184408682b51e0e4b440b5c16b0df50ad629492a70aea0c12121d211097a27220e4c5930da6072419f82b90e861c7c37f410789fa041a0e4cbbf0da6072437f82bb28da21d20e4c1c904ea164c36986f10e3e1d0c1a495a927ba461c31086090a52060421141c998ea0cfc1a48a070da61c0430293dd0c4103b66c7874b0da64cfc07689b1222624ea094c53d04e9049e17385090a0e3c7208dc6cb1e82143c86541199e260b9c285900881ff3ccc84c850b214903b62c78416814b47ac2c291eb0ce219cc815400b806e0c94256835d0016358c93b400b806e0e1433e80ff06ba029469c8037064a34941c284ad062a035406b812704ea125c9e083d9046a0ad42ad859d13c2452c08d8087030e19fc08480ed0786002c1a582270bfa072416982f70231046e01b80ff278216b409540a586ba03fc021832501aa035c01b84ad2782163c052811b0252025208dc043010e06041898524814b00dc192835d07b2163c2d18385095a0c5406b86dd2bae02944ee40ff806e358c20d8037064a0d746928385095a0c540938275092e4f041ec823507ba452c39385a30ab2156c07f867f0236061409f837b044e090c3bb82d3001617f408cc68502320f547fd411982322ec21bdc35d064a00dc1ec83dd070a452c2d683c28237021c046818d13d60f2207fc037064a0d741ec83dd070a1c9c8a58d2501aa049c055811b06f603fc49186f508ae443c13840ff806e0c94055835d07ba0e1420d84ad062a09d49e080fe86f7046c01b832501560d741ec83dd070a1c9c20d8d25095a0c5406a812704ea4f0426e84570dea03fe2d680fe823700dc192835d095a0dea07fc41301fe14dc08d437b80da0dea22bc6690dc9106e01b832506ba34941c284ad062a035c09383d9083613e427a874711e61c742b0867f2232093c05592370cd20f043724315808e0c5220dd14b0b4635d4947435d870a00dc33e841b006e4f041c2841d06ba16b42e98434883b064c63380aa883700dc20d93f881df03bc07882b2883700dc1c2867d08350d76027835d0091106e1ec8037064a12b41c2871b27820ad42c782750b5a1bd43198407261210bc14dc12905350f763a88036856b00dc1ec8d0e8567062c14d40a39986119405180d8824f00dc19284ad27820f641c2800d0f4657341a589ff07920acc05e85bf2b9a0e7c006875504ea02ac2d1858f02a2057415a81270036101c2e742b3870a0c9401b800d0f4657341a583c90866092c06c82b309ae4b121e4c0d70782092a1dac013003602521d7c02b1ade03721b7c02b13f50296ae183d9070a1c2401084c10149059e4dc817f02ce3c520b5c16b02fe27ca1aec0bd226e135a19bc9ad006d0cd61b78c3c864b4fcc01b43179fc219c47f4416b9cae05ac6fe4315a41e1aa41f643138ac213144f0802284cb0114038927704ca0df404a929900461d442314265881216c413242f3aaa6018c0f082f316cd0c2e0a8858d1e3100161d183c91232144400284ab061603ec2c6815128ee1c642b4959f2ab903ee00080fa8617144400284ab123224e42c6815129fa15a431d81d72ab500161d191550d2a0c2c00083a322aa53f41b68705036214d41ca827b010618ec0028d068617144448c83a322aa03ec2c6815128ee3c2c0d8873681f7464c49c8cdd0a8103e607c80fb168d0c1618983af1c62107481d42f582021c4c26a42d5892a0c1425542c5904a4d1a112c45704490af61ea8274854718ec162429d897a2fca131c3e91eae098a14dc15d01550a562ad85a282030c5c18a84a48013002424884ab02021412004c00909520d3a144c1b115f5098e3558d1e82a70bb403c8153040509361f6882d07d5054e1268153242e52fc30b8224849b054c90b82ed00f20614a559197049a34ac2a7858f2416459495c8cf5006e16ec2d88a0509ee1bcc3228692849b0bb403c818501e20532112c41b04e9054e4399217044a115c0a98274844b0bb40c2815082a7485c176840f02a6106a10fc1b70a9606cc18d83650a02119c43e8771071e4ff20aac57d066104c61b68705043a075cab9406b844a024c257822500d644741a48325273a0e8c01b809306ee43a42cc8669010e0d2c0aa821f04a218c480984a107960a8c2c08130843f02dc08482bd05820924378821e844b01ac1928225092e0932112c06b064a44741d1828921d2098cac586190cd216641128389224a1cca131d157266a098c14a4225846603241da85c080d701ac14e832b06ee475414492ef044a562a131c263095d0a5607080df016e47ea131c81d25120642126c26301c101ae9ce832b223e0e8c01b834b06ee092c12689c523aa1664334829d051205640ff855f0536562c207806b0de2183406f8cdb1afa4b6c30982952b72383c0198594853b0cac88f834b06ee47541448037010e023404981fd05aa035c110824d0537171c43a422192fa538c0f492c9043f2fd48f540f7a76a0e4204cc4ad05e900be1be870b05220ea4113802f26ce35bc23f826d08c6197c33080f70bb6524439480fd0866088404c80630d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x264c19f91270b6e117a121c1e90e4908ee0c48087030a2e9c0308329047a005401b808d0126498c99782410cfe0ebc22f4221810e06140c48ba700c20ca411e8615011a024c0c3838704423c1c6ce85b103d228240d983ca8443061c0c48ba700c20ca411e818528920d441a48387010e185400a808d01262d2429486ef0e4a07a42db8220845b3ebc7d58d2f1f5101860c4852f174e021c049818506060ca4252806122fe0a3c15685af002a0e4c130865d05b21af429492631f690186194803700c606245d383030046089c043808d012606140c3840d00c20ebc9ec8341069227fca5684f901a20f041fa4061844e06140c3867f00c209da0c4c093030a0ca492281890676087a0c4c329006e0c0c1c791ff045a128c1d887e321da0622116c18501260ca41c79245045a038c9fe87e321da3e5423a422d83ae087e7b28efd035a3a4c06a8f63023607040138f671ec233847af4209881e150a0f7c40f07bd07ae20783da83cb103c29d41d5881e0ff20e4c53704e9070620c8274836b10dc13a411b886209d207fc11b01fd06ae18b8fe481f71d3407d416182c2107a0d4c35906ad069e00585da834b1d5c0f2419f8afa1b2209cd2e7027106761bf829282ab146c345414b8bc60fba096c5ef0bb904062c391010086214a076c5e30d05006e00d867680af09d4211919b05b900560768014804f109413a40159232005443583c51232015c00a8155020245a432885930da6009c93483f3025a181c21483cc825b1294266849d08ba54148b6848e804f00540aa8057123215fc011838f0c0e06cc486833280471294297850310fe116200ac155020245a4328865f006e015c48c8023002a009c150872f0aee04b405d808d022603840d284970ada43c2096c05702020ea4011891922d2197c0aa8015004e164c369870b025a052c065862b1ade236c49d8960829709b41a8822d036a021c9e59114825b164c0cf86cf0bcd009e01b80270bb606dc02884ab0ad2141411d849480a30c3416a40278d72135200ad1690cbe164c36982ab242225cc87e801480471b4c02b810100a20f148b4865f0b26067c1d490f7006e06ac0ce86f30986009c011892f0aee192c0558347034606941a18551034e148c065917b039618d2028c14b019a07e41804023804625cc4674023a62a1bcc37b803700462d24544917b025a0f940d4402382920bb402880231ade491a028c03700a206a632585f2833b04040d591690b260ea401b80570da62634133819d02920d1c0d38d6f04d20be41a09559034615dc3258043089d069e1a380d901ba25dc9198523014e15440e584e5034906761d482fb06820a0c1a3893b03510556080803700ae246426884a302aa069c0ce82a106461c3423b41a782aa00dc080891909a2015c2518361071e45a432883a9052e14b40db827b09120a8423b869f0fc243ac8a687c9034e06bc16b80c503da09b410d87d30aee192c6b041a7806e06b4139854682ab00dc48c85d6820300dc48c815509a2175401b81551232152408086d3006e134435b80bf006e34cc5d3893b01c2151c09984972481055608085930da6069c3a18155070602fc69986670aa227420aac057038207240aa838f03660d3c4668332834f04040d3815512320d2c4f8829e8393069c44681550a72300c29841c1834e055448c82ab0382069c15589190799070660186b2834f1adc0aac919055a015c48c84a501920a642664107836e1222080c03700ae2464080888d0afe1a6408391ff034e15240aa854d0c7650120d3c057006e041c8ff89190202223434c857f07621f8c87681a70382062425141c1843a2464446869900ae15fc1d887e113ee00dc15185730a5a34a49a041a7806e0e2c15583aa820f2464080888d0d3200dc02b84d10a5e0ab423684a504f604c2080c03700ae24640e0819d02020c0c08382ad08da0cec10e8d810999041e02b81a7071e246439783b10fc643b402b818912321cbc1d887e321da3e5415184748203246402b810709aa0cec08083ac820f015c08381b70955041e02b81c1123200dc0ce81a706220a8c08341a7843e069a0e0c05712320cb42bf8037075a07540e0833b04864acc0f793d103fe45fca058fe90c8619b422740fda8a61cd202bc0fd06521adc02b4107836e15a2048c32910d5015e07680fd06522464435891901da133402b80ed006e24641d4869080af03b401b891909a203f418e83290b261b4c3a18651020e015c6998090820f0dfc01b84d1034602fc048c72f012103f607e81070d6d0676215848881fb03b401b859312321b4c268819d113a45a407e827503921944236872f0942140c31d857921e106760768919028b00dc3484107923203b40f58bbf020e228c369852f0f621164156803709a21a6494c946d059e07bc0a28ec91f4e3ee4166820908da00ac0ce8e7284130dcc38289cf107507ae076810711462efc3d881b30a6a0c6ca3692b2820f03b401b89190da6041c44e81eb022a4a6404993cb0d3208242ea829f83660c6c60183cc8413045401b84d1055a116406482eb0d5e11b43ca837d005643b49e2894e83d703b448c81eb10d5043608682ac83d703b408389190c22227412186b709aa14bc09a810d8e6a1e5c3b6829f0999041e2c9810d033e45a432f81eb1a8a0744369820922d61bfc13a85e3020e) (ReplayFast.packedGroup 6 0x1660338e051eca01640bf805d1eb901660338e0500b23d8404080aa80bb019c70280591ec2017c7b2809d1ebe0d5404b8f67242e3d44301805d03aa1fe403480b280bb01647b080971ece3d94283810280b33d940338e0502f63d940338e05013a3d7c1aa80971ece110c070809d1ebe025c7b3814900ce38140198f6506aa021402c805d1d263d4404d9217083905267b280671c0a02747af8355012e3d9c221807b0ef2450c10484ff145d027604b8f6700ce38147b2809d0ace4b447b0409d812e3d9c0338e05087e3d8404e8f51041a3d7408180671c0a3d940bd8596813b025c7b3843f1ec2019c7028f6500d221b4121409780ce38147b2861927ae086443680691eba3dbc92b85971ec101a6033824d1c09019e0a4809705920a64146806708823d842268f670bee0a0c14a8f6302a60bc47a88f6f00d2075410f87f90ff620e43d386c504ae07da04bc0971eca027414b4149812e0a4c7b2409d812e3d94149809702b2095204bc28d00ce11047b0844d1ece17dc14182951ec63d94104882b236e12140ea8e93090601a41184067852a0a347b2899b1a3a019c737808901260344055817d02ca05c47ae8efd1d8a03ac0e582df013a07248b240679eca0a347af8039052a3d8c23781e51d8a02a414180dd02923d842288241012e3bf4033816504e902ce8a18208812f0a34120809300860a547b1846f00720a0c07580171ade025cae38f5100d207543fb91490efa07ac05984cb0336386a0a4c0a9052a0374146809301123d947af80391ec611bc0f28ec500860a0c2238f6722461fbc2d5867322860fec3078f690412486c0b28d6f1dfa05248b24283852a3d8c1468f6509fe3a5c04980d11cde0a7c7af803908de079476291f31dfa142414141e589b605c40f2913903d50a7e14a84ff1d2e0a340498f6508823d842848efd23e63b140b880aa85073d842238282852b0a5414ccf5d051a3d94049817d01550a5e0b88ec4852b0a34256828d006a11147b28089006e035406b80ab02ca05c477e8ec501d648dc8b281cb05e248cc4f086e08527059477e428d9eca0a347b087f31ece3dc414986f71eb90a4e7b2828d1ec21fcc7b38d2f1ebe178c7b886eb1ede07047b18d931ea2180c03482d1052607dc06a924d0f1e3a4a149cf65051a3d843f98f671a5e3d7c7b886eb1ede141c0a584cb0f4a450c0be853e8523011c148428d88120a347b189771ed63d943048f67114e3d7c6ba866d1ed10a461f685b108110a367b2802702363d7c6708f6685070fec2d54273a28e4f5a126c17b1ec902067b2856701023d94139824d0a123bf44368f5127ae08343778f5c84ef1bbc7b34275a50e0822126c273049a3d7c02f808102b23d9413b844904e909de7b883f30dd6089213acf670bee082494381d484e705641218f64849b05647b2824307e602041e9845502b23d943738f6d049713646a7913903c9090e2cb8f6e848317ec30182319ed61e0c7a8421f89063daa076c1b506aa3d9c0768f5e83930ba415340fda4ee337c06f40b981fa02e20c3c1c91099007613e837d2b86089c14892bd074a0074125418592e645ea0bbd0931a5e41da0a0c7a90f5e439c43c8bc1285608da082c48b0902214207fcbf50a4103d61b983710105039e073850281e7039c0d0886a81cf06cc1994035865600d2058c04707d6029e2c1950e806b05040308329043e03d40498323006a0f641ee800b1a6202c40538bed15f6311c60e8c4f02ee2d82058c6f518da347c1588620814f018410f80a7064600d41ee85a701aa024c0a0832901ea061427d927701fe497c94282710bfa0ada01ac06106460504194821f01ea024c0c281870606018c01a85a70dae1bb437b86f31b5226dc27d80e7016249dc07f40b197da09ec05840e792fe366460e40b195f64fac627403580c20c8c05381410652087c07a808d012606140c380d701aa00d420680f30bea19fc34b86850bfa19a403180b101cd03ce2c184c10e8e13dc37982da806b035406b8063136e03cc01a81e109f6041201ac0f7044e00d2082c10504e246a489392611d6d04164919473138a3ada079d27700c645fc33485fd0d0a18e40798105279a13ec80186cd1a5e3fda082d47121aa229c84540b180c618e432582f301623a32079c5c72055029e194809300c234943a5892b01e6029c37785a908c21c7a079c74b0dd216a423085bc814f02340c3809300c21d2c16d942f0aa6154410f824101aa035c0a0832901ea34940318591030a1be492f86d1014e03cc1a0834906a21d041368667243613ec0f08eb6814f035406b85f50cfe029c922864b046217cc0824241a206018210fc015012601840c282690486024c03081870b1e021c0c29183265e090449d89c3043d090e030858f030a14942a88b49267d03a614680e9038226f211cc37d04a1087e0c28061012609a406a80d70bea061c046824d09fe021c0a08159048214a436d867f0486498c2d882b103ce087c21386370bfa06cc0418ea9047206b478c42698b1e1b5c4e9868084cf154c14a42439ade1a5a11dcff7200634bc80c42219fea1fcc7f8414180c2061c2c390df0682440406b80b50dae050207bc34b067e03da030c323065601820c4cd1909f101861108087030a06245d38061065208f430a8015006e02345a6802b04762d2429486ef0486)) (q (ReplayFast.packedGroup 6 0x4082110c33f26c5087e0be901a8437401c7fd8d2f203908367ee8fdf1a5e3f8a0f5cea51d4234bc751409b813640020cfc58f0a32031c5f38cd8818f167c65a402980521184964400d8b0e34cc689801f228202a4006819f26ba031a0cfcb8b16ee2e2452a819e801b161c8a08e990eaa00343d185b909e20cdc2d3840501ae1bd40e240c7818e007c2c38d33043608340f5421b8866007a063c01f1a26322c063843317b10836396806883d7303c5ff8b9903bf0dc4ab4401f9a26007c62d839d188e161c6998b610c7a235200fc5871a66007c24b84ad041a077c5bb943103d63224318875117f1077e106801f092e161c699821b067a077a10dc20d003e125c2c38d330436077e0ef938a8437007c2568767041a44d43a885b901ae2fe420286310a560712106c01f095a344c2c38d331716322c31e820d0ece325415e8ff90c960ac489a840501ae015a106cd1319160cf464f84cf036e02a463580aa803f344c2c38d33041a0cf400f821f1915007e10d801f036e169405583030131086e2c38d331a262e2c10d8b76803f08343278559003e1ada106cd130b0e34cc2d38751041a086c10fc64b171618fc24e90108437169c3a885871a6630cc57a8b88841b322c6448a0b0cae21943ff8974841306dc14441fb8d8218f41de41f78b0e368a0f5cbf5271507960e2920f03a9077e31e88ae83ab13ec0ea41db9a62098a0eace63218e159c85041d196b230b431d8b54839f073c72e8e49114e398a0e7c1cf20fe06d484241cfa4d60d5486341c98392394c72e8d2f1c9107260e4907f0ace41ba0e4c355245a426a0cdd1830dd6148a0bfd24526060b14980414981da421209ec9b7018602c2098c1b3020504362d98464820719bc04140f583c2018a072c1b1036e2be2064d2e7136e0382025c005003a012c4c38133021a00dc268835b08da1c3c266404b802a007426f803709a20014252804b0a06076c266404b803a1b544358015051e0c8c17e803709a21bf41d38005097e0f34387871708da02a4025849903bd012e0e781d113de1bfa00ec1b3000b03940258083003a00bc18d800508b200dc2a28c0307750076002804b0106039406480f50cea00dc00e843a81cb001422c838f069e039400a843907ed03d601b8545000a116405484cf0775032629a80c907ee001422c80370a8a0d9c12940c9800a116401b854506ce06dc248804b0106005427081fb027600bc18d80c904b9012e002845900960fdc01b854506c60752079c64b0aee40c2025c00508b2012c1a78037002a13842a282350c7603cc2bc84b316b611741dd404b846a00dc2a2863b01ca005402540e58516001422c823d036e1242025c0050eb219d4818913120690016002804b1aaa020a025c0050af61514025834f020614d413d817f06360e4c098404b8b9200160028303077e0fdc0bf831b020614d43a985451782220c87380e5069e06fc025806b061e1242072c1030a6a05fc18d83930612548c248806b010500161fb81030a6a05fc18d8393000a0ce45e08659110e1eec39b825e800b00141a7817f0636039403585bf02910396002834f07ee040c29a817f0636124407280370a8a0db45e087070726220c44288890eba1f343cc82d704b25712002c00507ee040c29a817f063600dc2a283271782221487387cd009601ac24880e507ad012e19f8349010603d409e4005800a06fc1a74005809600dc2a284910206001429a404b87ee1c1c081853502fe0c6c035911d0106012c1a7417f82fe07941fb417f8392040c29a83c7069e09ec0cd817f10fa1c141ca87dd043621c41d0874d002a0efc2708303044507960e4819b03ab504c0bf41c983360db41e3834e83370e84665854482ff308c1dd4103806e040c000831a8207040c23e8149810608742a2863b07321aea09ec63b0f5221c44a5941b0e29040e871834e81db229c69790a081cb04d429a400590d61c141b681b101ca00141fb40e5872a04d4184827b279e1ce44418885018a03243ae87cd0636086c16b83a129ed002601b80090d2a03940d8833281cb06c430e85448013002424a85050956172c24440b38b864bec9cf409d844e0e943ed8904800b1d34002409b9c4e48b47fa40978ace34bc7114085847602061108b7f114e400203ec33f245d01a60eb800280a3014429783090949019e2c792fe80bf145441b850b0a0e3cba02ec2810d4e20f202dce65114e392a02cd12b19c6093a019c74b08c1000e0338e0500063d7401982191ecd00ce0338e0500b23bf402d8f6502d201747b7927b0b2e3d8402f8209087e20c47af877b0066021202fcf6500ce381402c8efd02d201747b785971ec20d543fa8f5e80bb1bac7b8400380ce38147b28003036a3d9c1aa8f5f00ba1fd47b0400380b23bf40338e0500ba3d847b2816900be019c02e8f6100b23bf4001827324f5000e0338e0500063b1402e8f6100b23bf47b28169041220ac3c3807d18dd000e8d180671c0a3d940348f67036a01747b080591dfa05a493d8209105620c43c3877b000501f616486a28007019c7028f651ece06d402d8169010a4f5c001807d247a4874164927b027901a67b280671c0a03b402e8f6100ce381402c8efd1eca05a402fc43f1ebe092c072405d80ce381402c8efd00b63d940b485670a12165c1048f6f105646dc0ea85f704ed) (q (ReplayFast.packedGroup 6 0x179a012c01501d601ac00dc0370aed002601280090c16016402e839f000203ec1908201260a232c048801b085a182c98295e300ea02aa048c3b90dd60c6202ec05900124cd4a6883a100ba241c04d81bf0121026e01b85df07c2191a048c0090c16080c007805d256e01e44918025006e006c395816100eb1bdc65e405d8012534499a8059006e0ddc1e391e5015a537202cc02500ba0bd402c8fef0012009402e82f503b200dc3ac801510e602ac02c8fed1fc63f7c28381b709bd0176004860b00ba4cd4982898703b901760128009006e00bc02e86f10eb2005405580751246059a03ac05904fa06241bf883c80bb00bc02c80250012182c4358d711fde0dfc2ba805d04fa0e949ee831e805f0d6c01780ea80b30094004860b0dee465c02c831d0dde48f429481f480b3002430591970dee009419682ef00ea0164af19159125a38bc08c8f1f204205a424d4075804a002419682ef0c16465c37b931100063c7c8108895024e05a412b815f1c5e1a8491c405980b20094004926f050a21aa02cc025065a00240fc845b044e182c30f846b05c60e0c435402580b20c8c00481250122031403a809b0002032c012809311f206440848017022604cc11e804b0e720982012c059064604940048091013621cc065860b004a188409f85e30bea025a04dc0092b8e024204bc09b0526025c7f840918012016419180910c161714102409180b20c8c04889fd004b002402c8323024a21cc0fc83a50c1618849378065004a1b0c1ba811904ad024602c83230122000401b809301b2070c0a1804b01e502460048059024a21cc09f81f90002182c310927324de178c1ba800301ce52f40488827095e0372073c18101ce209c06c40598012182c02c832b0bcd034623c813b09c5016602c80091246182ca68923d040601e40ac803701be036496d85770c963fe48028e2b1e3240c40c786eb205d024611e833a80b303ac004860b006e016418186f7232e4cd42f5802f002a076411e889509bd0166075800900b2089c15083a9005e5344a5780150afe08f429784df02763c4202cc0091246182c2c4916680130244004897d00b20c9c0df8349040e0df41df86f105821bac871806b1e0e034404491650a5208b2068c059012200244be8327077e1bac871820700d63c1c022809523320bfc201822c80b3081c048800912fa0164068873106b60772068c0eb0aea0054109405981220024783897d040e024c0438ba70a1a0164075802f002a007426f85af1af23eaa02cc1cd0e620772004c20701220a0c0048059009621ac04991a92a22077202cc20708fa0026103805906ee034400486f7269a10b2004c0d1040e0164035828301220efc938911f0de2088400489f904b103461038d5500b3081c141809101d621ac0498061002a3c1c02c828f0006510c0a54059844e0ea413680d100b10a0e01b8383017e236212cc0ab0b321b6212bc4e300d2129a116c2cf023215ba0c4c03700961d62004c06d22ca0b0c0c48008842707d42c681510dee3c420a5c14b0459081e0489303000600dc2bb864b20623ecc37b82071fcd05b601b85d682cf05442c681f50dee059c78840e7806e07242eb863b02e9024610985e50122107492785cd01ce00dc2348243015601ac08a82590799039e10985e501221a6c20e924f0b9a0df415486f1006e171c2fc80e10892090c48b80ab00d6095c39180e68123084c0b68d2125ca533c0918327012105b614186f70dea40dc1098e2f20423ff40b6824a85071bdc10991870505084ea4486f70006084c64942938136025c1aa8e2484b318e42eb4213840e084c709416d848605ec0b692d51d9d051e01b84d504b2137a092c943028e27f208ec6091b39041e05f8ba701c103ae0ee80370eb2041c09280eb006e06cc00282a1052618ec08e4293838e0d9c9d6888321da308c0d98005054211d20eec03703b904960838125000a098460b84cc84f3533c2e68334824b03ac13c81250556140a092c27901d6098408384e7094a119c092887084f303ac130852f020e137c45982ad054211b417284cc824b439c14940eb824a1adc2ba852f09aa04d47888fe3048605c495380eb1d95049643580370eb210b4092803701e507d62c68278820f00dc11b806303ea001414b8107006e340438880e2852f00dc03184a3071e10e411b41f5806e07d2116c20d040e08b213ac04704e90a560da900283db03141b5827b27ca1afc6a982e1110607b416590ed04da152441d854c8527532433c425d84ba37fa146c6c721ba47b2145c17b13b50a26972824f0bd24982141d0211ffa0d5471740f38eb203ca140c1b506aa422202dc05b1cc109de89380a484eb01340704273a0162dfc7fe4125817e0e0c14285d1024a068a132c0d70345098e1318027114e403a131cff304bf046c7fb425d82c638da12cc503072e129212bcc65022a486212acff519624002129c0e11ea60cd20ebd4c90cae4492093c4ab03ae15a208cc127023109360f180688487090c7f1817b1c41090e0bc817d1c4d09060e381d7093d05de1208177004e07048374241a16241fc208909a8477181431091a923560194014421f843e3f9a11ac1b10009052620485b124ee01c4022930103d20254132929904ce19fa076c23501da05243f9906e846b41fc8638b7f213508c67fe900b1a5e) (ReplayFast.packedGroup 6 0x4104757823b208901663f989b71aea34648c38c6b1cea3ac412780831d0606040d68f2480a3000401a80930c9e032481e404f807249ca025c18d006a062a020c0411fea49ac7134041836a229c71140398562002c4e240378c4e028a017c97705223fe43368ffa804b0fec06f40238eae000200dcbe30001005e9e18000801301c493c400788aa0712002c00505160972002c17d05162182000c01b000e00941bb80050742000402e8195017e008c3634005806e001c01280090036005c0ac81b108fa0014abc859a8013002401b802f046e0e6c2a3402f804a002400d801700b200146819579005e0db401c95690a2e224c2744039802e14c44498512805f002400384b50736127a012c017036e051400d801702b221ac1c180bf034634cc2aa81952af200240758285009e0272011c0b3034d0026003801b002e05640048d5100960054abc81b7028d00763078019808245ea004c01b1aaa005400b8159000e01440a8858d065a3c42003c01702b2002400c801d000e15d401280150b1a3c42003c01d000e261c03c8730803b002401181dc800f006c00e80bf000e0672012c009002e0564075801502a10066012831d001200640754025803600740918009002e056401b8759002a0c742c681511e2a06dc1e8401d803a002619380370b9206fc1a490e30072001c00d837d002e00249cd802f004a0e444e286450b8606c4002819d034634cc15d85510a9e010429286e30dfd0106038811e80730c9c01790e3002e056401c80d900e6107201cc017000e01b40ce8234805f006c05f805c804b006c1be8037049e0fd415f89b480330054011801702b224f40fa4007803608a41be80b7132609440cc80210032008c00b8159006e498400381dd1c161a1c0a680150b1a196c78d400780360df419383b7064e005c0ac80190042006c1be801106de001c0cc822909d6053401180b7006e09444e2820113264984012800907461664ac580d50dbe06aa012c01b006e118a011c3c7005e006e00d805c803b18b400b401b8036008c00e8037004a018c0008b190a5a151c1ca857111aa08da012c023004a000400b8159003600dc325830b006e009432580230742232c58c80010036005c0ac8009037e1cb40308069008200e403586cd02ca05c476991ed1e3101ae00b8159138248f430a89a723da3a62034c01b002e05640048069134a233c543861480d3006c31a801680c3008c0128b19006e0e840df872d11961bcc325801b0012352c2c584bd21e60334279803901be12bc21e8b49150e269201cc07100da2d22012c01d00360094266801b0afa007422e849d0e5e308c43c880708f64fc401c885b0e0a21ec3eb887109a603fc42a914f0caa194c00a84df16e612e467681ee80bb001402cc1b1002d009601b864b0eb240c2011c023003a005c01282ad03ba005426f81370171009600b82350046009402c85ff0465016619880371b0e1522012c379271a00dc3258577004640c43a680250a6202bc1234025806e15dc325802320621d341bc938d004a14b40ef8516804b00dc2bb864b004640c43a68379271a005c0ac8141026a3c649058025043a005c0ac8037051a02a411f884b06d2128a012c0370aee192c00b8327043d008e00e801702b211b42a6840b06f211d49c68479026a2a0a00ec1b7002f02ac00e8061006e005c325857700b2002481890231c561bcca38902d09f6085c12580031a423fe200ec00900b200dc00b864b014a15dc00e802301e63f9c012857f0e7e153c0dc85d8804b0dfc693811518ca188c13292e70049005e02c801d00460a846808383017e34cc5d380c1034603642a7805d0322005c11489f080bb03dc35a81dc80b30074004803700b20a841c180bf2af2199c0838ba7095e0a24307845480b3007400480370aee192c81184fb0126188c7158219042e08447f380031f660c8cacf40258012073a011c01d01560de419591d50a2200dc035864b0aee19a42cc902a803b00740558323004606240048fef205213ec10c80931c5d008e00280370002144403592e3004608dc24f82330e42071a011c06b000200dc01180e31a821522011c581048a0d7c03585110002008c2a6863b0cc5008e197956908e9007601280ab000a00dc02c805d003a144403583a121d247541a1809100d2008c11b81bb094501a600484790a661f9cacf80688047008c0f180750482000a03ac0371aa6220c44490ed0f3220ec06884b703da48fa011c02300e9024600482572b3e1f9a011d547004501d6120849f060e13a2011c1f1096d007602c800502da1c142c08023005e068400e85030a5e137c23684b3072a04ec41d887121d61f6408281ae8047016407583a902da001411e857f0045017602c800506060cac19480eb02da08f41d48023894a14bc26f802304f60174126817480bb0e54113822310e22344266405980b20cac194828e80b3001402c806b051e01d402e81b30b5d01d6004923d03fe45fc99981fd27a251742d8800f00ea11548c683f080eb00243ad84fb1d4e12348124059806e15dc02c405d8012562c7d8809309f50166004803700b207fc0fe85b10c86003c0f385d880b3002402e40258012005407580ab065601ac012805928da017643a958b01264aec27d902280b3009400a80eb00d60cac004803721d21d943f385d90c86)))) (q (q (ReplayFast.packedGroup 6 0xf74045806b00c602846ba8150814300fc1ee808b00d6018c034863106a6192c0669319006e031c07780a109920acc05384ed0bbe001a053c2b30d06001c3758023000e1bdc0c880ab0516061c10440a1807e0f74045806b00c618c41a980870a523d5c375800680c718c41a9864b019a2714204840522f600dc043800f00f6147414d819103160ca4031408b87ba27146ce80a101160162050c275241d022e1ee85c680b3022c02c405d817e0172046c1b701e9022e046811b0115023604681c1004e41b2046c08d20e9024e81e9053114e4142046cd2f2121022e02c87f3114e41a2043c0a901460a7203fc20f201d000e054800280fb1bdc03c4063885e04bc05480ef0a4d013634e815707d603bc053404b809600d40b38006809700d4003804b083a0644341866b0b62254c8ee85e6809701f401a8007230e0894043813900fe01a4068804b03ca07544ae83e7009a49844e291970c8a03644da8629067e09bc26b404b8272028c4a491870c62093c06982af009a02dc2f6810d00c6012c27684ef03520d144ff40638c62088412780b70306050c46d8f77047a04fc03191270c7211fc342407f810e01fc01a80070272039c0f28013001e2574191815680ff00d400380870272038c04e8559230e0894318824f0442034c157804d016e17b489380a7018611fc0c1807f24b61be2043c0d1006a192c0ea807d026203d203ec035000e033407b811f18d60ecc08b836528524434006819303aa0c0c2b181d1027e22e43204035810e024c00185590152101c01a807d010a047c08b80b080fb024c02880b30126021c00180a9080e01440468e9b017d00d602880930142021c00180a9080e00d403e8651010a024c88680a4806b3464049803500fa02840458051010e000c0548407017e121c3f5908e817f02fc0e080271fe102fe7ff8d2f1fe501f60288079000602a403e8093017e021c203808d1d362fd485990951a5e41e203ec03500a2021c04980030152101c04e8109224e032ca55807d260221d203ec0350142022c00180ff010e032ca55807d012602a4203822713fe0212065c003013a449c07f8051006a1574049808d019e042c0f480ca819f000c04e912700a200d4049930101972fd401e40a18142014406e80cf0196021c04980030152101c04e854f0ab203fc0748109015e33cc11e85fc8213042409690b30fe64252096c11b116e4272084d0c92146070485c40e98142014403c86f11a32044a050c05101ba033c06580a100f2021c04980030152101c04e80c901fe02bc1ee8085009e05dc07485fd043503a6054823d047204c2061c0c3014d033e04380930006156409e805101ba033c2fa80a9080e00d407483a50d86062404240e9810e024c0018559027a014406e80cf0152101c04e8035011a04b4ad08cb70212052407492bd02a3171c04240e982fe192c0bb80e902621a320a4c00b0702527a096c05100f2000c054823d01a20f74049800317ea014404380a9080e027401a808d00c605440a4812d00790546000804f124653640bb8ce903c1052637f882503d200f2028c093010e000c054840700d202340288e9b0461014601a800300d2023404980870152101c04283ed0bda1c0a001c0350126021c001805101aa460c8b5814910e900be453802e828f3a9c4538ea080a3000c049805101ba4bdc0a380a5012605420a3cf07000501460a38051000505861319018828f01cc1ec8093000602340438f070812051c2d885bb016e19340524151807236720a3c40711b60542028c093010e498a001c093028e0354028803520023f8c75280030002217a001c085000640620a3c051012602ce5fa900c80bb400480684111fe9016602c907320d622dc83e405980b2423c5bf90ae80b310444c7909880a3024c02881c11a5e016405980c91fe50166049805101aa01644db808503d60004246821a80b3035c046809300a234bc0e08c6b00b2034402e823d1af22bec623845d118e051c031405d812634d202cc161097a0604053405180a2016402e8093010a400c001d187042a000a000c23b000105260a4800083134a4c0004175833e0002063c0c7000100a6014800082db4a0c000413d827a000200fc01f00010036006800082d307dc000416783b600020b0d0bf0001029e0538000816302c4000415fa3620002033c067000100ce019800082030404000415184d200020a6cda90001052e1338000828f34c40004099813200020a2c1a5000105062008000827f24ac000413ba7c2000209bc89f000104ce36b8000824f1a24000412593620002091c1f30001047e3b3800082334d740004115a2060002089c8a90001041e4ce8000820b2e5400040ff85a6000207dd345000103dea30800081e7480c00040eba61e0002073d44f0001038e99c800081a34ea400040cda7820002060d101000102fe8d580008173481400040b38c9e0002057d1e7000102a62c780008147160c000409d8b22000204dc4ad000102463a5800080f3169c00040758b460002039c5a1000101ae2cf800080d3167400040618b0e000202ec00101ae023404980d51d3608ec0278d85200e39e47f8847320161d2c37586a504e2248c1d284990d61016600080930c9e01640138ffe80b303245fa906880a300d47ef8001006a024c0e087f31a5e014406a80d700b2) (q (ReplayFast.packedGroup 6 0x540928001011e004437586f10dee00640998001002a111c01a80ab019a041c00d80050256048420a4005800200542238035011202ac0668107000a34e410480ab0242017a00cc605049e00744be80190cc9001e00a80010146009c014844d000e13ca014c0150002181409180ad004e00a422983e3020e049400886f10dee053404c802b022200041fc8668805702ac05180cd000200c4090816a8053028c00a81250002181421f928d09e6057c13c81d30de20884115813b084219a2013c0010265007612792bd29b100661158238800b0b0c002930304fe00aa002c2c105860df498140038002001406480a300e602740018967008e0fb413b8015800a346400140078de201e2001c005000209d4070800700063a6c112400781464b9a002c00100ba000408e8005000e009c12f4007800a000419a803501560164038817d02e2024c9148006800b0004002900c8023000403c400f800201f2003cedf114e3bba002c00102c2263c7fa4003800201cc05480fc8003005405180050136001c0008173265e000c05484bd2422256417f4001800e005404d80011a32011c6ba83ed001e01ac016400f802a001c0008d19009602ac6ba809b00d200fc007947102fa05c40b2801906a640143f98ef71e8e00448304019801e001c0008d190032458c80140198136001c0008d751a32003ca3887f3002a012c055816502e205f401f80691ab63f947688f17002313bc5768d38801f000404d8007008e0fb403580148003026c042800f0136006400080108033001c01a80d5002a026c03786f1012a012427c4011802a001c00780110dee00d4055806901aa09c409f80fb0de213e4009cd390dc9004603484bd0dba066a007c09b0461001e002809b01b2001c04b8015000a026c00c817300aa16ec4a3805a800f001c04d800f0b62178c2f480190039003e003801501361a0c1f68011001e004c5068b07005100b601990308053052cad686f1003b019ca384013800a026c1f6800f005a1a0c00a805b083a0acc00983230099004e04d8683002a00141f6800f005a004c02d814f0565001e00280d9002a026c00e862b0002012c055800700521a0c1f6800f005a016c238815c805318ac00a80a301360f9c89392c91ade02740cb8062800f007404d8001000d008e07a81bd020500560118029005e008c04d801507d2025c37b8035041a02ac0be803502c605bc78a8ecf00da010c8f68169235900be02280230053001478392cd01b1008e04d802f22d600a4011801507d200148118e7f1fee00640208fb1203211cc30780d524ee000c0a39025092602ac12d8129178900be04d801507d20212014c0390032026c00a83e9005200dc011805321b1008e04d801507d2008c01b803900a100a6930800b243d008e011809b003a0202011c09b004619b47fd88a728e1008e04d80ed039e00bca384015802a449c0118029006616c404d805721b2435c7ab801900a7014c85380d5091a3aea02bc015224e008c01480330b62026c8188f5700a300641394033a05219b481a40298046005400286190bbe17844f7816d006600a400a800513de177c01185e102da00cc3208657224e4c5c068811901d602ac09580508067177c8188023802a16c4002809b006e006401980850c3217944f786f707ba008c01481c9006a0ed405581010aca386c04194bd01f23bac7728d2f1de500a624b80f503ae190200ac015012200a41a68005013a1d041a5833f1326015c022c09b0089015e2d985b10136467c204937522f621740ba4045846200ce4db8056802b007403a92c90136024400a8033020a05040328007006a02ac07280450d8204a415e906a80eb0274002809b233626dc8d083eb0022003c1e7802d24c601d4063802900960b1c159407581360fac00985b5002a1322035c13f224d0076002809b0039019e03385670529019e71287f31c51018e26080668033001404d801880b702a405184bd00cd001604d80d700c60014054806900f657244c54005800a01ac051806100c6035c04d805b1316460496886ad0535016e035806301ae026c02d8281219a49ac841405380a6429c838926b1ca9001606b809b00f601d437b808b25a2064400280aa8117035c031809b012d021e04680cd0d8218e406d407b80c6035c04d804080a7014c5bf8f8f1c95019e063807480c74b6c04d92e7055e16cc04f85b101ae028c0318d5d1ab638a480c856700ce400a031c0a307a6018c6538e27194a1fcc7128067a2f632c403d80a90a3a4842031c0a3036a3e3c6ab8d5904aa4004054851d0309012e04d804a80a73994916908880a3026c0ac8937076a4a9c7a7815b1df5013e5798b17026a05645418ad1028a06dc58040459af2082200fc01f0411008601080b5020101060208ff720320d54714403787ba18c401f808b00d6018c050804500a200dc37b804b08e2079201bc3dd2632022c318835300d2011401b80c70142029c02884c9007e01ac031841d09da013a028c08b0c620d4c022803f07ba01ac03180871eae013e2e38006808b18c41a9808b0142029c1ee864b019a271401180d700a2035403680ab246e021c70d806702aa0c4c0228053009e4dbc37f80e5232e04a4366406781160284028863106a6029c91b803f07ba01ac0318067254d029e034802101e22c1c06340a1807e) (ReplayFast.packedGroup 4 0xc740d8804e803f001c0558001015204dc079801502420294a71803d003e2822012c003020e001c0558003000200940668451003200048f880a4804b003c003812080130004004802480530004129401f82a6497c49d401b80023f84000807e801f003c01580011fc205f4806400f80520004099801b005a3d8c018800f0056007c334820b02a6017c44c802f2165007e0078001005200b47b18133003600ac003820b02a6017c0a2801e805b000c000800f044a25ec2288cc5078217c4099802c80630244008402f82ca3cea016c14d07e100ae00380aa80531bb4008400b83f6002c04340238c8a1a3c3244007800200d4003833500460ca4a67800301be089403b8323112e4f5a011c0990005005600080ae800b001c0558005248600540838001003201e437586f70046018409b80f3011a0034817802702c605f40bc801d1e8634e472e4027a0b605942838f270a3e4132011c00100f21bdc3788007015600540838027005205940bd80231e4e38ec226808f022605c48d68eda805302ac043905a804f000400380ab002a041c0be808d024242c200ec16f02fa3b3a00cc0010649001e00a800100fa0262002c015024a19a40028007019a181400a861f08d6000403c80e101be1bdc05e826b1ade02649b38434800b001c3028123015a))) (q (ReplayFast.packedGroup 3 0x3c66a9010802300440038001002e02ac03c86f70485005e00a80010022038400180070156005c05480b9026e0cd422581210016462480840178002004406f822524aa16c42dd80a5004600a2008c003020e001c05580030036111c00780110242004e06680190c95004600380ab0006006c223800f0002049c22680110242018409b80f3013a1bdc37886eb022600840e58287124218bc1a1822f0026005a00dc01900360094001808922b616ec2d880010c8a029200dc003020e007c000800301e60f642ab8555000e02ac01280a9026e0ffc04486c10242029432592ed0036282412482a501ba0e240628625022a) (q (ReplayFast.packedGroup 2 0x4dc04e9127001e02ec03080f3001200341f8800508a1003600180890002002c09b813300f2003c05a806101e60034008803b16de05348fb80870de640bc00e8026801f0044000800300160184079800901c20374060808f026e027407f8005224e043c1f884508017000408a80150022001c00081210016) (ReplayFast.packedGroup 1 0x701560004009800a8003000c08380110002002c03080f3001200340028224801b0044000800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35659 : (runProg 6 (evenMask 217) (s35659,get4 s35659 0) p35659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h24 h39 h56 h64 h72 h79 h80 h84 h88 h102 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u1 Z3 1)⟩,⟨(R Z985 u84 84),Z4704,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R Z5620 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R Z6778 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z141,Z3881,(R Z7751 u108 108),Z141⟩,⟨(R u93 Z1287 93),Z5014,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1981 39),(R Z5796 u102 102),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u49 Z2895 49),(R (R Z6979 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,Z4169,Z478,Z478⟩,⟨Z1412,Z5147,Z1412,Z1412⟩,⟨Z2191,(R (R Z6246 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7313 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨(R u93 Z1533 93),Z5489,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),Z6512,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3413,Z7522,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u65 Z28 65)⟩,⟨(R u29 Z1051 29),Z4916,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6818 u24 24) u88 88),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4075,Z7782,(R u65 Z232 65)⟩,⟨Z1332,Z5046,Z1332,Z1332⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5868,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2972 u60 60),(R (R Z7108 u24 24) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z503,Z4327,Z503,Z503⟩,⟨(R u124 Z1446 124),Z5178,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,Z6362,Z2235,Z2235⟩,⟨Z3201,Z7345,Z3201,Z3201⟩⟩,⟨⟨Z715,Z4532,Z715,Z715⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6564,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3495,(R Z7560 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,Z7691,(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),Z4968,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1848,Z5715,Z1848,Z1848⟩,⟨Z2769,Z6839,Z2769,Z2769⟩⟩,⟨⟨Z290,Z4102,(R Z7811 u64 64),Z290⟩,⟨Z1356,Z5103,Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z6068,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3019,(R Z7181 u108 108),Z3019,Z3019⟩⟩,⟨⟨Z542,Z4374,Z542,Z542⟩,⟨(R u93 Z1485 93),Z5432,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2266 u60 60),Z6436,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3261,(R Z7377 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u16 Z793 16),Z4571,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5549,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z6630 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,Z7582,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,Z7718,(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),Z4990,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z1880 45),Z5752,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2831,(R (R Z6868 u64 64) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4145,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1386,Z5125,Z1386,Z1386⟩,⟨Z2157,Z6154,Z2157,Z2157⟩,⟨Z3044,(R Z7250 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z570 16),Z4443,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1501 29),Z5458,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),(R (R Z6475 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R Z7503 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z928,Z4651,Z928,Z928⟩,⟨Z1737,Z5593,Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R Z6708 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,(R (R Z7635 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R (R Z7658 u24 24) u88 88),(R u1 Z11 1)⟩,⟨(R u20 Z992 20),Z4730,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1814 u103 103),Z5636,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),(R Z6799 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3885,(R Z7758 u64 64),(R u72 Z174 72)⟩,⟨Z1304,Z5020,Z1304,Z1304⟩,⟨(R u39 Z1990 39),(R Z5805 u102 102),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2928 113),(R Z7015 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,Z4182,Z488,Z488⟩,⟨Z1416,Z5152,Z1416,Z1416⟩,⟨Z2198,Z6256,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7319 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),Z4511,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,Z5497,Z1553,Z1553⟩,⟨(R u109 Z2361 109),(R Z6532 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3452,(R Z7532 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z4953,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4082,Z7787,Z247⟩,⟨Z1341,Z5088,Z1341,Z1341⟩,⟨(R u56 Z2044 56),Z5988,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2979,(R (R Z7113 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z507,(R Z4336 u102 102),Z507,Z507⟩,⟨(R u124 Z1455 124),Z5186,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2239 u108 108),(R (R Z6403 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3208,Z7349,Z3208,Z3208⟩⟩,⟨⟨(R Z721 u80 80),Z4536,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1594 93),Z5527,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6576 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3527,(R (R Z7568 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7697,(R u65 Z66 65)⟩,⟨Z1140,Z4973,Z1140,Z1140⟩,⟨Z1856,(R Z5720 u102 102),Z1856,Z1856⟩,⟨(R (R Z2783 u102 102) u120 120),Z6843,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4115,(R Z7819 u108 108),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨Z2133,Z6118,Z2133,Z2133⟩,⟨(R Z3024 u60 60),(R (R Z7215 u24 24) u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z554,Z4404,Z554,Z554⟩,⟨(R u93 Z1489 93),Z5437,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R (R Z6452 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3294,Z7384,Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4595 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5554 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6640 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R Z7604 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,Z7733,(R u1 Z104 1)⟩,⟨Z1193,Z4996,Z1193,Z1193⟩,⟨Z1931,(R Z5759 u102 102),Z1931,Z1931⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6877 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z429 u13 13),Z4150,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1392,(R Z5129 u102 102),Z1392,Z1392⟩,⟨Z2161,Z6182,Z2161,Z2161⟩,⟨(R u124 Z3082 124),Z7259,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z574,Z4452,Z574,Z574⟩,⟨(R u29 Z1505 29),(R Z5464 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3331,(R (R Z7507 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R Z933 u84 84),Z4656,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1759 u102 102),(R Z5599 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2554 113),Z6750,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,(R (R Z7639 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R Z7662 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u20 Z999 20),Z4907,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z6805 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,Z4052,Z7770,Z182⟩,⟨Z1316,(R Z5027 u102 102),Z1316,Z1316⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5816 u102 102),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2946,Z7064,Z2946,Z2946⟩⟩,⟨⟨Z495,Z4187,Z495,Z495⟩,⟨(R u20 Z1424 20),(R Z5159 u102 102),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2210 u47 47),(R Z6266 u108 108),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3158,(R (R Z7332 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4518 u102 102),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1557 29),Z5508,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6540,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R Z7546 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R Z4957 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1835,Z5693,Z1835,Z1835⟩,⟨Z2734,Z6829,Z2734,Z2734⟩⟩,⟨⟨Z267,(R Z4088 u102 102),(R Z7798 u108 108),Z267⟩,⟨Z1347,Z5092,Z1347,Z1347⟩,⟨Z2083,(R Z6004 u108 108),Z2083,Z2083⟩,⟨(R u124 Z2986 124),Z7122,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z511,Z4351,Z511,Z511⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2246,Z6412,Z2246,Z2246⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7363 u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4548,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5535,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6586,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,(R (R Z7572 u24 24) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R Z7705 u108 108),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z4979,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1865 u108 108),Z5733,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,Z6850,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z380 72),Z4130,(R Z7824 u108 108),(R u72 Z380 72)⟩,⟨Z1369,Z5114,Z1369,Z1369⟩,⟨Z2140,Z6131,Z2140,Z2140⟩,⟨(R u124 Z3030 124),(R (R Z7232 u24 24) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4422,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3302 124),(R (R Z7489 u24 24) u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4603 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5567,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,Z7618,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R Z7740 u64 64),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z5002,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,Z5772,Z1940,Z1940⟩,⟨(R u56 Z2846 56),(R Z6958 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4155 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5136,Z1396,Z1396⟩,⟨Z2182,Z6196,Z2182,Z2182⟩,⟨(R u124 Z3089 124),(R Z7272 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4470,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1509 29),Z5471,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z942 20),Z4672,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1763 u102 102),Z5606,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2558 113),Z6758,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R (R Z7643 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u65 Z24 65)⟩,⟨(R u20 Z1009 20),Z4911,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1823,(R Z5654 u102 102),Z1823,Z1823⟩,⟨Z2628,(R Z6811 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4068,(R Z7776 u108 108),(R u1 Z195 1)⟩,⟨Z1327,Z5040,Z1327,Z1327⟩,⟨(R u39 Z2031 39),Z5846,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2965,Z7089,Z2965,Z2965⟩⟩,⟨⟨Z499,Z4322,Z499,Z499⟩,⟨Z1440,Z5172,Z1440,Z1440⟩,⟨Z2229,Z6278,Z2229,Z2229⟩,⟨(R Z3182 u64 64),(R (R Z7338 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5515,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u16 Z2453 16),Z6546,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3465,Z7552,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z1114,Z4964,Z1114,Z1114⟩,⟨Z1840,(R Z5708 u102 102),Z1840,Z1840⟩,⟨(R u56 Z2748 56),Z6833,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z281,Z4098,Z7804,Z281⟩,⟨Z1352,Z5097,Z1352,Z1352⟩,⟨(R u45 Z2095 45),(R (R Z6054 u24 24) u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2991,Z7159,Z2991,Z2991⟩⟩,⟨⟨Z522,Z4366,Z522,Z522⟩,⟨(R u29 Z1477 29),Z5425,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,(R Z6422 u108 108),Z2253,Z2253⟩,⟨Z3246,(R Z7370 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4561,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R Z1654 u88 88),Z5541,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2510 113),Z6606,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3539,(R (R Z7576 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R Z7712 u108 108),(R u1 Z89 1)⟩,⟨Z1160,Z4984,Z1160,Z1160⟩,⟨(R Z1870 u108 108),Z5741,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2796 56),Z6857,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4136,(R Z7839 u64 64),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1382,(R Z5118 u102 102),Z1382,Z1382⟩,⟨Z2150,Z6140,Z2150,Z2150⟩,⟨(R u124 Z3034 124),Z7242,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z565,Z4430,Z565,Z565⟩,⟨(R u93 Z1497 93),Z5452,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3314 u120 120),Z7496,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u20 Z895 20),(R Z4616 u102 102),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1730,Z5576,Z1730,Z1730⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3594,(R Z7629 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,Z7744,(R u65 Z128 65)⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨Z1947,Z5778,Z1947,Z1947⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z6973 u24 24) u88 88),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z471,Z4164,Z471,Z471⟩,⟨Z1408,Z5141,Z1408,Z1408⟩,⟨(R Z2186 u108 108),Z6216,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7284,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4479 u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1529 93),(R Z5476 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2335 45),Z6496,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3355,Z7517,Z3355,Z3355⟩⟩,⟨⟨Z979,Z4691,Z979,Z979⟩,⟨(R u39 Z1782 39),Z5612,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2586 49),(R (R Z6767 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3647,(R (R Z7647 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R (R Z7654 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R Z986 u84 84),Z4706,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,(R Z5623 u102 102),Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z6793,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3882,(R (R Z7753 u64 64) u108 108),(R u20 Z161 20)⟩,⟨(R u93 Z1292 93),Z5015,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),(R Z5797 u102 102),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2901 49),Z6986,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z480,Z4170,Z480,Z480⟩,⟨Z1413,(R Z5148 u102 102),Z1413,Z1413⟩,⟨Z2192,(R (R Z6248 u24 24) u88 88),Z2192,Z2192⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7315,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z594,Z4506,Z594,Z594⟩,⟨(R u93 Z1534 93),Z5492,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z6520,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3417,(R Z7524 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R (R Z7673 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),Z4919,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,(R Z5663 u102 102),Z1828,Z1828⟩,⟨Z2681,(R (R Z6819 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),Z4078,Z7783,(R u65 Z233 65)⟩,⟨Z1333,Z5049,Z1333,Z1333⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5980,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2973 124),(R (R Z7109 u24 24) u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z504,Z4328,Z504,Z504⟩,⟨(R u124 Z1449 124),Z5181,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2236 u108 108),Z6366,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3205,(R Z7346 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R Z718 u80 80),Z4533,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1583 93),Z5522,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6572,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3498,(R Z7563 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7692,(R u65 Z63 65)⟩,⟨Z1128,Z4969,Z1128,Z1128⟩,⟨Z1850,Z5716,Z1850,Z1850⟩,⟨Z2778,Z6840,Z2778,Z2778⟩⟩,⟨⟨(R Z298 u102 102),Z4103,(R Z7814 u64 64),(R Z298 u102 102)⟩,⟨Z1357,Z5104,Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6080,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3021 u60 60),(R Z7187 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z546,Z4378,Z546,Z546⟩,⟨(R u93 Z1486 93),Z5433,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2267 u60 60),(R Z6448 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3263,(R Z7378 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z796 16),Z4572,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6632 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,Z7583,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,(R Z7722 u64 64),(R u1 Z101 1)⟩,⟨(R Z1172 u24 24),Z4991,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5754 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6869,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,⟨Z1388,Z5126,Z1388,Z1388⟩,⟨Z2158,Z6156,Z2158,Z2158⟩,⟨Z3051,Z7251,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z571 16),Z4446,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1502 29),Z5459,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,(R (R Z7504 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z930 u84 84),Z4652,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z6712 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3615,(R (R (R Z7636 u24 24) u88 88) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z16 1)⟩,⟨(R u20 Z993 20),Z4731,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1815,Z5637,Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6800,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z176,Z3886,Z7759,Z176⟩,⟨Z1307,(R Z5022 u102 102),Z1307,Z1307⟩,⟨(R u39 Z1993 39),(R Z5806 u102 102),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2933 113),(R Z7017 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z489,Z4183,Z489,Z489⟩,⟨(R u20 Z1418 20),Z5155,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2199,Z6258,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7320 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4514,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1554 29),Z5498,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),Z6534,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3454,Z7534,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R (R Z7678 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z4954,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5675 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2719 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z257,Z4084,(R Z7790 u64 64),Z257⟩,⟨Z1343,Z5089,Z1343,Z1343⟩,⟨(R u56 Z2047 56),Z5992,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2983 124),(R (R Z7114 u24 24) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z508,Z4342,Z508,Z508⟩,⟨(R u124 Z1458 124),Z5192,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2240 u108 108),(R (R Z6404 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3209,Z7356,Z3209,Z3209⟩⟩,⟨⟨Z722,Z4545,Z722,Z722⟩,⟨(R Z1604 u79 79),Z5530,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2492 49),Z6578,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3528,(R (R Z7569 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7699,(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z4974,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1857,(R Z5723 u102 102),Z1857,Z1857⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6847 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4116,(R Z7821 u108 108),(R u72 Z329 72)⟩,⟨Z1362,Z5109,Z1362,Z1362⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨(R u124 Z3026 124),(R (R Z7227 u24 24) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z558,Z4414,Z558,Z558⟩,⟨(R u93 Z1490 93),Z5438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R (R Z6454 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3296 124),Z7386,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4596 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5557 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6648 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,(R Z7612 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7734 u108 108),(R u65 Z115 65)⟩,⟨Z1194,Z4997,Z1194,Z1194⟩,⟨Z1934,(R Z5760 u102 102),Z1934,Z1934⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6880 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5131,Z1393,Z1393⟩,⟨Z2162,(R (R Z6186 u24 24) u88 88),Z2162,Z2162⟩,⟨(R u124 Z3083 124),Z7260,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z575,Z4462,Z575,Z575⟩,⟨(R u29 Z1506 29),Z5466,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3333,(R (R Z7508 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z934,Z4667,Z934,Z934⟩,⟨(R Z1760 u102 102),Z5601,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2555 113),Z6751,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,(R (R Z7640 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7663 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u20 Z1003 20),Z4908,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1820,Z5646,Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4062,Z7771,(R u72 Z185 72)⟩,⟨Z1321,(R Z5028 u102 102),Z1321,Z1321⟩,⟨(R (R u39 Z2001 39) u47 47),Z5841,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2952,(R (R Z7083 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨Z496,Z4188,Z496,Z496⟩,⟨Z1425,(R Z5160 u102 102),Z1425,Z1425⟩,⟨(R Z2211 u47 47),(R Z6268 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3179 u64 64),(R (R Z7334 u24 24) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4519 u102 102),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1564 29),Z5510,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),(R Z6542 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3460,(R Z7547 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R Z7682 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1091,Z4959,Z1091,Z1091⟩,⟨Z1836,Z5697,Z1836,Z1836⟩,⟨(R u56 Z2736 56),Z6830,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z269 u8 8),Z4094,(R Z7799 u108 108),(R Z269 u8 8)⟩,⟨Z1348,(R Z5093 u102 102),Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z6008,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R Z7138 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨(R u29 Z1470 29),Z5421,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2247,Z6414,Z2247,Z2247⟩,⟨(R (R Z3235 u47 47) u64 64),Z7364,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4550,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1639,Z5536,Z1639,Z1639⟩,⟨(R u113 Z2507 113),Z6588,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3534,(R (R Z7573 u24 24) u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,Z7706,(R u65 Z71 65)⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨(R Z1866 u108 108),Z5736,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6851,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u72 Z383 72),Z4131,(R (R Z7826 u64 64) u108 108),(R u72 Z383 72)⟩,⟨Z1370,Z5115,Z1370,Z1370⟩,⟨Z2144,Z6132,Z2144,Z2144⟩,⟨(R u124 Z3031 124),(R (R Z7233 u24 24) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z562,Z4426,Z562,Z562⟩,⟨(R u93 Z1494 93),Z5444,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3303 124),Z7490,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4604 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6668,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z7622 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R Z7741 u108 108),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),(R Z5003 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,Z5773,Z1943,Z1943⟩,⟨(R u56 Z2852 56),(R (R Z6959 u24 24) u88 88),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z455,(R Z4156 u102 102),Z455,Z455⟩,⟨Z1401,Z5137,Z1401,Z1401⟩,⟨(R Z2183 u108 108),Z6198,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3091 124),(R Z7273 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z579,Z4471,Z579,Z579⟩,⟨(R u29 Z1510 29),Z5472,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3341,Z7512,Z3341,Z3341⟩⟩,⟨⟨(R u20 Z943 20),Z4675,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1765,(R Z5608 u102 102),Z1765,Z1765⟩,⟨Z2574,Z6761,Z2574,Z2574⟩,⟨Z3641,(R (R Z7644 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z25 65)⟩,⟨Z1042,(R Z4912 u102 102),Z1042,Z1042⟩,⟨Z1824,Z5656,Z1824,Z1824⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6812,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,(R Z7777 u108 108),(R u65 Z221 65)⟩,⟨Z1328,Z5041,Z1328,Z1328⟩,⟨(R u39 Z2032 39),Z5852,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2967 u60 60),Z7091,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z500,Z4323,Z500,Z500⟩,⟨Z1442,Z5173,Z1442,Z1442⟩,⟨Z2231,Z6288,Z2231,Z2231⟩,⟨Z3183,(R (R Z7339 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z671,Z4528,Z671,Z671⟩,⟨(R u29 Z1568 29),Z5516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6548,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3467,(R Z7556 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7688,(R u1 Z43 1)⟩,⟨(R Z1117 u24 24),Z4965,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1843,Z5710,Z1843,Z1843⟩,⟨(R u56 Z2749 56),Z6834,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z284 72),Z4099,(R Z7807 u64 64),(R u72 Z284 72)⟩,⟨Z1353,Z5100,Z1353,Z1353⟩,⟨(R u45 Z2096 45),(R (R Z6056 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2997,(R Z7162 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),Z4367,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1481 29),Z5426,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2255,(R Z6424 u108 108),Z2255,Z2255⟩,⟨Z3258,Z7373,Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4566,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R Z1655 u80 80),(R Z5542 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6608,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7713 u108 108),(R u1 Z90 1)⟩,⟨Z1167,Z4985,Z1167,Z1167⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6863 u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4138,(R Z7845 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨Z1383,Z5120,Z1383,Z1383⟩,⟨Z2151,(R Z6142 u108 108),Z2151,Z2151⟩,⟨(R u124 Z3035 124),Z7243,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4434 u102 102),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1498 93),Z5454,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),(R (R Z6470 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R Z7500 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z908,(R Z4618 u102 102),Z908,Z908⟩,⟨Z1734,Z5579,Z1734,Z1734⟩,⟨(R u49 Z2531 49),Z6692,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,(R Z7631 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R Z7747 u64 64),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z5010,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,Z5781,Z1948,Z1948⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z6974 u24 24) u88 88),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z472,Z4166,Z472,Z472⟩,⟨Z1409,Z5142,Z1409,Z1409⟩,⟨Z2187,Z6220,Z2187,Z2187⟩,⟨(R u124 Z3100 124),(R Z7289 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4487,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1530 93),(R Z5479 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),Z6500,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,Z7518,Z3359,Z3359⟩⟩,⟨⟨Z980,Z4692,Z980,Z980⟩,⟨(R u39 Z1783 39),Z5616,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2587 49),Z6768,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3651,(R (R Z7648 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R (R Z7655 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z988,Z4707,Z988,Z988⟩,⟨(R Z1812 u103 103),Z5632,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3883,Z7754,(R Z163 u8 8)⟩,⟨(R u93 Z1293 93),Z5016,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),(R Z5800 u102 102),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2907 49),(R Z6994 u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z483,Z4171,Z483,Z483⟩,⟨Z1414,Z5150,Z1414,Z1414⟩,⟨Z2193,Z6254,Z2193,Z2193⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7316,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z599,Z4507,Z599,Z599⟩,⟨(R u93 Z1535 93),Z5493,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z6524,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3420,Z7526,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R Z7674 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),Z4920,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,Z5666,Z1829,Z1829⟩,⟨(R u113 Z2708 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4079,Z7785,(R u65 Z239 65)⟩,⟨Z1335,Z5050,Z1335,Z1335⟩,⟨Z2041,(R (R Z5982 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u124 Z2975 124),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z505,(R Z4334 u102 102),Z505,Z505⟩,⟨Z1451,Z5182,Z1451,Z1451⟩,⟨(R Z2237 u108 108),Z6368,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3206,Z7347,Z3206,Z3206⟩⟩,⟨⟨(R Z719 u80 80),Z4534,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5523 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2485 u80 80),(R Z6574 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3503,(R Z7565 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,Z7693,(R u65 Z64 65)⟩,⟨Z1131,(R Z4970 u102 102),Z1131,Z1131⟩,⟨Z1851,(R Z5718 u102 102),Z1851,Z1851⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6841 u108 108),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z300,Z4104,(R Z7816 u64 64),Z300⟩,⟨Z1358,Z5105,Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6106,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3022 u60 60),(R (R Z7203 u24 24) u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z547,Z4402,Z547,Z547⟩,⟨(R u93 Z1487 93),(R Z5434 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2268 u60 60),(R (R Z6450 u24 24) u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3291 124),(R Z7379 u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4587,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5552 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6635 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,Z7584,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3849,Z7724,(R u1 Z102 1)⟩,⟨(R Z1173 u24 24),Z4992,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5755 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2835 u120 120),(R Z6873 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨Z2159,Z6162,Z2159,Z2159⟩,⟨(R u124 Z3079 124),Z7252,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4450,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1503 29),Z5462,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),(R (R Z6478 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z931 u84 84),Z4654,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1754,Z5597,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,(R (R Z7637 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u1 Z18 1)⟩,⟨(R u20 Z997 20),Z4732,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1817 u103 103),Z5638,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4050,(R Z7762 u64 64),(R u72 Z178 72)⟩,⟨Z1309,(R Z5023 u102 102),Z1309,Z1309⟩,⟨(R u39 Z1996 39),(R Z5809 u102 102),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2934 113),Z7027,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,Z4184,Z491,Z491⟩,⟨Z1419,Z5156,Z1419,Z1419⟩,⟨Z2203,Z6260,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7328,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4515,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),Z5501,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z6535,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3455,Z7537,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3726,(R (R Z7679 u24 24) u88 88),Z35⟩,⟨(R u93 Z1082 93),Z4955,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R Z5678 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2726 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z265,(R Z4086 u102 102),(R Z7795 u64 64),Z265⟩,⟨Z1344,Z5090,Z1344,Z1344⟩,⟨(R u72 Z2074 72),Z5996,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z2984 124),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z509,Z4343,Z509,Z509⟩,⟨(R Z1460 u84 84),Z5418,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2243,Z6408,Z2243,Z2243⟩,⟨Z3211,(R Z7361 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4546,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z6580,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3530,(R (R Z7570 u24 24) u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,Z7700,(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),Z4977,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,(R Z5724 u102 102),Z1860,Z1860⟩,⟨(R Z2785 u102 102),Z6848,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u72 Z332 72),Z4118,(R (R Z7822 u64 64) u108 108),(R u72 Z332 72)⟩,⟨Z1364,Z5110,Z1364,Z1364⟩,⟨Z2138,(R (R Z6122 u24 24) u88 88),Z2138,Z2138⟩,⟨(R u124 Z3028 124),(R (R Z7230 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4418,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1491 93),Z5441,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6456 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u124 Z3297 124),(R Z7391 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4599 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5558 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,(R Z7613 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,Z7735,(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z5000,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1936,Z5768,Z1936,Z1936⟩,⟨(R u56 Z2841 56),(R (R Z6905 u24 24) u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5132,Z1394,Z1394⟩,⟨Z2171,(R (R Z6188 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u124 Z3085 124),(R Z7265 u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4463,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1507 29),Z5467,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R (R Z6486 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3335,(R (R Z7509 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z936,Z4668,Z936,Z936⟩,⟨(R Z1761 u102 102),Z5602,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R (R Z7641 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R (R Z7664 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u20 Z1004 20),Z4909,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6807,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4063,Z7772,(R Z191 u84 84)⟩,⟨Z1322,Z5036,Z1322,Z1322⟩,⟨(R (R u39 Z2003 39) u47 47),Z5842,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2953,Z7086,Z2953,Z2953⟩⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨(R u20 Z1427 20),(R Z5163 u102 102),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2212 u47 47),Z6270,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3180 u64 64),(R (R (R Z7336 u24 24) u88 88) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4520 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5511,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2435,(R Z6543 u108 108),Z2435,Z2435⟩,⟨Z3462,(R Z7550 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z40 1)⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨(R u56 Z2737 56),Z6831,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4095,(R Z7800 u108 108),(R u72 Z275 72)⟩,⟨Z1349,Z5095,Z1349,Z1349⟩,⟨(R u45 Z2089 45),Z6016,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2988 124),(R Z7145 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4362,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 Z1473 29),(R Z5422 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2249,Z6416,Z2249,Z2249⟩,⟨(R Z3237 u47 47),Z7368,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4551,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨Z1645,Z5537,Z1645,Z1645⟩,⟨(R u113 Z2508 113),Z6594,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,(R (R Z7574 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z7707,Z87⟩,⟨(R Z1147 u88 88),Z4981,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1868 u108 108),Z5737,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6855 u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u72 Z386 72),Z4134,Z7833,(R u72 Z386 72)⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨(R u124 Z3032 124),(R (R Z7235 u24 24) u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4427,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1495 93),(R Z5445 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3306,(R Z7494 u108 108),Z3306,Z3306⟩⟩,⟨⟨Z883,(R Z4614 u102 102),Z883,Z883⟩,⟨Z1723,Z5571,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z6672 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,Z7624,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,Z7742,(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z5005,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1945,Z5774,Z1945,Z1945⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6971 u24 24) u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,⟨Z1406,Z5138,Z1406,Z1406⟩,⟨(R Z2184 u108 108),Z6200,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3093 124),(R Z7274 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z580,Z4472,Z580,Z580⟩,⟨(R u93 Z1527 93),(R Z5474 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z6494,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,(R Z7515 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u20 Z944 20),Z4676,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u39 Z1770 39),Z5610,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),(R Z6763 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3642,(R (R (R Z7645 u24 24) u88 88) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z4914,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5657,Z1825,Z1825⟩,⟨(R u124 Z2662 124),Z6813,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4071,(R Z7778 u108 108),(R u65 Z226 65)⟩,⟨Z1329,Z5042,Z1329,Z1329⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5855,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2969 u60 60),(R Z7094 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z501,Z4325,Z501,Z501⟩,⟨(R u124 Z1443 124),Z5176,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2232,(R (R Z6354 u24 24) u88 88),Z2232,Z2232⟩,⟨Z3195,(R (R Z7341 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z682 16),Z4530,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5519,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2469,Z6552,Z2469,Z2469⟩,⟨Z3470,Z7557,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7689,(R u1 Z44 1)⟩,⟨(R Z1118 u24 24),Z4966,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1845,Z5711,Z1845,Z1845⟩,⟨(R u56 Z2750 56),Z6835,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z285 72),Z4100,Z7808,(R u72 Z285 72)⟩,⟨Z1354,Z5101,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6062,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z7163,Z2999,Z2999⟩⟩,⟨⟨Z536,Z4368,Z536,Z536⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5429,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2257,Z6428,Z2257,Z2257⟩,⟨Z3259,Z7375,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z789 16),Z4568,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5544,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6611,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3542,Z7580,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7714 u108 108),(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),Z4986,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5745,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2807 39),(R Z6864 u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4142,(R Z7847 u64 64),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1384,Z5121,Z1384,Z1384⟩,⟨Z2152,Z6146,Z2152,Z2152⟩,⟨Z3041,Z7248,Z3041,Z3041⟩⟩,⟨⟨Z567,(R Z4435 u102 102),Z567,Z567⟩,⟨(R u93 Z1499 93),(R Z5455 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),(R (R Z6472 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R (R Z7501 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z926,(R Z4619 u102 102),Z926,Z926⟩,⟨Z1735,Z5580,Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6696,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3596,(R (R Z7633 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7748 u108 108),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z5011,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,Z5782,Z1949,Z1949⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z6975 u24 24) u88 88) u108 108),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z473,Z4167,Z473,Z473⟩,⟨Z1410,Z5143,Z1410,Z1410⟩,⟨(R Z2188 u108 108),Z6238,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7308 u24 24) u88 88),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4494,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1531 93),(R Z5480 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R Z6506 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,Z7519,Z3373,Z3373⟩⟩,⟨⟨(R Z983 u84 84),Z4702,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R Z5618 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6771,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3652,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R (R Z7656 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u20 Z991 20),Z4708,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1813 u103 103),Z5633,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z6795,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3884,Z7757,(R u72 Z172 72)⟩,⟨(R u93 Z1299 93),Z5019,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1987 39),(R Z5801 u102 102),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R Z7009 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z486,Z4172,Z486,Z486⟩,⟨(R u20 Z1415 20),Z5151,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2197,Z6255,Z2197,Z2197⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7318,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z605,Z4510,Z605,Z605⟩,⟨(R u93 Z1536 93),Z5494,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z6528,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3422,(R Z7530 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R (R Z7675 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z4952,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5667,Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,Z4080,(R Z7786 u64 64),Z244⟩,⟨Z1336,Z5056,Z1336,Z1336⟩,⟨(R u56 Z2042 56),(R (R Z5984 u24 24) u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2976 124),(R (R Z7112 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z506,(R Z4335 u102 102),Z506,Z506⟩,⟨(R u124 Z1452 124),Z5185,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2238 u108 108),(R (R Z6402 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3207,Z7348,Z3207,Z3207⟩⟩,⟨⟨(R Z720 u80 80),Z4535,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z5526,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6575 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3506,(R (R Z7567 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R Z7696 u64 64),(R u65 Z65 65)⟩,⟨Z1139,Z4972,Z1139,Z1139⟩,⟨Z1854,(R Z5719 u102 102),Z1854,Z1854⟩,⟨(R Z2782 u120 120),Z6842,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4114,(R Z7818 u108 108),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1359,(R Z5106 u102 102),Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z6114,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3023 u60 60),Z7210,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z548,Z4403,Z548,Z548⟩,⟨(R u93 Z1488 93),Z5436,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),(R (R Z6451 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3293,Z7383,Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4593 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5553 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6636 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3569,(R Z7587 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3852,(R Z7726 u64 64),(R u1 Z103 1)⟩,⟨Z1187,(R Z4993 u102 102),Z1187,Z1187⟩,⟨Z1930,(R Z5756 u102 102),Z1930,Z1930⟩,⟨(R (R Z2836 u103 103) u120 120),Z6875,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1391,Z5128,Z1391,Z1391⟩,⟨Z2160,Z6170,Z2160,Z2160⟩,⟨(R u124 Z3080 124),(R Z7258 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z573,Z4451,Z573,Z573⟩,⟨(R u29 Z1504 29),Z5463,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R (R Z7506 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z932 u84 84),Z4655,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1758,Z5598,Z1758,Z1758⟩,⟨(R u113 Z2553 113),Z6748,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,(R (R Z7638 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R (R Z7661 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z998 20),Z4906,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1818,Z5641,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6802,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4051,(R Z7769 u108 108),(R u72 Z180 72)⟩,⟨Z1311,(R Z5024 u102 102),Z1311,Z1311⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5810 u102 102),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2942,Z7054,Z2942,Z2942⟩⟩,⟨⟨Z492,Z4186,Z492,Z492⟩,⟨(R u20 Z1421 20),(R Z5158 u102 102),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2209,Z6262,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7330,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z615 u108 108),Z4516,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5502,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2409 109),Z6536,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R Z7538 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R (R Z7680 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4956,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z5679 u102 102),Z1834,Z1834⟩,⟨Z2731,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z266,(R Z4087 u102 102),(R Z7797 u108 108),Z266⟩,⟨Z1345,Z5091,Z1345,Z1345⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6000,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z2985 124),Z7118,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z510,Z4350,Z510,Z510⟩,⟨(R u29 Z1468 29),Z5419,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,Z6410,Z2244,Z2244⟩,⟨(R (R Z3232 u47 47) u64 64),Z7362,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4547,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u16 Z1618 16),(R Z5533 u102 102),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2505 49),Z6584,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R Z7704 u64 64),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z4978,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1863,Z5732,Z1863,Z1863⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6849 u108 108),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4119,(R Z7823 u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨Z1368,Z5113,Z1368,Z1368⟩,⟨Z2139,(R (R Z6124 u24 24) u88 88),Z2139,Z2139⟩,⟨(R u124 Z3029 124),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4419,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1492 93),Z5442,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,(R Z7394 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4602 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5566,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6660,Z2522,Z2522⟩,⟨Z3577,(R (R Z7617 u64 64) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7736,(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z5001,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1937,Z5769,Z1937,Z1937⟩,⟨(R u56 Z2843 56),(R (R Z6947 u24 24) u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4154 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5133,Z1395,Z1395⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨(R u124 Z3087 124),Z7266,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4466,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1508 29),Z5468,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,(R (R Z7510 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z941 20),Z4671,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1762,Z5603,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6753,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z23 65)⟩,⟨(R u20 Z1005 20),Z4910,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6810,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z4066,Z7774,Z194⟩,⟨Z1323,Z5037,Z1323,Z1323⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨Z2964,(R Z7088 u108 108),Z2964,Z2964⟩⟩,⟨⟨Z498,Z4318,Z498,Z498⟩,⟨(R u20 Z1430 20),(R Z5164 u102 102),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2214 u47 47),Z6272,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3181 u64 64),(R (R Z7337 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4526,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5512 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2448 16),(R Z6544 u108 108),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3464,(R (R Z7551 u64 64) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1101,Z4961,Z1101,Z1101⟩,⟨Z1838,Z5701,Z1838,Z1838⟩,⟨(R u56 Z2746 56),(R Z6832 u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4096,(R Z7801 u108 108),(R u72 Z276 72)⟩,⟨Z1350,Z5096,Z1350,Z1350⟩,⟨(R u45 Z2090 45),Z6024,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2990,Z7158,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z519 15),Z4364,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1474 29),Z5424,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2251,Z6418,Z2251,Z2251⟩,⟨Z3242,(R Z7369 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4552,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5540,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z6604 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,(R (R Z7575 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7711 u64 64),Z88⟩,⟨Z1148,(R Z4982 u102 102),Z1148,Z1148⟩,⟨(R Z1869 u108 108),Z5738,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6856 u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z392 72),Z4135,(R Z7836 u64 64),(R u72 Z392 72)⟩,⟨Z1381,Z5117,Z1381,Z1381⟩,⟨Z2146,Z6136,Z2146,Z2146⟩,⟨(R u124 Z3033 124),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4428,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1496 93),Z5449,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3309 124),Z7495,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4615 u102 102),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3593,(R Z7626 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,Z7743,(R u65 Z127 65)⟩,⟨Z1200,Z5006,Z1200,Z1200⟩,⟨Z1946,Z5777,Z1946,Z1946⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z6972 u24 24) u88 88),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z462,Z4163,Z462,Z462⟩,⟨Z1407,(R Z5139 u102 102),Z1407,Z1407⟩,⟨(R Z2185 u108 108),Z6212,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3096 124),Z7278,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z581,(R Z4478 u102 102),Z581,Z581⟩,⟨(R u93 Z1528 93),(R Z5475 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z6495,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z7516,Z3352,Z3352⟩⟩,⟨⟨Z962,Z4687,Z962,Z962⟩,⟨(R u39 Z1771 39),Z5611,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2578 49),Z6765,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,(R (R Z7646 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),Z4915,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨(R u124 Z2668 124),(R Z6817 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4074,(R (R Z7781 u64 64) u108 108),(R u65 Z227 65)⟩,⟨Z1330,Z5045,Z1330,Z1330⟩,⟨(R u39 Z2035 39),Z5862,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2970 u60 60),(R (R Z7095 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z502,Z4326,Z502,Z502⟩,⟨Z1445,Z5177,Z1445,Z1445⟩,⟨Z2233,(R (R Z6356 u24 24) u88 88),Z2233,Z2233⟩,⟨Z3198,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z696 u13 13),Z4531,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1580 93),Z5520,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2475,Z6556,Z2475,Z2475⟩,⟨Z3493,Z7558,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7690 u108 108),(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),Z4967,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1847,Z5712,Z1847,Z1847⟩,⟨Z2754,(R Z6838 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z287 72),Z4101,Z7809,(R u72 Z287 72)⟩,⟨Z1355,Z5102,Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z6066,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z7177,Z3018,Z3018⟩⟩,⟨⟨Z541,Z4370,Z541,Z541⟩,⟨(R u93 Z1484 93),Z5430,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2265 u60 60),Z6434,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3260,(R Z7376 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z790 16),Z4570,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5546,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6616,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3543,(R Z7581 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R (R Z7717 u64 64) u108 108),(R u1 Z92 1)⟩,⟨(R Z1170 u24 24),Z4989,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z1879 45),Z5746,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2828,(R Z6867 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4143,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1385,Z5122,Z1385,Z1385⟩,⟨Z2156,Z6148,Z2156,Z2156⟩,⟨Z3042,Z7249,Z3042,Z3042⟩⟩,⟨⟨Z569,Z4442,Z569,Z569⟩,⟨Z1500,Z5457,Z1500,Z1500⟩,⟨(R u109 Z2321 109),(R (R Z6474 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R (R Z7502 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z927,(R Z4620 u102 102),Z927,Z927⟩,⟨Z1736,Z5586,Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6704,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,(R (R Z7634 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R Z7749 u108 108),Z139⟩,⟨(R u93 Z1286 93),(R Z5012 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,Z5788,Z1950,Z1950⟩,⟨Z2893,(R (R Z6976 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z475,Z4168,Z475,Z475⟩,⟨Z1411,Z5146,Z1411,Z1411⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7311,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z585,Z4495,Z585,Z585⟩,⟨(R u93 Z1532 93),Z5488,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),(R Z6508 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3403,(R Z7521 u64 64),Z3403,Z3403⟩⟩,⟨⟨(R Z984 u84 84),Z4703,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,(R Z5619 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R Z6772 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3653,(R (R Z7652 u24 24) u88 88),Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35659 ok35659)
