import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s31718 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1116999920441557020) (lf 90119) (lf 90119)) (node (lf 846771849111306380) (lf 9297933724652820332584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443449493) (lf 129752774836292) (lf 16443449493) (lf 16443449493)) (node (lf 136905641320629) (lf 1153052357631524902) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 900812293645844612) (lf 819749694678155308) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135801968320663) (lf 9371846805035894243374) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 7305577260705321746440) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933528) (lf 8707836094666878156880) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99516339626117) (lf 1144037461594194016) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325175) (lf 1130531058946473992) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 1153040261258608652) (lf 1925315) (lf 1925315)) (lf 3293449)) (node (node (lf 99517413499013) (lf 117659287601196) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906121) (lf 16845553686) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 17181098006) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 12215148598) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 8265006128515753967656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748119) (lf 1130533262130511942) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511283) (lf 129756331606096) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9887652997285959254020) (lf 918829992434565166) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564861) (lf 8265060178308352278580) (lf 1564861) (lf 1564861)) (node (lf 1810589) (lf 129751499767816) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131196) (lf 1153052362329145452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870385950048390) (lf 123155772080156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953832472922519257092) (lf 16845471756) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443580645) (lf 972855590743736334) (lf 16443580645) (lf 16443580645)) (lf 3490077)) (node (node (lf 100616656707719) (lf 105565196386356) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 1130531060825522212) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1153052356557783062) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3309923))) (node (node (node (lf 738671712145571973) (lf 14362894422) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12148170899) (lf 9371954888128416448552) (lf 12148170899) (lf 12148170899)) (node (lf 5973401673) (lf 1107999867945271376) (lf 5973401673) (lf 5973401673)) (node (lf 136905775308983) (lf 17181818990) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 112711552966797) (lf 1116992774085738550) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548349) (lf 9150548936441364922432) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 8560226073697495678984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099733975230)) (node (node (lf 10478164980977407000588) (lf 7527082315773431414812) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1646665) (lf 698140415144149006) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9932668948) (lf 15638257831) (lf 15638257831)) (lf 3391797)) (node (node (lf 2751766537) (lf 109964048269376) (lf 2751766537) (lf 2751766537)) (node (lf 7449747471) (lf 1098969578946330662) (lf 7449747471) (lf 7449747471)) (node (lf 140203773452463) (lf 140748494766116) (lf 140203773452463) (lf 140203773452463)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 878296496611885096) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319574676) (lf 7896107278036934131756) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 761939) (lf 1071986464089030764) (lf 761939) (lf 761939)) (node (lf 66528440295513) (lf 140751984590916) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1712269) (lf 963882483530252364) (lf 1712269) (lf 1712269)) (node (lf 12685058205) (lf 1130481580922486792) (lf 12685058205) (lf 12685058205)) (node (lf 15101272273) (lf 114358605185036) (lf 15101272273) (lf 15101272273)) (lf 3162371)) (node (node (lf 1351843) (lf 98967321215016) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 1107970730014720014) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 6125057705276382412822) (lf 136904835899561) (lf 136904835899561)) (lf 3227973)) (node (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 123709085556937) (lf 15973179502) (lf 123709085556937) (lf 123709085556937)) (node (lf 860241) (lf 135251071254566) (lf 860241) (lf 860241)) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 11275624488) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 7379481348182792060968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134154915823764) (lf 134150821412932) (lf 134154915823764) (lf 134154915823764)) (node (lf 139104933028069) (lf 15570108484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9597722763) (lf 918828892922937388) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 9298122879135705120814) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 1153003977105915912) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 8781695128555888640080) (lf 2089211) (lf 2089211))) (node (node (lf 810733704834072708) (lf 1144050653250650179) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17248559295) (lf 1130534357481406472) (lf 17248559295) (lf 17248559295)) (node (lf 8929278100447367282850) (lf 8781325797102559870990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044953874296258696) (lf 1044920335768289302) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478765) (lf 140747555242006) (lf 68726792478765) (lf 68726792478765)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 12886237248) (lf 4630585349) (lf 4630585349)) (node (lf 4362461229) (lf 9150485872852442087464) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415255) (lf 1107994370387132486) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440148023) (lf 130856380121176) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13758472331) (lf 1116988376039227438) (lf 13758472331) (lf 13758472331)) (node (lf 2056381) (lf 9298167918430513791028) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 936823494653018120) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 5972877321) (lf 6346436651858344083484) (lf 5972877321) (lf 5972877321)) (node (lf 1630279) (lf 972862741059141644) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 7969885230639977381902) (lf 16443547813) (lf 16443547813)) (lf 3227941)) (node (node (lf 127005875364007) (lf 123157382692916) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 11141341222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 11006410788) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 7896017206044386557996) (lf 16308920467) (lf 16308920467)) (node (lf 8120901705) (lf 1071975468972752984) (lf 8120901705) (lf 8120901705)) (node (lf 140204310323383) (lf 1044943972181000260) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1215997189164187654) (lf 1008911880586788928) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8389140541) (lf 9150593976835685220424) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457315920) (lf 8560262102494514708488) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304359002337)) (node (node (lf 12684861589) (lf 7527136358968959959068) (lf 12684861589) (lf 12684861589)) (node (lf 40136939708425) (lf 10403037198) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 129752305074196) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 128104447402149) (lf 136352327729216) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322920488879407054862) (lf 1269828) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139654017663150) (lf 1153030367264423972) (lf 139654017663150) (lf 139654017663150)) (lf 3473789))) (node (node (node (lf 13356032135) (lf 819747502097350696) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 1108016360619688046) (lf 1827037) (lf 1827037)) (node (lf 1693419988264484952) (lf 7969930297422576746566) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10134659219) (lf 1135019269370642508) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 1130494775062216712) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 972854491232108556) (lf 843877) (lf 843877)) (lf 3227907)) (node (node (lf 1351717) (lf 112161460944936) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 10403086356) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425576) (lf 91269531746326) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211591)) (node (node (lf 15771984011) (lf 139652339056726) (lf 15771984011) (lf 15771984011)) (node (lf 123159329734856) (lf 16510050422) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 972868784883269670) (lf 16577880275) (lf 16577880275)) (lf 774708756574732316)))) (node (node (node (node (lf 1204359) (lf 11543273516) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 9371729708147047514152) (lf 7449468967) (lf 7449468967)) (node (lf 65426915254343) (lf 17181925444) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641205941) (lf 114362497499206) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7453250302387237781643) (lf 1116987276527599660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499763) (lf 9371954891426951331886) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 747672309497905160) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 1153052360450097232) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691175943) (lf 94568469331996) (lf 3691175943) (lf 3691175943)) (node (lf 565315) (lf 140754333794312) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 7674593210272011567118) (lf 7047258149) (lf 7047258149)) (lf 3375385)) (node (node (lf 8412526040113556504708) (lf 109962840309806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 630859) (lf 747687708499165220) (lf 630859) (lf 630859)) (node (lf 68726792233005) (lf 7969930271034297679894) (lf 68726792233005) (lf 68726792233005)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 13422362691) (lf 4630683653) (lf 4630683653)) (node (lf 532527) (lf 8265060171711282511912) (lf 532527) (lf 532527)) (node (lf 9076798002144061571222) (lf 1130522267685158992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975162423) (lf 130857453863016) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11610988677) (lf 819754099167117364) (lf 11610988677) (lf 11610988677)) (node (lf 2056383) (lf 7527172407557188288576) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 1107960283043233800) (lf 778327) (lf 778327)) (lf 14093884496544365527102)) (node (node (lf 153937533648904) (lf 9297915703657241051164) (lf 153937533648904) (lf 153937533648904)) (node (lf 127008023060679) (lf 1130533258238197772) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 8560262105793049591822) (lf 7047274535) (lf 7047274535)) (lf 3211559)) (node (node (lf 8486322021408760414342) (lf 105565330604086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970472298815690) (lf 891803996086911014) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 909415) (lf 127554355527716) (lf 909415) (lf 909415)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 16644595832) (lf 4764852231) (lf 4764852231)) (node (lf 11363464594523139899412) (lf 7527091331768779194412) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709622509769) (lf 140754334449752) (lf 123709622509769) (lf 123709622509769)) (node (lf 9372063017957968363702) (lf 1044949469739221060) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9597722761) (lf 1135012667535679552) (lf 9597722761) (lf 9597722761)) (node (lf 4094009373) (lf 9371954907919625748556) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 1153049057083326472) (lf 15101321425) (lf 15101321425)) (lf 141304224751841)) (node (node (lf 1581213) (lf 7896125283639350624284) (lf 1581213) (lf 1581213)) (node (lf 57730333745223) (lf 936833944174329870) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 936830091722784788) (lf 8121032777) (lf 8121032777)) (lf 3375425)) (node (node (lf 127554691580068) (lf 123158724870216) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510223437) (lf 13959913552) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 8781695104366632828964) (lf 7449976913) (lf 7449976913)) (lf 3383707))) (node (node (node (lf 9740205152082650513412) (lf 1008913530189774888) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437512784544503578646) (lf 9150593961442522431532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 630578719186059272) (lf 1810587) (lf 1810587)) (node (lf 141303956300009) (lf 1153035867104346182) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7748434236364146507923) (lf 1117010366271782998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 137997836648456) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 8707754992490189996044) (lf 1990885) (lf 1990885)) (lf 3449251)) (node (node (lf 88255274414891845003001860) (lf 138549740404776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 891797948303196180) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020815994978472) (lf 108861718052886) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391821)) (node (node (lf 24741897609229) (lf 138555109113976) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 108862053597252) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 7969930279830390702118) (lf 2007157) (lf 2007157)) (lf 878300893853155356)))) (node (node (node (node (lf 1335435) (lf 13087653934) (lf 1335435) (lf 1335435)) (node (lf 131403384971431) (lf 7379517376979811090472) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003799) (lf 1130522267014070342) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549813) (lf 135253218738246) (lf 16980549813) (lf 16980549813))) (node (node (lf 42334217674763) (lf 819750800632234030) (lf 42334217674763) (lf 42334217674763)) (node (lf 516123) (lf 7527136372163099492404) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 108860778528776) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 1153056759033544792) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782145159) (lf 105563585773596) (lf 118209782145159) (lf 118209782145159)) (node (lf 1630403) (lf 1130493675819008012) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 129751902421006) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 88859811120685952352403462) (lf 136351119769646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 891802896575283236) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 8781623039076013375510) (lf 139104127590605) (lf 139104127590605)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 13690830915) (lf 11074084997) (lf 11074084997)) (node (lf 1369129474180087848) (lf 8265105207707556298792) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1777753) (lf 1130533262801600592) (lf 1777753) (lf 1777753)) (node (lf 140204444672231) (lf 135255768875116) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13758734477) (lf 1008913530995081268) (lf 13758734477) (lf 13758734477)) (node (lf 1400987) (lf 7896125303430559924288) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 8560181037701221892104) (lf 17114603743) (lf 17114603743)) (lf 141304358887647)) (node (node (lf 1269907) (lf 9150359765465805717532) (lf 1269907) (lf 1269907)) (node (lf 963880284776317062) (lf 1130537656284774412) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 82473304375316) (lf 6912794663) (lf 6912794663)) (lf 3260715)) (node (node (lf 22542605918217) (lf 123157516910646) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464460) (lf 1130531060959739942) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523735147) (lf 17181212708) (lf 8523735147) (lf 8523735147)) (lf 3424633))) (node (node (node (lf 10134560903) (lf 17046986878) (lf 10134560903) (lf 10134560903)) (node (lf 103915996881045) (lf 8265006130714777223212) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885001) (lf 1130534363923857512) (lf 16711885001) (lf 16711885001)) (node (lf 9372058511608756486326) (lf 140751447654468) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14026924169) (lf 1117002671837872200) (lf 14026924169) (lf 14026924169)) (node (lf 12953559213) (lf 9372063005305799114848) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 7305649320498383061004) (lf 15101305049) (lf 15101305049)) (lf 1157564759124410560)) (node (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 1130531059349127182) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 7969930269934786052116) (lf 136904835915977) (lf 136904835915977)) (lf 3522881)) (node (node (lf 127554691563656) (lf 117661435084876) (lf 127554691563656) (lf 127554691563656)) (node (lf 794705) (lf 15570526312) (lf 794705) (lf 794705)) (node (lf 909393) (lf 118758396592166) (lf 909393) (lf 909393)) (lf 3506559))) (node (node (node (lf 11342520453) (lf 878297596391964716) (lf 11342520453) (lf 11342520453)) (node (lf 135801968418983) (lf 7896026214343152943150) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 1152999579059339272) (lf 1826971) (lf 1826971)) (node (lf 141303956283609) (lf 1153040265150922822) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3557007381) (lf 1144031961552699459) (lf 3557007381) (lf 3557007381)) (node (lf 12953575607) (lf 1130517864806744072) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 8707800028486463782924) (lf 1990887) (lf 1990887)) (lf 3383707)) (node (node (lf 125905692598437) (lf 100067101294636) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 1071941933398343700) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 129752439291926) (lf 15906726091) (lf 15906726091)) (lf 3359055)) (node (node (lf 59926403915789) (lf 7379472340983537303592) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564352149) (lf 118757658394692) (lf 14564352149) (lf 14564352149)) (node (lf 13724936103172250681444) (lf 8560262118987189125158) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 900827138327379996))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318951071772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 6641611585233067819048) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134155184308434) (lf 138004547862596) (lf 134155184308434) (lf 134155184308434)) (node (lf 16980549875) (lf 13288128580) (lf 16980549875) (lf 16980549875))) (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 855784546461073558) (lf 9298077843139431333934) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 7674512142180183867400) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 8781623070961850581072) (lf 1024123) (lf 1024123))) (node (node (lf 10537312389) (lf 1144037463741677664) (lf 10537312389) (lf 10537312389)) (node (lf 17114325167) (lf 1062934733338279944) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 1153051256375050252) (lf 1925283) (lf 1925283)) (lf 3326217)) (node (node (lf 125906229502117) (lf 123156845821996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874766045382) (lf 85222218039318) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9224444023324234301610) (lf 891795194289618966) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539287))) (node (node (node (lf 1089541) (lf 12214362166) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 7527172394363048755240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122610110881943) (lf 1071965573368102982) (lf 122610110881943) (lf 122610110881943)) (node (lf 69827109511255) (lf 130855843250256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9887797121270128132100) (lf 918841538044854318) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548467) (lf 9150503893848021368884) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 130851011411976) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345000124)) (node (node (lf 117659959222406) (lf 136349911810076) (lf 117659959222406) (lf 117659959222406)) (node (lf 97926681079912863791333380) (lf 85221546950668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1044913185855406094) (lf 15638241445) (lf 15638241445)) (lf 3522845)) (node (node (lf 127005875314855) (lf 109963242962996) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 1062939682415673380) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1153056754604359702) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342691))) (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 8264925065921484406828) (lf 16308936883) (lf 16308936883)) (node (lf 8120901719) (lf 140751448268880) (lf 8120901719) (lf 8120901719)) (node (lf 140204310421719) (lf 17181868148) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7527046286980775231620) (lf 900827140743299136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362575925) (lf 9298122889031309770816) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 8707800026287440527368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099197104318)) (node (node (lf 10478164998020038606868) (lf 8264952078723155656732) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 44535120453701) (lf 738675560569667598) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 108861583835156) (lf 16577847527) (lf 16577847527)) (lf 3424565)) (node (node (lf 7046766629) (lf 112163071557696) (lf 7046766629) (lf 7046766629)) (node (lf 7449665551) (lf 1107976778201088038) (lf 7449665551) (lf 7449665551)) (node (lf 139654017663206) (lf 7969885242734605287460) (lf 139654017663206) (lf 139654017663206)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 783718705078321192) (lf 13355835527) (lf 13355835527)) (node (lf 1098977826827436180) (lf 8265042159511796252716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778315) (lf 1130534364192292972) (lf 778315) (lf 778315)) (node (lf 66528306077785) (lf 1071984262045827140) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1712265) (lf 1008918477656555596) (lf 1712265) (lf 1712265)) (node (lf 16980091061) (lf 1130485978969063432) (lf 16980091061) (lf 16980091061)) (node (lf 17248821465) (lf 129751768203276) (lf 17248821465) (lf 17248821465)) (lf 3187075)) (node (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 140754333843470) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108474212521) (lf 90170020102166) (lf 128108474212521) (lf 128108474212521)) (lf 3293509)) (node (node (lf 15772000427) (lf 123159664394326) (lf 15772000427) (lf 15772000427)) (node (lf 14027432137) (lf 16846274670) (lf 14027432137) (lf 14027432137)) (node (lf 1657385143260479568) (lf 17181229094) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 10469531676)))) (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (node (lf 1062952877763625100) (lf 7527055300772736909352) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184259220) (lf 135250333057092) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980582645) (lf 15838576708) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624254603) (lf 918841537910636588) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220062870) (lf 9371909855430677545006) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389402717) (lf 90169080578056) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 1153049061915164752) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 1144052854756982908) (lf 1237015) (lf 1237015)) (node (lf 17248559293) (lf 1130537656016338952) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 1153003977508569102) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 8412526040113757855906) (lf 98967723868206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262142083443769480) (lf 1071941933532561430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389501005) (lf 7674737329858134196246) (lf 8389501005) (lf 8389501005)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 12885450816) (lf 1409392645) (lf 1409392645)) (node (lf 385069) (lf 9298059825442386935848) (lf 385069) (lf 385069)) (node (lf 135804116066455) (lf 140750777180230) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 135254426697816) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112710479093899) (lf 1135002774548742190) (lf 112710479093899) (lf 112710479093899)) (node (lf 1564851) (lf 9371954894725486215220) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 972852292208853000) (lf 6510338135) (lf 6510338135)) (lf 14093884496544902529118)) (node (node (lf 5972860937) (lf 6420223628153316507676) (lf 5972860937) (lf 5972860937)) (node (lf 5839069255) (lf 1044920335097200652) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 7969930266636251168782) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 127005338427527) (lf 136351522422836) (lf 127005338427527) (lf 127005338427527)) (node (lf 130306155323595) (lf 16845684774) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413527748780) (lf 108862657576996) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 16643981347) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 8264952087519248678956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101272279) (lf 1130534362850115672) (lf 15101272279) (lf 15101272279)) (node (lf 140204310192311) (lf 1062958370958917700) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 4094074925) (lf 9372062992111659581512) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 8707836055084459556872) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304359002305)) (node (node (lf 14832345237) (lf 7896071240443822080028) (lf 14832345237) (lf 14832345237)) (node (lf 48933703852103) (lf 16845488142) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 130851816718356) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 128104447402121) (lf 138551351017536) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920488879004368910) (lf 2056260) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139654017630382) (lf 8560262117887677497380) (lf 139654017630382) (lf 139654017630382)) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 918826688060915747) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65425170161703) (lf 9298077842039919706156) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810643) (lf 1130538762373087342) (lf 1810643) (lf 1810643)) (node (lf 1693419988130267224) (lf 8560226107782356140102) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013707411) (lf 1144026463994478659) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 10402988040) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 140746884153356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877828) (lf 9933119508) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 8707610882799672016918) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227975)) (node (node (lf 8633859947400709554314) (lf 136354475212896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 16846340214) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1044926379994939430) (lf 16577880243) (lf 16577880243)) (lf 878296495806578716)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (node (lf 7449468943) (lf 6715425583125804515368) (lf 7449468943) (lf 7449468943)) (node (lf 48934106488855) (lf 936857584546742342) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 118760544075846) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155085) (lf 1135001675037114412) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 9372062977818008420398) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 7674593206973476683784) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347516) (lf 8781695132953935151192) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838659591) (lf 95667980976156) (lf 5838659591) (lf 5838659591)) (node (lf 581699) (lf 698136016963354636) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 8781397854696597929998) (lf 7852630117) (lf 7852630117)) (lf 3408153)) (node (node (lf 1368103) (lf 112161863598126) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 11007123492) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 8560226081394077073430) (lf 139104127639757) (lf 139104127639757)) (lf 3473761))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (node (lf 368681) (lf 9150503887250951602216) (lf 368681) (lf 368681)) (node (lf 9076770979996205891734) (lf 1044949473161969744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975031351) (lf 17181769832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13758472325) (lf 900827139937992756) (lf 13758472325) (lf 13758472325)) (node (lf 1466539) (lf 8265042170506912530496) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 140746615717896) (lf 8523604055) (lf 8523604055)) (lf 115457101795695841518534718)) (node (node (lf 153937533632520) (lf 6641602571436743295004) (lf 153937533632520) (lf 153937533632520)) (node (lf 118210990497927) (lf 1071941932861472780) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1153040261392826382) (lf 7449927751) (lf 7449927751)) (lf 3227943)) (node (node (lf 8486322024707295297670) (lf 109963377180726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990906280989769868) (lf 936839992360697894) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1040495) (lf 129753378816036) (lf 1040495) (lf 1040495)) (lf 3277173))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (node (lf 11363716799950764785684) (lf 7379562415175108132908) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136904298930391) (lf 1062977065811017832) (lf 136904298930391) (lf 136904298930391)) (node (lf 9372063017957968232630) (lf 1062963868517138500) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1171597) (lf 1144019869408149568) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 9150593984532266614870) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 1153052355618258952) (lf 17248821471) (lf 17248821471)) (lf 141304224751809)) (node (node (lf 1843357) (lf 8265060165114212745244) (lf 1843357) (lf 1843357)) (node (lf 48933166964745) (lf 1130517865209397262) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032745) (lf 1044916484390289428) (lf 8121032745) (lf 8121032745)) (lf 3408193)) (node (node (lf 1044928033423917192) (lf 136352864600136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 663629) (lf 16846028880) (lf 663629) (lf 663629)) (node (lf 909421) (lf 1153051257985663012) (lf 909421) (lf 909421)) (lf 3408255))) (node (node (node (lf 11342520455) (lf 1134999476013858856) (lf 11342520455) (lf 11342520455)) (node (lf 11437512780695877238806) (lf 9298167914032467279916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 7674476113383164837896) (lf 1827027) (lf 1827027)) (node (lf 141303956299993) (lf 8560262136579375169606) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1220629) (lf 1117010368419266646) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 891797947497889800) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1153030365653811212) (lf 1876163) (lf 1876163)) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 139649252048936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 936833944576983060) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 114359276273686) (lf 7449976939) (lf 7449976939)) (lf 3457357)) (node (node (lf 3020201997) (lf 139654620758136) (lf 3020201997) (lf 3020201997)) (node (lf 16309215443) (lf 138001997414468) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867123) (lf 8560226090190170095654) (lf 68727597867123) (lf 68727597867123)) (lf 819744752848519196)))) (node (node (node (node (lf 1597579) (lf 12080930868) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 8264961092519480180776) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 1044943975603830854) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 17181491270) (lf 16443547829) (lf 16443547829))) (node (node (lf 42333143932933) (lf 864786796906020910) (lf 42333143932933) (lf 42333143932933)) (node (lf 1007679) (lf 7896071253637961613364) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 114358336749576) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 8781713156148537688168) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100065692762246) (lf 109961632350236) (lf 100065692762246) (lf 100065692762246)) (node (lf 1663171) (lf 747682759690207244) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 17181032462) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 100617059377319) (lf 138550143057966) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 1130512369127571492) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1153040261929697302) (lf 139104127590573) (lf 139104127590573)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 13691805772) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 9298122875837170237480) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1071971070926241872) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204444672215) (lf 17181802604) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 95118293049477) (lf 1135014320561684532) (lf 95118293049477) (lf 95118293049477)) (node (lf 2056363) (lf 8265060184905422045248) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 8707754990291166740488) (lf 17114587351) (lf 17114587351)) (lf 140204310388959)) (node (node (lf 1269899) (lf 6641611578635998052380) (lf 1269899) (lf 1269899)) (node (lf 1035937878814244998) (lf 1107970729880502284) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 7674521155976508391444) (lf 16040927463) (lf 16040927463)) (lf 3211569)) (node (node (lf 2751782921) (lf 136351656640566) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472298815628) (lf 1062940781927301158) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8523735143) (lf 891802890871013412) (lf 8523735143) (lf 8523735143)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 17046683715) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 9150449846254446313516) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930377) (lf 1108013062084804712) (lf 136904298930377) (lf 136904298930377)) (node (lf 2039929) (lf 1044953867785797700) (lf 2039929) (lf 2039929))) (node (node (lf 1712271) (lf 1135017068199903304) (lf 1712271) (lf 1712271)) (node (lf 12953559197) (lf 698134917183275016) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 7969732107153134878732) (lf 15101305041) (lf 15101305041)) (lf 1157564759124213952)) (node (node (lf 303139) (lf 9371954881531346681884) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 1062934733740933134) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915945) (lf 8560226080294565445652) (lf 136904835915945) (lf 136904835915945)) (lf 3547567)) (node (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 16846225512) (lf 5436448841) (lf 5436448841)) (node (lf 7315726417) (lf 127554489745446) (lf 7315726417) (lf 7315726417)) (lf 3539327))) (node (node (node (lf 13490004101) (lf 810742501865848876) (lf 13490004101) (lf 13490004101)) (node (lf 135801968418967) (lf 9371765740242601426990) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 6124985639985762959368) (lf 1728715) (lf 1728715)) (node (lf 136905641238745) (lf 1153049061244076102) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99516339626131) (lf 1117015865977405536) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575599) (lf 972862740790706184) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 8781587004781436207116) (lf 1892547) (lf 1892547)) (lf 3178761)) (node (node (lf 99517145063557) (lf 105564659515436) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668971721) (lf 1107970730417373204) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 130851950936086) (lf 15906726059) (lf 15906726059)) (lf 3408207)) (node (node (lf 130303739125925) (lf 7527046293573482151976) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443400341) (lf 138003205521476) (lf 16443400341) (lf 16443400341)) (node (lf 13724918087124272316468) (lf 9002983976757023670310) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 918841536836894748))))) (node (node (node (node (node (lf 1106053) (lf 1144003926019784732) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 6715398561528040243240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120960776290452) (lf 130852286480452) (lf 120960776290452) (lf 120960776290452)) (node (lf 139104664576181) (lf 13959299140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2885787659) (lf 878307491996762156) (lf 2885787659) (lf 2885787659)) (node (lf 1107989974220161190) (lf 8265105211006091182126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956932425629850) (lf 82472499068936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 1153040265822011472) (lf 1040507) (lf 1040507))) (node (node (lf 12147990677) (lf 1135043456478969976) (lf 12147990677) (lf 12147990677)) (node (lf 1581121) (lf 1130533257969762312) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 81373390077966) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 125905692565637) (lf 136350985551916) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211819656) (lf 891797948437413910) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1941613) (lf 936831191234412566) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 7896107275837910876200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 1130534361642156102) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511223) (lf 17181573200) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537246859) (lf 1008901984982138926) (lf 10537246859) (lf 10537246859)) (node (lf 1548459) (lf 9371909858729212428340) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 17180983304) (lf 14832738461) (lf 14832738461)) (lf 9445872513899808129212)) (node (node (lf 1543675913) (lf 138548935098396) (lf 1543675913) (lf 1543675913)) (node (lf 11953940559313576148996) (lf 891797947766325260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443613413) (lf 140747018371086) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 127004935774343) (lf 112162266251316) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114947140) (lf 1130533259848810532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 91270471270436) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3178857))) (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 7379508371979579588652) (lf 12282388627) (lf 12282388627)) (node (lf 6510288969) (lf 140754334384208) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 936857579513495620) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1171471) (lf 918841539252813888) (lf 1171471) (lf 1171471)) (node (lf 4362575917) (lf 8265105225299742343240) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 8781587002582412951560) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 10478164998020038606860) (lf 9297969746852769595420) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933166964805) (lf 747682759824424974) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 114359142055956) (lf 16040911047) (lf 16040911047)) (lf 3506485)) (node (node (lf 7046766601) (lf 117660629778496) (lf 7046766601) (lf 7046766601)) (node (lf 12322920488879407054918) (lf 140748629696550) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1144045712696983726) (lf 8560181053094384680996) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 878297596123529256) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 9298059827641410191404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 1130537662727225452) (lf 778267) (lf 778267)) (node (lf 1693419988264583272) (lf 140753058463812) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 114358739894408) (lf 1008918479804039244) (lf 114358739894408) (lf 114358739894408)) (node (lf 12684992669) (lf 738675560167014408) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 17181016076) (lf 17248821457) (lf 17248821457)) (lf 3195139)) (node (node (lf 1400995) (lf 105564391079976) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 738675560972320788) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835670185) (lf 8707601875600417259542) (lf 136904835670185) (lf 136904835670185)) (lf 3342661)) (node (node (lf 11745452171) (lf 136353804124246) (lf 11745452171) (lf 11745452171)) (node (lf 15101206733) (lf 16375832692) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 891803990382641190) (lf 7986913395) (lf 7986913395)) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 8264925063722461151272) (lf 1433647) (lf 1433647)) (node (lf 134155184308372) (lf 17181139012) (lf 134155184308372) (lf 134155184308372)) (node (lf 139104933028021) (lf 15972810820) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 9150593962542034059310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1153011673687425032) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 8781713142954398154832) (lf 2056427) (lf 2056427))) (node (node (lf 3691175955) (lf 1144052856904466556) (lf 3691175955) (lf 3691175955)) (node (lf 140750441922748) (lf 1130538755527983112) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 90169483231246) (lf 7852597349) (lf 7852597349)) (lf 3211535)) (node (node (lf 8412490009117514285188) (lf 100067235512366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044953874766045320) (lf 1130538756467507222) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8389500973) (lf 8560181045397803286550) (lf 8389500973) (lf 8389500973)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 13087801408) (lf 2483134469) (lf 2483134469)) (node (lf 4362461225) (lf 9371846801737359360040) (lf 4362461225) (lf 4362461225)) (node (lf 9076798002144061571270) (lf 140754334302278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975260727) (lf 17181638744) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 112711552835723) (lf 1144009973803499566) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564843) (lf 9372080995515052818484) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 1044909887320522760) (lf 794719) (lf 794719)) (lf 14093884496544902529086)) (node (node (lf 153933104447496) (lf 8264898035527627112476) (lf 153933104447496) (lf 153933104447496)) (node (lf 5839052807) (lf 1130531059214909452) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 8781587005880947834894) (lf 7986815079) (lf 7986815079)) (lf 3326245)) (node (node (lf 8486322024707362447522) (lf 138550545711156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130305886871693) (lf 91269867536422) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999)) (lf 3408241))) (node (node (node (lf 1543626759) (lf 16644333688) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 9150395803058917769260) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1130538760896692312) (lf 14564384969) (lf 14564384969)) (node (lf 135805189939383) (lf 140750776483908) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745222791) (lf 1116998271643877440) (lf 11745222791) (lf 11745222791)) (node (lf 4094074909) (lf 9150548943038434689100) (lf 4094074909) (lf 4094074909)) (node (lf 15101321433) (lf 1153040260990173192) (lf 15101321433) (lf 15101321433)) (lf 141304358969569)) (node (node (lf 14832345229) (lf 8265006121918684200988) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874311) (lf 85221681168398) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 17181081620) (lf 15503777959) (lf 15503777959)) (lf 3522875)) (node (node (lf 128104447385737) (lf 139650862661696) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 13288824902) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 8707836070477622345764) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539325))) (node (node (node (lf 1122313) (lf 918841537642201128) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 8265105209906579554348) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 140754334629998) (lf 1810635) (lf 1810635)) (node (lf 141303956300021) (lf 8707800060372300988486) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14161191059) (lf 1144026468625399884) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 16845438984) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 7674737324360576057356) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 88255274414894044227608610) (lf 123156577386536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485861384) (lf 16845537300) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 8781397859094644441110) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293511)) (node (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (node (lf 1761491) (lf 2097307) (lf 1761491) (lf 1761491)) (node (lf 16309182643) (lf 7674737338654227218470) (lf 16309182643) (lf 16309182643)) (lf 783715955829489692)))) (node (node (node (node (lf 1597575) (lf 11678277678) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 8264952085320225423400) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254295) (lf 1130517868967493702) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 127556637229126) (lf 16980549861) (lf 16980549861))) (node (node (lf 24740957888523) (lf 1135014320024813612) (lf 24740957888523) (lf 24740957888523)) (node (lf 1007677) (lf 9372080992216517935150) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 7969741112153366380552) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675216444) (lf 1153049062452035672) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5838921751) (lf 98966515908636) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 1130481581190922252) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1153012773601722382) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 88859811084653856798556166) (lf 117659421818926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 16845668388) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 1153035863883120662) (lf 139104127639725) (lf 139104127639725)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 13690830883) (lf 9463472261) (lf 9463472261)) (node (lf 532525) (lf 9298077839840896450600) (lf 532525) (lf 532525)) (node (lf 9076798002144061472918) (lf 1130531063778312272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672243) (lf 130857722298476) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11611119757) (lf 918841538447507508) (lf 11611119757) (lf 11611119757)) (node (lf 1466523) (lf 9150485886046581620800) (lf 1466523) (lf 1466523)) (node (lf 1040479) (lf 7674737322161552801800) (lf 1040479) (lf 1040479)) (lf 141304358953199)) (node (node (lf 237595) (lf 7379472334386467536924) (lf 237595) (lf 237595)) (node (lf 127008023044231) (lf 1130534357749841932) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1153049057485979662) (lf 7449927719) (lf 7449927719)) (lf 3309863)) (node (node (lf 1384489) (lf 112162400469046) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697804) (lf 972868789379727398) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735087) (lf 134151425392676) (lf 8523735087) (lf 8523735087)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950764670996) (lf 7527136367765052981292) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 15101272265) (lf 1130533264412213352) (lf 15101272265) (lf 15101272265)) (node (lf 9150697582724241866934) (lf 1071971067906097220) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14026924173) (lf 918844288233209928) (lf 14026924173) (lf 14026924173)) (node (lf 8389107741) (lf 9371954913417183887446) (lf 8389107741) (lf 8389107741)) (node (lf 123709890961617) (lf 82472767504396) (lf 123709890961617) (lf 123709890961617)) (lf 141303956119745)) (node (node (lf 1843393) (lf 9150503880653881835548) (lf 1843393) (lf 1843393)) (node (lf 57729259986953) (lf 972862741193359374) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 7674737328758622568468) (lf 7047028777) (lf 7047028777)) (lf 3473729)) (node (node (lf 1044928033423917192) (lf 138551887888456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223433) (lf 14496784472) (lf 6510223433) (lf 6510223433)) (node (lf 7449944145) (lf 1153052357497307172) (lf 7449944145) (lf 7449944145)) (lf 3441023))) (node (node (node (lf 13490004103) (lf 1144006675268616232) (lf 13490004103) (lf 13490004103)) (node (lf 11437512784544503480342) (lf 9372080991117006307372) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827019) (lf 639585918440816648) (lf 1827019) (lf 1827019)) (node (lf 136905775456473) (lf 8707836089169320017990) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1946329107) (lf 1135024764781297750) (lf 1946329107) (lf 1946329107)) (node (lf 8523341879) (lf 1130512367248523272) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 7969930265536739541004) (lf 1876131) (lf 1876131)) (lf 3514795)) (node (node (lf 99517413531813) (lf 95669054717996) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906183) (lf 972862741596012564) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960491) (lf 118757322850326) (lf 7449960491) (lf 7449960491)) (lf 3490125)) (node (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 114359611818052) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867109) (lf 8781587019075087368230) (lf 68727597867109) (lf 68727597867109)) (lf 864780749122306076)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (node (lf 855780147877691534) (lf 9297978760649094119464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151126) (lf 1130531063107223622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513076) (lf 118761215164496) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 42334217674757) (lf 900815593925050414) (lf 42334217674757) (lf 42334217674757)) (node (lf 417835) (lf 8265006135112823734324) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 118756383326216) (lf 1810637) (lf 1810637)) (node (lf 141304224653533) (lf 1153051262549065832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 117657878806662) (lf 112160655638556) (lf 117657878806662) (lf 117657878806662)) (node (lf 1728707) (lf 1130494775330652172) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 891790796243107854) (lf 6778560549) (lf 6778560549)) (lf 3440925)) (node (node (lf 96218610196615) (lf 139649654702126) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162629) (lf 972867689868099620) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1153049058022850582) (lf 130307497500845) (lf 130307497500845)) (lf 3195235))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 9150593959243499175976) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1130534362313244752) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204444672183) (lf 134156391448686) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 112710479093893) (lf 1144021519816441908) (lf 112710479093893) (lf 112710479093893)) (node (lf 2056347) (lf 9298077853035035983936) (lf 2056347) (lf 2056347)) (node (lf 139653010940118) (lf 1153030365385375752) (lf 139653010940118) (lf 139653010940118)) (lf 9445881521099734106334)) (node (node (lf 1286173) (lf 9150368772665060474908) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 140754333827084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 90169885884436) (lf 16577798375) (lf 16577798375)) (lf 3244337)) (node (node (lf 7046766631) (lf 138550679928886) (lf 7046766631) (lf 7046766631)) (node (lf 7449747527) (lf 1071947981182058534) (lf 7449747527) (lf 7449747527)) (node (lf 8523735087) (lf 972867685371641892) (lf 8523735087) (lf 8523735087)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (node (lf 846776247694688404) (lf 9371810775139363586092) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1117015867454570696) (lf 1130538761970434152) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440393833) (lf 1062968266563715140) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1155209) (lf 1135017070347386952) (lf 1155209) (lf 1155209)) (node (lf 16980123837) (lf 1130480481410842632) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 1153011673955860492) (lf 17248821469) (lf 17248821469)) (lf 1157564758855778496)) (node (node (lf 319523) (lf 94569274638376) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 1071941932995690510) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608430249) (lf 1153035863748902932) (lf 128108608430249) (lf 128108608430249)) (lf 3178821)) (node (node (lf 90068884478223274941366282) (lf 136353133035596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 15838961772) (lf 6510223437) (lf 6510223437)) (node (lf 893033) (lf 129753513033766) (lf 893033) (lf 893033)) (lf 112163272884259))) (node (node (node (lf 110512261111941) (lf 878300894926897196) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015642742935) (lf 8265006131814288850990) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 81372987424776) (lf 2056403) (lf 2056403)) (node (lf 141303956185305) (lf 1153051260267364422) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312403) (lf 1135030262339436640) (lf 10537312403) (lf 10537312403)) (node (lf 17114341567) (lf 1130522262853320712) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 1153035863212032012) (lf 1892515) (lf 1892515)) (lf 3211529)) (node (node (lf 125906229469349) (lf 109962706092076) (lf 125906229469349) (lf 125906229469349)) (node (lf 119311039013001) (lf 747682760361295894) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 134150485868566) (lf 16040943819) (lf 16040943819)) (lf 3457359)) (node (node (lf 130304812884133) (lf 7895981175048344272936) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482329) (lf 127553751547972) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028083) (lf 1153040263003439142) (lf 139104933028083) (lf 139104933028083)) (lf 963859940924637212))))) (node (node (node (node (node (lf 1138821) (lf 1144021518205829148) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674252) (lf 7084333443002902364200) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269854691476) (lf 138004682096708) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662517) (lf 14496235588) (lf 16443662517) (lf 16443662517))) (node (node (lf 5033271307) (lf 900827139401121836) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974220161174) (lf 9150548926545760272430) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 7674521149379438624776) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 8707908152260916215888) (lf 2072827) (lf 2072827))) (node (node (lf 12147925125) (lf 1135043458626453624) (lf 12147925125) (lf 12147925125)) (node (lf 175926223028284) (lf 1071941932593037320) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 6124994650483552600078) (lf 1990819) (lf 1990819)) (lf 3195149)) (node (node (lf 125906229436549) (lf 138550008840236) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249747592) (lf 936833944711200790) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501035) (lf 1044917583901917206) (lf 8389501035) (lf 8389501035)) (lf 3391835))) (node (node (node (lf 2483101701) (lf 12885426211) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 8265042157312772997160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 1098987171132375110) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440279127) (lf 127557845188696) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 11610988683) (lf 1008913530592428078) (lf 11610988683) (lf 11610988683)) (node (lf 1548443) (lf 9150593965840568942644) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 891787497708224520) (lf 16980353181) (lf 16980353181)) (lf 9335178535360133824700)) (node (node (lf 5972877333) (lf 139648446742556) (lf 5972877333) (lf 5972877333)) (node (lf 11953940561512599404548) (lf 936833944040112140) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676901) (lf 7674737325460087685134) (lf 15906676901) (lf 15906676901)) (lf 3195173)) (node (node (lf 100617059360903) (lf 117659824472116) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344237589254090412032012) (lf 1071946881670430756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 7969741127546529169444) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3211625))) (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 7527082324569524437036) (lf 16308953267) (lf 16308953267)) (node (lf 8120967257) (lf 1044953871208480856) (lf 8120967257) (lf 8120967257)) (node (lf 140204310323415) (lf 972886377069330500) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3154239499) (lf 963875884313002048) (lf 3154239499) (lf 3154239499)) (node (lf 4362575901) (lf 9150548940839411433544) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 1153035862943596552) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304359002361)) (node (node (lf 10537312397) (lf 7379562406379015110684) (lf 10537312397) (lf 10537312397)) (node (lf 57729259987013) (lf 1130494775464869902) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 118757188632596) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 92919941079177) (lf 123158187999296) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322848423588385046542) (lf 140754334040102) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 131407344877742) (lf 8707755005684329529380) (lf 131407344877742) (lf 131407344877742)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 810740302842593320) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675319459988) (lf 8265060173910305767468) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 104576584825608356753915930) (lf 140754334613612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988264583256) (lf 140753326932036) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 1117004870861127756) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 747682759421771784) (lf 16980091053) (lf 16980091053)) (node (lf 9445746397716005191888) (lf 936825693676273676) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3219847)) (node (node (lf 1466531) (lf 109962437656616) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 747682760227078164) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 1153011674626949142) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162439)) (node (node (lf 15772016811) (lf 138552827412566) (lf 15772016811) (lf 15772016811)) (node (lf 15101206729) (lf 16846323828) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 936839987327434790) (lf 16577896691) (lf 16577896691)) (lf 878294296783290396)))) (node (node (node (node (lf 1138823) (lf 11544059948) (lf 1138823) (lf 1138823)) (node (lf 3154436111) (lf 9297942731852075089960) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 17180876868) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 2097220) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 1008913530458210348) (lf 13624500363) (lf 13624500363)) (node (lf 516157) (lf 9298167915131978907694) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 91268592222216) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 1153051260938453072) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 92369446043676) (lf 5838659603) (lf 5838659603)) (node (lf 1597507) (lf 140747891343368) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 8560027918612425900046) (lf 7047258181) (lf 7047258181)) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 105564793733166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 140747891458070) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1153030366324899862) (lf 7315497005) (lf 7315497005)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 13423108168) (lf 4630618117) (lf 4630618117)) (node (lf 385065) (lf 7896125290236420390952) (lf 385065) (lf 385065)) (node (lf 8191327264458147414166) (lf 972891879123910736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975162455) (lf 129757942218856) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10537246853) (lf 1144021519413788718) (lf 10537246853) (lf 10537246853)) (node (lf 1564827) (lf 9371954895824997842998) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 1062924286098440200) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902398014)) (node (node (lf 153937533648916) (lf 9150341751067296202780) (lf 153937533648916) (lf 153937533648916)) (node (lf 98531217821732469624815622) (lf 1062934733606715404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1153035863346249742) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 8486285992611741450374) (lf 139650057355316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 137999849914406) (lf 130306155323533) (lf 130306155323533)) (node (lf 909419) (lf 118758262374436) (lf 909419) (lf 909419)) (lf 3457393))) (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 7084369473998944649260) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885015) (lf 140751985139800) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968363734) (lf 972891874627551300) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 95667109314694) (lf 1135012670153392192) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107765) (lf 9298167931624653324364) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490641) (lf 8707908112678497615880) (lf 141302345490641) (lf 141302345490641)) (lf 141304358969537)) (node (node (lf 8117414155484147122316) (lf 9371846795140289593372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 891797947900542990) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 891794094777991188) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 92919873962120) (lf 112163608428616) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436448841) (lf 16845946950) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 1153040262869221412) (lf 7449976937) (lf 7449976937)) (lf 3359103))) (node (node (node (lf 4899282953) (lf 1008898686447255592) (lf 4899282953) (lf 4899282953)) (node (lf 11437512784544503578662) (lf 9150548925446248644652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 140754334695542) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 8781587036667273412678) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 85221278515208) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 7969885229540465754124) (lf 1925349) (lf 1925349)) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 85222083821588) (lf 119311039013063) (lf 119311039013063)) (node (lf 1117020816129196200) (lf 1153012774138593302) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457353)) (node (node (lf 3020251173) (lf 139653010145376) (lf 3020251173) (lf 3020251173)) (node (lf 1990867) (lf 2097403) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 7969885243834116915238) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878297595318222876)))) (node (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 9150395800859894513704) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003847) (lf 972886381565771846) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 129755660517446) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 42333143932939) (lf 1144021519279570988) (lf 42333143932939) (lf 42333143932939)) (node (lf 516147) (lf 7379562419573154644020) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 9127362568) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 1153051261475323992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782145171) (lf 100066027552796) (lf 118209782145171) (lf 118209782145171)) (node (lf 680003) (lf 738675560435449868) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 114358739402766) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 88859811120682653817520134) (lf 123156980039726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 90170355908644) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 8707836062781040951318) (lf 130307900154029) (lf 130307900154029)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 13691543628) (lf 10000343173) (lf 10000343173)) (node (lf 532521) (lf 9371864816135868874792) (lf 532521) (lf 532521)) (node (lf 9076798001593970114710) (lf 1062963871671484496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538359) (lf 134156257230956) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 13758603405) (lf 963869287243235380) (lf 13758603405) (lf 13758603405)) (node (lf 2056371) (lf 9298059838636526469184) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 7969885227341442498568) (lf 15101321431) (lf 15101321431)) (lf 141304358953183)) (node (node (lf 1286299) (lf 7527046286976412385308) (lf 1286299) (lf 1286299)) (node (lf 1035945575462789314) (lf 1098963530625744908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 1153052356020912142) (lf 7986798663) (lf 7986798663)) (lf 3326247)) (node (node (lf 2751782949) (lf 117659958689846) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 1044926383417786406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909359) (lf 135250937036836) (lf 909359) (lf 909359)) (lf 3408249))) (node (node (node (lf 9597689991) (lf 16913031292) (lf 9597689991) (lf 9597689991)) (node (lf 99517816152213) (lf 7896071249239915102252) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950553) (lf 1071984265065775208) (lf 16711950553) (lf 16711950553)) (node (lf 9372063017957162926262) (lf 1107999865461932100) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1171593) (lf 963880284506996808) (lf 1171593) (lf 1171593)) (node (lf 12953559221) (lf 9298276029010826690656) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 90169349013516) (lf 141302345474265) (lf 141302345474265)) (lf 1157564759124410592)) (node (node (lf 15033958556) (lf 9298077833243826683932) (lf 15033958556) (lf 15033958556)) (node (lf 48933703852101) (lf 1044920335231418382) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751456828358694338600) (lf 8560181044298291658772) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506497)) (node (node (lf 127554691580040) (lf 139651399532616) (lf 127554691580040) (lf 127554691580040)) (node (lf 663625) (lf 16846094424) (lf 663625) (lf 663625)) (node (lf 909417) (lf 114360350015526) (lf 909417) (lf 909417)) (lf 3473791))) (node (node (node (lf 110512261111943) (lf 783720904101576748) (lf 110512261111943) (lf 110512261111943)) (node (lf 100617327796375) (lf 9297969756748374245422) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 7674485120582419595272) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 8781623065464292442182) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946329093) (lf 1135024766928781398) (lf 1946329093) (lf 1946329093)) (node (lf 8523341871) (lf 936833943771676680) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 8560226075896518934540) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 95119098552453) (lf 98967589650476) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125705) (lf 1044920335634071572) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 127553416003606) (lf 16040960235) (lf 16040960235)) (lf 3539277)) (node (node (lf 7315234829) (lf 6420241649148895789096) (lf 7315234829) (lf 7315234829)) (node (lf 16443449555) (lf 138002668585028) (lf 16443449555) (lf 16443449555)) (node (lf 68727597867061) (lf 1153035864956862502) (lf 68727597867061) (lf 68727597867061)) (lf 878307490923020316)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 9371765736944066543656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 1062958374113345606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 127557308317776) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 900827139535339566) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558540946620442) (lf 7896125296833490157620) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2072797) (lf 127552476479496) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 1153052362060709992) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117659959222418) (lf 117658213859356) (lf 117659959222418) (lf 117659959222418)) (node (lf 11953940561512800755778) (lf 10403020812) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906709733) (lf 936826793187901454) (lf 15906709733) (lf 15906709733)) (lf 3473693)) (node (node (lf 127005338443943) (lf 100067638165556) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 1044925283906158628) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1153051257046138902) (lf 139104127393965) (lf 139104127393965)) (lf 3260771))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 9298167911833444024360) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 1098992668690514000) (lf 6510288983) (lf 6510288983)) (node (lf 136905775440055) (lf 135255903092846) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 112711552835717) (lf 963870386754863158) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224227824150015983770) (lf 8265105220901695832128) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 7969930263337716285448) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 10478020865789331144716) (lf 9297942725255005323292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1035945575395639430) (lf 698139315632504846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 91269397528596) (lf 15638257863) (lf 15638257863)) (lf 3375413)) (node (node (lf 57727112241161) (lf 139650191573046) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436399631) (lf 1130534359494672422) (lf 5436399631) (lf 5436399631)) (node (lf 140203773485231) (lf 1044925280483311652) (lf 140203773485231) (lf 140203773485231)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 774711505823563816) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675319574692) (lf 7527172396562072010796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778333) (lf 140754334580840) (lf 778333) (lf 778333)) (node (lf 66528440393817) (lf 1071975465952673860) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14026907785) (lf 1144024264971190339) (lf 14026907785) (lf 14026907785)) (node (lf 12685058221) (lf 698136016694919176) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 9395798028) (lf 141302345441489) (lf 141302345441489)) (lf 1157563659344150720)) (node (node (lf 352291) (lf 95668786282536) (lf 352291) (lf 352291)) (node (lf 48933166948361) (lf 1130534357884059662) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 1153049057888632852) (lf 136904835899593) (lf 136904835899593)) (lf 3195205)) (node (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 6510223433) (lf 16846258284) (lf 6510223433) (lf 6510223433)) (node (lf 893009) (lf 130853024677926) (lf 893009) (lf 893009)) (lf 136350381572163))) (node (node (node (lf 13490266249) (lf 819749701120606252) (lf 13490266249) (lf 13490266249)) (node (lf 135802505322663) (lf 9150485876150976970798) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 666607516205088776) (lf 1728667) (lf 1728667)) (node (lf 1153058410315284696) (lf 8560262142076933308496) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12147925139) (lf 1135030264486920288) (lf 12147925139) (lf 12147925139)) (node (lf 12819292335) (lf 1044920334828765192) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 8707836057283482812428) (lf 1990891) (lf 1990891)) (lf 3227913)) (node (node (lf 125905424130181) (lf 112161729380396) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107132035209) (lf 10403102742) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 135249997512726) (lf 16040943787) (lf 16040943787)) (lf 3359063)) (node (node (lf 130303739076749) (lf 8264916056523206393896) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832836757) (lf 138004279394372) (lf 14832836757) (lf 14832836757)) (node (lf 16712114419) (lf 1153051258119880742) (lf 16712114419) (lf 16712114419)) (lf 963877533110681628))))))
set_option maxRecDepth 524288 in
private def p31718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d4a791c16305023c8a091c5490245401634d861c864b0c442878324a0070c4419250018d6a193a0d9c06502c60a040d94fff828e04227fec49509cd3f0e0ae8fc29ff714c47e54ff980c63c527fbc50d0cba3eb27fac5770d6a170a7f9c57909093fc63d487018f161c040384f1180d23c427f7c73709d61d3c3d14fb980ce3ee21fcc3f909093fb629f833b86320cea215c31900ce10ac19e433b86820cea7acc4af1eb13fae0e580808e171ef4385474b806e020214fc7d10e960a7a026c0e7005601327e5c15d03763f2a7f4c5e70c9d3bfe28f8fd68dcb0c64372470d863214fc372c379067510360b18efe88131024235840c809b01540ae83130106083c02686e50f7e1c34064476b8e1e1daa7f3c4ef0b8d3f9623d847508593f8e159821c9fc30a9410e4fb98a7e0c641ba8fb89fbf0fc42424fdd89f613f40104fc5862609b47dd81970edb3f143b64fdb8a8215a213fc6350a1109e613c827f057d1e763df879d09d506c60b181b09fb3005c0614fd78aee16927eac5770b8d3f4e188802906493e360f382be8ebf3e343af4fd180523f027e7c53f06320dd419d419782ba14e40cb4fcd8a76171a7e5c20f03293f260cd85c89f8f083406747699e021da27e2c78b0e69108e23a83b08843108c21084849f8708440ca4fc18622146419244358ca216fc2844433886611cc21a4fbf80d23c927dec3ed0861014e13680529f7714dc20d832e8f6b1e2c380428b80b20202144c28905560a2a026c04d0106000a029c15d00a51c3e3da870e9f73109c19e4fb78012001408d4fb5800a0472029c53100a6065a19bc319066d099e031833a84c7099c15182629dff01a477f4123884a0cda08fc1230022047a7d9c63d1e993ec60b0803d031116ae07481088b4f16ac27785a69f5f0f8424b83ba9f5b14bc2ab4fab8bce18727d4c2ff05053e9e074811c82df056c01681f902dd195e08282608ca7194c27c86569f4b058c0d9c54b03653e8e17d8f188e9b1f6c14f875b0e991d2613887d50f761d227d0c6510c9e0a042174f9f87de17ba7cec109080d3e6e0b281e100413e6600985088f670c4c02a832e8f571eac3d94f97847e0afa7cac2a7057208027c9c1630a8e14227c8c5cb0df53e3e03887278e4e3e363df86fc8e7b1ed439e4f8b86ce0d3457a4f8983be08727c3c5090d1617a424247c38a7615a20b9c15b1df205ca377c7c30dde3e163c784c48f730bbc18346f18de21ee27c1c2c90d250c8e18883228ecf1ef43b34f8188e2120c1d94f7f82b605ba349c6830d253df610e85c69ef714ec2b34f798622143c1ac83229eef1c243944f758a1e0d742ab4f738c321a8a7b8c49d07653dbe34484bb0c961b027b6c6150c0614227b5c6850c461aaa7b4c2d30b221a5a7b3c7950f2e1d5a7b2c687093e182c3534f6385fa1b0a352c4a30d493d861ec85b31d213d7e34386a30d4a179c29285088dcf000c37386e49ebb15f41cc433f80ce0cfa7adc6890c6a1b0423985ee9eb3131c3588f578f9e1e327aac1330f221c563dd8714867f0c642158549067d3d4e18186c49ea3148c0e4856a9e9f14440b74f3586323cd27a6c3010d7d3d2e29085689e93091c15f4f478c261a027a2c23f05093d0e00b811c8d8b1a24362433986320ce27a0c3ed09093cfe0ef82009e7b2d7c5ae84848ec71e2c3b14f3b8f7e1c9a19cc42706de0ce279cc3711e6f14fc7984f35884e0dbc19e472d81d60afa376c6ed0e59024609d80909e670c6419c4f3186320cea797c5451e5b153410f4f2b82c63caa792c3191e493cae0d885410a9a0e22348c6830d213ad600b811a8efb3ad43be4f298aee170a793c6890366151c2a586c49e4b153419d4f238a9606c2790c16303653c7e077811a9e3b03a408d47798ef21f443c64f1b820603f40104f1983be088a78bc49d08093c5618c833e9e273bec2634f118632153419f4f0f82c615340d94f0d892e0f841d94f0b87da102a784c7610e131ed43844f078fa21de2782c49707653c0e34386a49e031efc3af4eff8a9a06c23bfc7d10efd3bf638d878e9df73ac43c747818f2e1e0277cc7630f161caa77bc4a307713bd616c8ed89de715941c646bf8d121afa778c5f7059e1a52777c5770b453bb60ef821e9dd714f42b3457183be16740bc82028adf15bc27685709dd313e427f85c29dcf13b427785c29dcb1bd43e54ee38126161476c47af820e1032379c6f30f5d3b061688ec09dc31f3c3e04edf8d0a12d42d986aa9da30b347684edd851a0acc1134edb82ca059c15f4ed78d0a12d417885b31dae0c1a76cc1df040d3b5e39086b08e5f1cbc3de875c9dab0e542424ed38d0e0b9c2cf86a68f371a0c3cd4ed18d06124c2fb86949d9f3adc1834ecd8ea61c6e3e2871a9d9705d4764c2df04013b1e3a987418f8a1d02762c31b063a1212761c0f30be2101a760c4930b1a1a5a75fc23f1d7b077c16f82be9d7704d424981429d7303cc0974eb79d621d4a37cc6f90efe10723cdc4930d291d6639285cb8f7a1cba2e4c5c909ee172a37bc6f70eb11b8e371879b09d53ad63d887d69d670fb42034eb18f8a1f0a3e7c7d10f9d3abe04982069d5b0a8c1424eab85c2097a754c2df04051c863e787d10ea11bd637a872099f733e42e98cfa9d4f0f64752c4ad098d3a8e09a848d058e050a265c39307611326265845f0991) (ReplayFast.packedGroup 6 0x12e436483011e061b043618595222544960589124a257077c1818222a25305d412e51278a82159a892c0a70041448e0ba81cea243182c88e511f8e721f2a88ec2e70da21264351511b8b160e4434b91198e9e0e9288bc391074944562a381aca227150c7af51118f9e1ac2887c1a7019a0872886c5b30d61442e31186aea2130804883c527031d441616a84930b0a1a5a881c17522021a6c101510182ea097a87fc3ed085d43f62f88260a1f70e441e450f981e6098a87bc061004143d63e5877509811df63be83c4a1e716f435850f181f2050a047c207011e16041cc50ef8566080a876c3ed080543ae1568202a1d312d487150e78de21f521fbc3f70909439631986ae84e3045413850e385ea438631286aea1bf3b9c82f50dd8a8206b286dc6650de21f1a86cd0cb0259435e3b9871e8f031e043ec50d58a9240323a7c74f0f95434e294818aa1a31f1c378866aa19f0e6424250cd8f921dcc1d450cb8e361c4a864c201218f078c2d050ad807e42b2862c03f0311430e0cd821ca183148c0c550bf80ce3cca85ec51d20d942ee29190b9807206323dfc3790f7d42de29090a4a16b14e40ca50b39f1e41b2075c0eb049542c602f811c84d309a40cb50af822a065a856c0ed021142ae0138f8f212142a610d80cea14f012403850a58a7619dc2b450a380c6402a380c7010e69428601483248fa301843e8509f8106032284ec6fb0b961ec284dc03d0319426639a83410e01414628e9050a12f00f407250958392063a849c03f0a52096c0c750918a2241b2847c50f20f93dce7b986fca11b022c7ae508b804a01140384fc38a6a3f0a844c5210cee159a843c0671e6d42161cd90838a3a0c8a838c53f20e141de29a802520ed3f1628e8fc4a1030e4c2c1507f847e0a1a83ed00320f71d943818070a0f3018c79b5077842e41d603890739f220652838c37104cd41be2a681aea0db00b40f98f7ea0d70e0401c81cd051541a6294818ea0cf13b4798506580720202831c2df1db1418605c83b4a0bf14ec2b5505d8a46063282dc1f320b314747bf8ef92005415e0d881af031e3afc0c65055855a081a386c05d0e19414e01c8188a0a300cc80143bb8a6206fc0ca43b5876a11b41dd4ef18d6a3bc2827c03106411f4610d87d087f30ffc1fc504d8bfa1422825c2f90619412626286e90f1d411e11f825ca08b091c7cf504383ce1422686c4f70b411f163e28d0c9e4f150c79347c59b5a0efc3e24f098c26100a6e8c515010600bc0fb80a31e120c8a3e2cdad0f8a36ac1bc805d0bc23742820c4bf02ad40fe77387c2a07b14ec81dc51f0ad140e6290853d0cde15a281bc301057d40d638d8ea2a06701647d350318a8a3c52817c495080940b624b83b09ba30f0478a85451ba140ae780832481e303fc0784f4f805e3d3a3e2cd0d1b5a0efc3e287bf1b55343e08a89b28f8b36b43e28d0ea053045419747c5a03636b41df87c4a04f083c0ca50258cfa15ba7f4c53d0cde3fa2811cdb1037a3692810c4e906451da63b4832ea03f101480ec47b0765406e02e8f328f7f01743df5019872a02425cdcb991736121276ec2ff1db93fee6b1826d1b6d3f2e78083209f8b0e7c1914fbb80b204726e2c51f0ad536fe51383dd144536ee6df8dc506b236ea7d0cd0d077e36aa687c5e11a1d3de63d38f739e02400a7b5c04f041e14c40ca4ead9d5a0c327b4c67d08b93d3e1cf8f789b7f0d341a18dbe814b02940104f279dd2193a778cee920013b0629d8f288fa3151c0d747c58bc23712134c269023d0cf62a6833c8f7f14fc19e44358a8610d23dec54b1f411eee0b18f268f6301147fd47af80923f2a3d1c0551f891e861898fba82b7056c7a7479f8d063da23cbc6871ee51e562598f6a8f1712743d74143826a050a34cc6830d3105b60ad816c82e3056c0b84145826a051209fc135027d050609a8140863f0c4418f432186220c82193c311064d06660ae8198865f0c4c197419582ba0652356c6850d591ace34286b28d5f1a1435746ab8d0a1aaa3c4c6831d811d6e3418ef08d2b1a0c34a46978d061a5a358c6850d611c8e3ad87228e731e5c39c47758f2e1e523a7c7970ee91c5e3cb87168e071d3c38146eb8f161baa3b9c7b10ee51dbe3d8876e8e871eec3a146e98f8a1ba23b8c7c50ee1119e3e884668e8f1f443a347078f7e1c1a370c7bd0dc113ae3d184ea8f0f1e8427547858f3e13aa233c78508cd1ce63c484668dd31e1c23341dd8e720772001c6e900051b8637080028dd71bac001501789fe168a80ac545066d065e02a819684cf0c641334f9f8d163e7a0b7c51702dd3d7618d8f5c8d4b1a1c3524f638d123d8a19cc06706713cd60338f349ea315047a840f1827203c22f7c68b0bdd07ae0b281ea8d7b1a2435e46c18d121b02361c6890d8506be0b181ae835b058c0d6439986360e620a7c137029d06460b08190831f05840c7418b82c2062a0c6c1610319160e34685828d471a1c35146a18d0e1a8234fc6870d3d0cf618c833c8497059c125418982c20622353c6870d4d1e6e16a879a9e470194791442b8a9210aa7b7c3011edd3c3e0348f0e9da7128c769501385660ab4142501184361722807c3ed0859082e36e860b0db5081610282a50415403602e8f30a017151479850098aee168275fc2ff1d7d1cde3a78736a003150c80050078976)) (q (ReplayFast.packedGroup 6 0x2b7e1a08001163e463c06d8adf18022bba56dc2a70572081c04d8ba300022b6c5b8918f8bbe2bda5b8c001054e0ae4103809b17462b6c58f81f700462dc428a83a301b62b7c04180a30e121d841934b71854e0ae4103809b174600045778adb963e120c23883b915b6038c01b8b6f03ee467449b4adb88e2120c1dc803703ee0e8c49b8adb0bbe2dca56dc3a308e2120c1dc837d2016297c5b8834716ee14ec6e8918e926f04dc49b803700720a9c15a825d15b53746290867b0acd00060008b1e98c3012c09d80cf04362c6c1dbc1bb0a72468a000cba30136008c00083b718c2012c6e885dd16ae469410d8bb7037614e48d1919186922ff26e8c5dd17fa0d246004c6198c2177460d4c618a8a3cc41a08dd101b631826e8cc01232131862ee8b56876f0edc000806d1746026c011813b01ca177c6198c13038a428c1a080cf04362ecc024853123452cbe1a083672146306a1dbc48308e20edc00081f700da0a9c15c820706523184597834f070e297a630c3a1165f177461940019746026c0118b2f0a2e07046308001009642cc1a48b03869e2fd2000c06d004600041a080e521462c0a000c1c10a2e41b4394870903ee42cc000919d0145318659781c10a2e41b439587b51746026c011813b1e723184859908b009601245a790a9176131861a08b0306920d4c5fc847109060ee460684df07d12c0e0e0851720da1cac3b1802316062fc261bcc1706be2fc2597c1f701360a9c15c8207090611c461b8b2f18c200fc0bd83b91ba204dc49b8a47232703e45b4518f88e211fc2054dd187462f22630c06d039d2cbe61b82a70572081c2418471077207dc5d48bc903762cba629c13b215130de61b81c9172530de5d187d117263d441a08b49179230061d18dd09777035c1114ba38ba62f82597c3a313f52c0e1d1832695b703e452348798a8206ba3f7c763064d026e15382b9040e04e409d8adb01360584852802123361fbc0fb85d316651fbe238848307720ae409b82af165e318443c821f17760844451809f0fdd21e60e485d718a5218606d822281372b6c15382b9040e04e4157813b2356463c44488790446087c0b18021233e463c09b87eb165e2e8c600809b073e464c61b8c5301b221840e08b0290f3463c43c813b019e04e409d91a702c6204c010518fa352463c59751ab890611c41dc51a983e607dc5d151a7a34e084c1078bbca34f120c23c847108fe2d141088f3ca34b04ec06751a1975a083c5a650a5827204ec8d04b5b836e36b256dcb5b054e0ae410390a5027204ec8cd81f503ee2c5c0b0802109e606340da8adb0bbe2c9a56dc1f706322c945918b1b234a015429c80d915b600a41a491a2a34b140427d82b9055e3df28d1c13b019e083483a51a1831a05842798020a3370a9c15c82072335467e06d919c911304e409d8889111600828ced19d07420e74591519d964e0e8c5fa519b827204ec409880f00412b9e8cd81b703822b9a8cdcb9103762b928ccd199038606f45c85199973e06dc5db519785720abc60fc5c701b608725adc2a70572081c85281390276465c0108c01054e0ae41038bbb02c22e8c0db8b2f03e6217c27e848308e242f41dc87251112172c1cf8c3716b6307c7988f3900fe074a5adc13b0a7201545ad5197854e0ae410390a517762cbc09d83191802307c017853900aa465c5d181f30a3a06dc7bf91990e49465e5dd8319183e015429c8c01005e13cc09d818d036a465c62981cd16060d2403886fb2333172c5add027032a3f1c5ad5197836a2eec18c8c1f180200bc1a3850f232a465c3b19002a32f1cd47b585e116b6036461b51958a9e075a852c1390276058c01090a517b92186600851d03e600bc18c8c1f10c2072c58183492329464e18c8c1f18020d1c0e1815b110e2184395807f0f6a2c0c0258070a14b11c424183b9232611c424183b903ea222c58f81f50a2e13cc18c8547054e11c401683a317e217745fe858b181a225435390a5211206d40e5834115de465602590b2a32713cc58f81f711160e8c5cb818d039246462ee8bfc90f304e409d887910ee00828c7c1f5162d1e5e24f82e30f2d463604f8144a3170c7418c842ea3130f44244809f028a435c8b851878a4a100a8c2c48b1d9e1a5a8c1c68d0afa12128c0c16502c608728bfc48d21e145f63098408a2f712bc3428135091a1ba28bcc3ed086d45de1f6844d080945d60f28222a2e70c6c1d85171891244e28b7c6050c2e14228b6c4af21c23d5c262516b871a0e1429f8f14a1c30bd487051699dfa131a8b3c0bd029d459625789cca2c7394466083491cd5458625086d10c1644fa88fc683223d457e2bc8398a27f0ba4351508da11a121287ac4a7227d089631d84bb0d81088611282ad04411e7e24490f50f3d45760cd8288a23f447c34b515b85fe066c8acd013043d455e2918190a2ab0c0c36151538b5a064c17d821ea2a3152c0d6514f89161d6a8a6c2dd1e05452e293818ca1fb03cc87e5149891e1a5a3a6c6850c4a08f43a686ae83df07bc12851478a4e062a8a2c63d0d81450e0cd821ea28314a429386a6a1c312bc870513f85d23c0a89ec7cf221944ee247879ea2730e441d451378da244d630686a2a26712e43625131834e3ea2885c4b3221544be17886aea21b12d488647818f021072896c17504820972889c49905ce) (ReplayFast.packedGroup 6 0x2184100816102ee072401091a7103146760b0813902760c641b8802102ee15aa859c0010682147c812856b0a7e42465e683491791409615382b910c2080460580db1ea2469c157822302c204e409d817710320082802c21f23492e0e28f82a708e215ac2b784f70cf619f435185a0913f00940148b2290c3302c15c82af10c242cc84891a51816000457583e30a3e3ce45c18ba3234e227a5d1c1bb17512e0e09c82a708f20abc15a847f0a823c842b3830d0ce219f45c1489f80022bac84883e31e72227c5d182a7055e0c340e79024974730dc0e78a08913f04e423f813b02c22e8c61b889f004200fc78b4ba3854e0abc186867d17463f7401f851f08e211fc33e8ba30ade13e40bd9005081542ce848813707ca055a848c471212211fc859919786f6100a859d0910002147c2d285a708e213dc23f85671fae100a853d09d163e2f345e48b9300961474859509d83822e4a848c2af212200042d3869b054e04dc1f3830d02ad424600085a70a3e169427b860b0acd423e02287af0e6a1ed479c8c3700e13cd67bb80a2984f0a9c15a8541039215a486090a50c1a00fc1304c0b800215dc6058f35184d30de61b835306922fe27ebc2a708e22dc27e3c027004a2c5a7bac5c30d8e451279ac51f1fae168c29d82a708f20abc23885c307c6159c36386a30cde1b02796c1c12179309e2968bd8981714b45ec80010a76309c7968c0b0cea2e8a796c53b000215dc23c82af187e1b045ea867d174530fe29d85c2984f14ec0008577054e0ae41008479055e10e46058c27214e11fc21c84712339309e23c853b0a4e15dc09b82af0ace0f8c2d085c30d821b243658156981714ec00082a7057208042938c0b0ad207242bb853b232d302e238847f0cde100a5cec6350b852e0e216811d050d2ca633e8b0e8a5b14b45948b9d0682402c605836906c20d545c14c0b95e60d1c5774b9d965214b41a08b9d15ee0d348e18af2973b14b4594834106ce0d548e18c1296c32d841b0836717e92d8657b835915dd2ca629691b906c21bfe2eb8c048cc70ae4157813b019e3cb4133452d8cc62bac0e28c3f1652009429686ff0aae0c9602580710dfa3c042eb832518091bfe2968663187e1bfc15c82af02760dbc798854d043e033c8d389908dff175c624465d808a011c5aa8f351681155e2eb8c228a5b198c61f8b9d0dfe2e0c5758b29004a000429381c518162d8404d852d0a56151c5d88049234601c484e8b4e8a5b143c2bb80250b8e3fd4614852d1eea1bf43da8f010f520c8c2ab839b0cba168434d8c269eeb00948458071169e012410d8bb096c3198c5ce86ff0a9e305c5b0900a981715dc293816108f20abc6058c17063215142848f150b86190c3604c0b813630aa5c1cbf901362fc237fc0010aee2bac3318c3f173a2ca40128527038a14bc02580710dfa1bec37f87b50e0e1d9c39e87a91eea103c8478bf9170614346048c0d0276137c33c869b0b46168436f81ed07360c148c782391f8e2d325c1c52f0272155c32d8c0d1de2302c3d0811d1705423e5758663187e2ca40e2802521212ca65948b230bae2ccc014809b211e2c925cecc3f15d6198c2eb8b9d16522c5c599802701362c94591908f809607148474b9d8bae30fc57581c50cc600945ce91bf009642ac03886fd1e0246ee1928b96973b0714241847908e211fc5ce809b174e42ac02280db1e792e768de8b9c987f30fc2f08b26987f2bac0e28025187e17846098bf52123012c8474c3f890611c484883b30002149c5758025038a198c8e085770b4247148dd86fd1e0217845fa8c431f821a6c61f51c7841a46928e2c5e1185d47062f085d71875424657581c50cc647048df91c52122175c8de872b0f6a17848dd8c3aa38b17846d651c3a14603928e0c025038a04ec297804b215636b41de83bf174e2d0c8d180cf04362e428dfc1c50a9e120c23c847108fe2e6c85585d7009201146118bb1169e07643e851bd838a42ac2eb8049008a31245da8c5316a9109e5b78427024a2e0a8ddc025211601c40248047084e2df46298b40a373175c58350a98a863fd2853c6c10b8542860e190908cc7198c5e44b6182c204e4238847f027646c459dc021007e1012331caeb038a00045b086610cc6196c21c8029215242843ae87670bae46ec8538b3b2372110c7ba51b9a372309a634cc690a8e150c5e14c6998d2152c5de4b3b967615142a48c68a37700045b090a90bae198432d843908e211fc295852f0a62100c59d91b988f211fc6118c2918562ec435a85e70f7942a6014850f1ee53dd6025832e96c32bac0e2850f21423c043d385d71eea46bc29591b6967704ec8dc8bc318d22cec854908b16c146e619f91b91fea04a45c551b982522e3a8dbcbe117d23fd45f651b58aee3e4a8d9c0e3070546c618c8388a35f14b43308556a35b13dc2d244278272109c08e51ab830208028d4c20123512dc66e88b70a353120c238919f876616927eec13902763f728cec6770805466e21c84049f9701c47e586fc9747147c1bd856696e319f43514adb8a52102a3f7c7ef0e5505ce0b98322800300045ee409b86de402a000c09b15b6000423f847115bf00dc202400180022c7c56f83a315dd2b7e0008ba3054e0ae41038b1f15b62b7c8058af315f607dc5b88aeea31f020c0514b71890611c41a283b914bd))) (q (q (ReplayFast.packedGroup 6 0x58c1d9833b054e0ae40e38201000201e45cd433b964e0cec61d85d718650cee073832105720abc19d80391fba2c4a19dc0e706422c9c587848308e2058c1d9800105720a9c1008b9b0676153403d8f308677120c23883b306762d9c1cf807b14be0d0c1ac8c1a96cf2d9c5f84b9b827204ec0108b9189e614042d24b0f83da2e6c5c88b0e973700e48524b91972207cc5c94b918bc22caa593c0e706420ae415781cb0a822c4e5dd81ae961f2c9c572c1f31b5913a65878b22864313a41904861890611e4238847f164a07cc5cd432185722b945e88001055e08745898321234e0dbc296886121421cac3b18f4f234121865ab820f176d14b65c8820f16850dbe2bb8fcc86432c4c15782b9043a0a9c5728201026e0c8443b87ed013e3e04450432197a22c4c15782b9043a14b41538ae50402039c241813908e204ec1d9836f06420d04010886123323c940f98b9706b22e7a792c07913ed2186241847908e211fc4308f371e590dbe5e88b13055e0ae410e852d054e2b9410080e7090604e423c847108fe04ec1d9832100423c948cc836f06f23cb67968bb086df4664241847908e211fc79b836f1e5b06dc5cd4f2580f601e45044b13855e0ae410e852d15ca2f440738b2516362c4c58b81b7041e0c6409c813b10c23f740108f3100fe218a430c48308e20ecc03d807914120f3c505452d97a213a4430852c911301e40104861857213a424182a715ca08045e880e708e23c941d98861073e222479681f300f6297a444c88903e63cb61df8b429e4b0d0c4304c6186862ff2605c2b9055e4012587c1f3172d2b965e880e70002120c15c8139055e11c409d816100720ecc7ee8021064213a410e852d15ca3f548d34ae591460e7c430c3bf169914b61df8b1289d3035c07343218632039c5928bf1073e035c18c8bb105720abc10e8b4f041e228a073c0e706422f421dbcbf100960ef41df8c05169a15dc29d85c704360edc5d6432187a60c8219dcc0b16490c86000852d01ce2f64241847106420cec57283b310c214ec0b0851f0aee170c2d082b508fe0f64587869b1fea1b242f788e50a110cee190833b15e613a4583c3bd160d13a615382b902d20804000852d01ce13a45ec4c478a3e311a190c33b06420d3c1ad8bf0988f15dc29d85a30cc73f5c2b3432186760c843318b2498170ef45994663913e176459983bf18c22c4a190c52d01ce0cec5ec800109060ae41538471004a0c840b4866304020ecc5f88eff16cf0ef4602432181ce14b419d8bd90002120c15c82a708f211c423f832104022e6c1de8ba709d33e0477f432186762f345b3852d17b20094605804b004a311c0dd8ba906421d84384918f16921f44274432186422f22623cfcb1791302e02581b503922ea41df853923462d225b3c0e7000214b45ec848308e207b41d98eff09d12cde0258bcc867714b419d8bd88cc70d6c3318f2c86770cec073800105720a9c28f8b370aee2d9c0e491a896cf147c18c85771f26120c23882b508fe103481e8637076617bc2fe85a0967704dc0ab4b3781ce13a45e846e7839215a2274c5d917c10cee073833b0a7e0c64241813908e211fc09d84e9166e058401083b3007e1b9c1ba8404966f000419d84e90aee039c28f848305720a9c2388201233d13a627480e715ee21862ec8b0689d32e8c073833b0a7e000428f831909060ae409c82a708e204ec2748b1b009221841d9889f164601c437e86fb1e02172c7e18b330aee16942d0820102c23f040108509166e05dc2fe903c90cb01c47c88fc290c313a40738b2706b62c8a274c33b1fda13a2398cc3b06b63012373c0010a3e0ae409c82a7027615dc2d2856b040205dc0b0802089d3039c19d853f0002147c18c8483057204e41538471056a11fc09d83b309d215dc2d285a104020584010850902ee40f42fe85ef0ce21a8a274c025063204e409d84e902c2008401f86e7009201c437e86fb1e02172c7e18c3b180a2de41cf904e8dcf13a409d813906320584010803f16ce04940958b7d1f722ed2274c02509d22ecc5d68b91217a198e77c8fc489d3009402480710dfa1bec79d85cb1f862e9c85e8c0486df2ecc5d68b91073e07cc52f433b81ce14b45958aff18662edc5fe8049037600941cf835b00e21bf437d8f010b960c8c27487af032a471c5ab40e78a5a302c4308b2b18ae2bfc0128b3b01ce0dbc5db81bb00923f0c39887351e761ed403883410cc62d5c19d8fdd007e2ff47968b9e86df0c6409c813b02c61534010803f17fa2e7c0e090bd0e561ed4432833b8676422a073c52d10c22bfc59d82b918160abc1b786630446416c5958b5718ae2ddc5fe80e71e4a2eda073c31101060114012815d20ee3f0c1af8731188e1b9c19c80e71711416e0da81bb20de2eda1b7cb7706de04ac6235025804a070482d4b3b8a5a218460d852d10c2302c62b83c310cb036c5ab486195d60a9c15c88610402000428f8c0b055e036c11190b310ca0dec8128f510ad6469c29f91bf1411219606d82b918160abc111889f090611e4238847f10ca14ac2a0853f0a7a469c8de91a50d8a06ec8478a110b663cf2432c0db0572302c1578223027604e4153886104020584000851f08e211fc8ce91a5035e2cec8d38865237f06ec8decbbd176246e61e18b44a34b302c06d82b9055e088c09d8139054e) (ReplayFast.packedGroup 6 0x19742f08053009a1c9c8d386ff008a01c43d4c6fb0b960eec8594727818a1bfa32ec053064a0c647e0803d00761534034850f0bc201345ee8f790cba2d945b985d7075e2de42bb8c5301362cfc5ba8045235e3e3c5bd81ed1fea416a32ec04d064a014c28785e11ee615340348071008a04ac32e8c530dff175c37f465d808a19745a846ff890611e4238847f1e7a035461d4557972e075c83b432580a60c942ab80230052009c2f08bdd026e04ec39a80c303fe2e5a2abc5e10aae01345ee86ff009601c437e8f010e4e0e6c4fb87348e4f013402580710dfa3cec7808bdd026e04ec06181ed03fe056c8dd46ff809a2f7409b813b18260ebc06a80c3169e07b40ff8045173201c4393815a8aaf2f742bb80b1016600f401d804d0aae1bf459b80708aaf01345ee8f3b20562dbc5cb851102e21694127852518110c9637f8557009a0c923d1c1ed01851cd61d78bf48dff00a437f426983fe030a029c0e704d2018402990b3009a039c134806100a62e8c8c887350f4600948ce47a381ce010c02680710df6172c1dd85b717c11cd6073804316562edc62b802510c9014e13480db17ba15dc073826900be01845d1804d0f523ee40298c1b176e2e243d1900518b5014e5d182690f52039c021804d00a61cd43da889f00e1014e0268ba304d21ea47dc8bdd0aee039c02f8061200a282c5d88b8500a630a2505c0e704d2017c030804d0bc22ecc5c387a318811ea65978c3306aa304a274d029032d09a65d184e904d21ea460d486188f20abc15a847f0bde1a6c36047a9969e01345928bdd1416422c37d85cb1ed62ec437e8707004a020c29380e70026001400a82b508fe155c2bb85471f26171c2e1819d031e06340f680a3073616845918c2a84d32f7427485271746039c021804d10c20d541348b1f004a01c437e86fb0e0e1d9c5c787a90bae2d723d4c065168216b43d44b8f81ce01945ee85270026001400a82b508fe020c1e187a9171615dc2a38f930b8e170c0ce818f031a07b4051839b0b422e3c591d16f0d6a17ba3d4c0430f42064c63491b717b909a644f806d01ce01ac29783550086013403886fb0b961d9c197840f0f5209a45a247a986aa039c021804d00e21bec3da87a90b961bf478082af057208741e1804d06aa2f7423c82af1ed646f42bb85c70b92401463486c11fee2f0434d85a1175a0e6c4fbc50f064521860738043009a2cac5ab802513ee01c437d85cb10c22e240328bb70a721eba430cb571656039c2748ba300da042c0358bdd000a27dc1e18c570a8e15dc02185270026005443081ed031a2c5e0ce85c690c32f742bb8083004a0134153847100e21bf437d87070ece028c3d0839b18b62c4c2d044e99746039c021804d05720abc7ca8fc7232201c437e8f3b10c213a4106821d033a2c5c5cf8b2b03e6257258bc0e7008601347e380710df61c2c5918b43213e2c5a591c0e70086144402690ab1f9a2c8a430cc1b10c2056c5cc44e981ce13a403681d3034a010c0268ba3232242f48cc892b215646762eb8b32a3333f545ee50bd81ce010c0268fc71746464403886fd1e762e7c59590bd17f946464fb8c1b14170d845f849f786aa4642495cb4307862e9a274c06d174603947ca804d026e466449589f705a2218427482350692281c504815507c628348c48a0aa3333e54115895c9747039c034806d03ae2e8a859cbb70bae2ef2852c06301c92e8e07382af00c60ae4034821d009a2e8c8d3895e9e273c4c34b509d9d4e3bec34b4ba3855e039c03182b900d2087449b8bdc809b2f745d1908f009a2baa847c1c517b12e8e0da804d15d6427429e8ba30a3e15a433a908ea13b42945d1c04d036a427483b8aeb01ce01945d150a5809a2bac8528541174542960da851f213a41dc0738005031e00540268aeb02c20ae415782b508fe0a1c8528ba300c206b411185770a1218042f750a5836a40ea83bc03d20ed4276026909d15d5423e5bf812917a941f60958bd48cf70dec33d856e98c3318461950778a4e07fc0c6404d809a0164000404d809a00dc0da906f0102015c02e80e317a22d241df8bcca0df01d4000404da0ee06d4837907d0702020402b805b00ba03745b48b4917522f3458f804d16fd41f65bf8b69024e2f5283bcbd920ee06f45d4507780b60002630cc61183541be002803501cd416e15384710b4e169429286a2a09f04e409d85010a060082000c0e301ba0002802c5430b8d3fb61a090029faf0d040e080709f9b012c014907c9f8b03840734fc1827204ec0b1806900413e3e28e80331f1e3dfa7dcc0cd01cd2cbe1a78b2e9f2300fc8524f7598763f0c5d94f4f89260b5434b4f3786c20da45fc4f2d96ce0f04792c3bf18452e6e034906e96ef124c34b4b67890611e4238847f16a23cf41de8b4e964f13840ab4b139fea3d7a587c26d14f124de2a28fd4911318ec21643218a0213cc1f185a481cf000407180e680032f44073832102c604e409d8b1f000206d40e581c7126e0c6444449378bc22ff45cf8c1b073e00bc0f9851d1efe0d0c77c832286770d341ac8bf0800317840008321090611c4073816307660cec2a381b1161e1f4458f82b902720a9c09d8bfd073e2c4c18c8021007200dc1008b9f16ee07cc49b4b1396ae0efc60d4b0f8a8e15dc23c82af0a3e40f47ba85a08677120c073832108e2)) (q (ReplayFast.packedGroup 6 0x259a029c05300462bfc07180531836008c57f8c3306e200021dbd06f04d10dc602b852c864b00cc37f40538046014c1c08aea80a72f7428f802300a615042b5856703962ca2029cbdd0a3e014c29d8635188e15ac07381ff01ba073a029c04d05720abc10f805304d2015c8d3807312bd09a60118aea832b00cc28e8f7e80a7008c5ee80e7032a00d43938052832b2f74073851f0046413c7ee86630b420ebc07380dd00a72bcc5838af680470654848806d0046039c03180e500a606545ee851f0a7e0d042b3826917aa0d7c5e44269854e0abc33e830d026e2c9a011c0d317ba0c640118fc100a60ae4157821d0e6a0654070873117a20d6c1e08b4c832b008c5ee8053009a0ae409c82af027613a4134819506323f041b89071043a24dc8d3889d0042010c07091a700e21bec2e5870b064a3f0c58d909f16890c96241847908e211fc599909f1e7906565ee8053004613a413483b70a3e01345f8832501ce0054009804300e21bf437d8f010b9614cc0308bb11f86308c2bb853b0b8614242e387a1041a168432e81948a670edc5ee8053004613a45f88325164a09a402680e7008601c437d870b169e14cc0418c2304260322192c04d17ba04dc09d83af01aa030c5a781ff008a0c945cc44e9876e13a45e64325804e01c437e8f01026e04ec7c78325210513a627480d30632008c7e08701009201145a24701855e0c640118fc10572087409d81390f5200840b0904f09d2014c29f804d0b8e1c023d4c4e900a62f7418c80231f82013415c8137055e04ec0218063043a1cd438081ff01860e6c5e480291f951cd629f8fd48e031cd42ec8bf51eea00a43804735826e04ec5d38c05004e3e3c03881ed0dfa030c780908489d301b407390a5009a0edc0738f810086004c00a8bdd00a6147c0368b25004a01c437d85cb01ca01845d88fc3184615dc29d87a8876f0edc0128b1f17ba008c1db8269004e00a439a84e91b591ea62e185a10f42142239acbdd00460edc0148137027607fc061873509d30efc0698b4c84d3009c01481370276227c5cb83af04d10ede0258023009a2f7409b813b09d20edc3d483af01aa030c0f681ff12563e3c5a683c318091ea61db84e90652034c5b38f2d078630ea3d1c1c920ed0ede2748bdd00a6147c2bb83b70b4202e42d143b780a614ec5ee857709d2012c011851f009a0ae409b82af02761e8c3d480710dfa3c042e380d3043a1ebc0618c2707360ebc1db90830f610ede5ee851f0aee14ec3d48329076d1ebe5ee84e903da07fc07080530f5e1ec65a183bf1b591ebe025804d06522f747c783b7876e2fd23d4c0151f311e8e29d85770a0a141c3d847a18aee0a9c23887ae89d3039c5ee8053004613a4299805f00c214ec2bb804b009a01c437d87670b96171c2e1820d216a2df43d08bc30d6a2f12299c53b0aee0ae41578f7d01ce004c28f853b002a15dc28482b508fe14cc81e87a30bde18042fe90951f2a168a3d1c0130a3e14ec00a8577173a1422299c53b0aee2c5c07344e989d2012c02680710df6172c07380530f521e8c03288610a662f82430c04b00e21bec3b3848308f211c423f832f10c23cf45c583bf082630ec1bd8c4890c30ef41e18b5116820dec2098b548f53012c03886fb0ece172c073806100be1ea41978861077a3f0c5d98b7d06f6104c5da4861809601c437d876701ce01843d4832f00be172c5de90af17151ea62998539177913a6025804d00e21bec2e580e700a601b45ee86350f520394030805f1eea0ef43b385cb00962ef45c5853909d11ea65ee805301ce18d4025804d00e21bec2e580db0f463d4419490a68f470ca48de91a7216918d600980150a3e15dc29d85090ace170c23c82af056a11fc31a86c1211217ba37fc3231df23dfa192c39b0f45008e19280230dfe2f345f083c316911bfe002842781a6039a011c0530046150400280e7001a2f7428f8577084e3e4a011c023064a0014073800b001a2f74029851f10c200145d88bbd181646e2011c325000a014c0268bdd0326012437f8c370f52302c8d380230df6172c7e181950a72308a011c02300e1219623c82af0d921b0a3d4c00501ce002c006851f10c11bfe0c98325000a039c005800d17ba014c28f806d009a1bfc39387a910c315dc29d8509084f109c2bb800b001a1ec615384710b861ebe58988608f53064c011800518162d9c024819300e21bec2e58fc31e4a3dd2393c00501ce00f41d7837b0e4d1bfe00280e7007a01b41a086ff075e1c9e0e78b828dff1bfc1a4835b18251bfe5818bf0884f168405f85a2864b014c192907d000a039c01d8b68864b00147e7415b823610c2029c06d17ba014c19286ff06aa0d9c1b08b611e6e1cd45f8815b000a00ec213415b863201345ee813702763f040618bad01aa07b40ff8531169a2e5c3d780270eb2056a37fc32500a62ff41ad80e1186519761cd90208aaf058401e8020864b0c945ec452d877e2d5a192c05300da2f7419283190a5a008c01480271f82155a296cbc90bc20c94029804d17ba0ae409b82af0276197437f80050086018c10e8727075e24dc06181ed03fe01c47c7852d0f511c9e3d88bb28dff19742f0832500a62f7437f886517660124393486585720abc49b80d504391c9e29887268f632d4438087b08e4f01345ee82b9055e24dc8d1821c8dff) (q (ReplayFast.packedGroup 6 0x1e6a8e5c7531df13b8e16a84930e363ac477151c9806e0422771c6631dc61a5a8e3c2f52219471638e874304a1470e0088108a38305ac6dc51bf8a4218728dec093076946ee17d830ca3731e6c8dbc493235f1f2c37a8b24a353183c284469989260b5434c8662a34f081c101803d20d146960e181c1193d468e18e8402a34300f401d825ca33f467c56c862915a9467e312863315a546762d984b50c461f3c355519985e244325b9c5bf16e546462a385c2a0fb0b8c83e86a6a31b098401f825ea3130b8c30c849f0d4d46160838f16a2e312748a4c3b908f6102a8a2c341163544fe27c8568a27b110455f50f98be243e2898c5230a42098a880c11513c543f627f84f70ca943de22683ed1e2d43ce29285a2830f061c13150f18a961952877cc410d6142ee35a90baa1d705940b1821ea1cb069c898805f0441436625d86c4a1970974842818ca1873b9c0c650bd8a4e168a359c6330d653e363468f8ca177086414250b587da1134859c49d080542be28f8569215713dc2d150a7893a416a5c3c68b170d4296111821d0a8e06c27a0c49d1e81427e30686c71605302625282e1181109c63148270a13701b48ca46578c32195a84ac715025d238e47188e50041420e30984a121054246842909b04b942361809144a10b097429482609687041432b826304862d0a841c10520b541f612f8527177941c625283b8853b0bcc3e78747053a0a7a837c0ff04c1416e2278eb2a0b344f438c50518c7a0a1a75bceb70f35413e2a48650a0871bd43ec46998e461a62815c2f713dd40a623e846f0809409e085812e9f3314ec7cc50219d9a0c1a803d0cb0265401602b805b0439400e875830c9fef13ec28085c29feb151c2e24fe7838a06ec6ed4fdd85aa3aea7e8c54103b12bae8478aea9f9f0bd489e4fcb868e32d27e3c23f05053dce0498f72984f0b542498c26980b301433146998f9a1a627e0c7cf10c13ee602c811a9f4b1f0c2b48f998a7a1b127cac2b304012d3e2508b4e9f0315a43e1853d0d7d3df629e86509ef30b5486c8eba9eeb095c15f4f738dea198a380c1830e013dae111821d0a8e3d6602d81b09e6f14ec2e24f2d83b20744792c05b1f492e8e1818ba296eb12845ba4b45891e0e8434b4611847e184475f868b16893be6176830698d30904074825c98c30acc1324c5b85921a5262bc64b0d890a7614e86ac968b08fc75f82ff0d1a2d12629c17504092e8e2e085bf1745312634d8262988f12d48794c4196c21f6a619c167174d30a61d18e04984f1a5c772866298470aac12e4c1b8d1a078c15f461185be060c308825e973f03045cf4c178be22c8a14ec29d042a09ba609c13904823af2605c49305aa30140a14c098202459a602cee50f352ff60a680c121192fe603281ae97e303ec080802097c317c43334bd9893a0ec232bc2e10cad2f562bb820297a30b7c159825704012f362768fe6979304540974bc585660a9415c8b9697870acc152825e9783090c2f74bbd84be09845dbc03f03192ed6446888f0a112ece2c68a669763123c2498952975b18ec8034ba7848200825d1c2df1d7a3b6c121850896a312745a88402973f12940a74b6f8c922dba5cec21f1716088a5ccc3030d1219243228b979db6410c15f4b8f85da26e25c5c06103612e260ba81d2970f090c15f4209841209925c2c2bf1db6078c2844b8380ca1eea5bec183040917a62f4850896f70e341c1805d1e292de62fd87ab0f092dd6082814e96e717042844b6f8c8a14225b3c3ef08052d960f1908096c31bdc1834b5d8f3603cc2f8840896af16fc8404b5585ca030476c4b5188f60ec25a7c2df020a03040a74b4d8b1645225a4c17d03b12d162848b4103520a125a1c17d0a1108261598208968318dc31f8508967f05d40ec4b3783be080a599c6851eb127de25089f684eb0d1c13a4b2f85924612595c2d1231124ae309892a96530bdc879433b86763182593c3d122e12c9616690f096470b7c8804b1f806641620eec04f204d057e0af81dc958b0b44562486185ea2182331c2d50cc52c6e0199082962f015485a4b1386be3f42583c1bd1ed5048e18c81229607129c89f4aff839a42ea19ec06906792bde24483dd098d2b16248918c941712341668447098a3bf48bf49f7a0ee149c0c789378206053a495c23f0cad227e16a84930e363ac40a190fd0f3522760cd8fa890c312cc87247b189720c0436047af895e13123d4c4ab091a13123b4c3d90ed11e8615682a104051da621f84c88e6b13147ab86ae8e630bfc86147279ece131a385c2b3054605d41014089843e088c04490f68e030b7c877825e8dff0b7c0ba90ef2201198e24981448cbb01847d246398b3e1a9213fc63904fd14be29291b484eb14bc014850f04ea3eb42218769200509d60148f7884e709d414b8272877701241dd46359e0241422abc53d0cea15b2299c449088e110c562452d827204ec2ab44e98a8a170a23cc4df0dad0dc630586a280a7017c067404d95ee178457f402380462bac029804d000201740718325864a305c609835717e10c961928bf906962fd2192c345068630ba026c04d000201d41b842698a3a0c92029c26900a6017400043b781721682029c02315d6014c000433b8676304c1a38bf480a7038c02983b70bc2304a1dbc04d076e014c0718371068e0d345fa437180e6) (ReplayFast.packedGroup 6 0x3772531cca1038236ca4fcc51f0ce227e471d4a6181c6297e06e83b493f319c433a8a5f0cde157c291851f13f2163493792d51766298c21f92d114c12ece222844125a229b252fc9f90a3e148c2af8671200605542c6858b176627f42228a5e976727f45d950038a3e19c471d4a3b80b606ba4fcc6750ce238b20a3c5610a3e157c33a8671028e28ec96a89f893fb0b6480149f98ce219d4337855f0a46147c2b08147147638b471d858d25a649bc4fc843b093a43b44fe52d393fe49be05c82049477055451d858b1c7528ee5118a31088a38b20a3c66f0a3e19c42b0855f0cea051c0aa86a1145628fc22286a1146a28ac1f48a3a9403163c5004a3b87b638720a3c5610abe19bc28f86710d4228ac33a92d7147e0f7c969849d0812100c079847b07da0ee451d80930956051c498926f02823bf4261529985ae4a6418652d982860b4450052d78a3e19c433a92d587ca125c21184e6a5a710ec51d92d1893a43b2350c2dd0d413ace24a844b1d65082616f81750411461e24984c11df61e6a7f9d1870b421a347f94749847a1d22967c4af05920bc45b084c6a59b0b243d78b6196c21e62965c6d322994b263798792a58f111c2645253860e494c3ab52338da648ca962c3030d7d4b0e29f8336a103164c84052c18b32185435352bf85860c1a95ec4ab087a131295dc2f70e6909d602582748c130b9c3044b5783ce2d5a5d8c48b1761311e17b8c4692570b84495517f859a45fa95cc2b9004616141538206a1d7009c6d64089a1d6022288fc2c9223d1d3617a874ca2070b7c8814f1389163c4a810c2c720414ade0e181b71be5092609c82488e0314843805111895e44442625261a502498495accab06b23322959c447087e29ba958c44713094abe1688144a55b0bac15f52ab936221844e652a9801e00140615021a0420512953c4af095627a2952cee522754a8e0328fa69d5f227c33182b31d5d17be12186070bdd4a86932856c959715342844583888e111456541e983d2160a94fc1c51c120d2470a5283a50232ac9418cc8a53b0b440a1529b85c61a9a888d1110f194a6615582a104bd4a5e0db81c119254a1e0b09286a52b129c353529388b20e2a948c2b3047e2e72947cf0f03ad4a36004824101fe432a5bac2e116e903c61f880f09f3f090c7cf528b86c2393a944caed038a2f6a940d2811cb60d24739528782ca080a942d28119564a0e1a38cb6a5030d541b08e46a4ff16140114cf983ea07cc67c527d993a0714713527b8a42148c12f5279858a261a93bc2e322de1a9a39ac4af0e693f9e7f39277037a323a93bcfe7193d49d625183b0a4cb0584932527382f60102938d1a1018502ce059802081e30904078526f8916123449850b98a4e42e2936c61b04bd255e245848d0912255a7cfc6071f3d2b1e223843f088a2b1a935c40504b6100a934c60704c10fde1fe83f6a0df181c8374b8585be2e12933c2a10d8930a66148e20a4cb058c0e752638e362b12930ce691cfe0d5465f525f8602191490750378d1208fc81b525d80be01847e3525b891612244ef4abd8916122455e525985c204dc5d3cedb174e0afa92bc1bd162d495641d88132276215a929c775099149462238668a49f10fc2238ac08cab141427d8654a35317fc8d451f1893e47c2926c065085d3ec68a38fb10769486624f8f6d0d452dde16a871b1d62198c5bb80932431492e2ee8668a49312445925247892646bc3c4522b8be248aa880d1011371491628f8eeea487066c8098730a483149c0c8523f894210122f4cec50bd2121291ec167003a004c08e828ca477092c15f46098b36182435052398976455291bc1351241439e24f8402973f439c334493785ca2e7a05dc4a105ca02ec49b46b385ea1aca862d0d3228e3ec48629170a46b190408e520185ba0be4900523385ba0dc2918c2c304a548be0b4825088cb0b2434b429d8f9e0a7423290e29f0f15247c3522d80da04c2915c0f304a548a67588b4ca44f2ecc567858f14e52ece2c58bb28c730b9c31c40bf82ee02fa912c2e70bfa1a8a911c2e7057d48861008577243f149c2d0521d811a0e6290dc169243316141024bc988862f2290bc2cd01f247168e28b24a42b00ec08440bf817e0802909c2fd0d9e0c321fac5ed07ea092a8d3d1a70d4148461789204a41f091c142520d83360bfc77650ef85e243ba6aeccc71aba04946ca42498d16092415f520b89fa140c2e152098aca11641c651ed858647f2359c4b30d650a7611e829c9d773aec3cd80f323d9481e1678b4ca40b4084592520382c2058c0e852018da60c321b8c49f06e12a462d985b715211d2608a8748853b1a14312829ca3ff172c58b51fd85e20c1a8fdc439204d47e63a887cf221547d625191f4a3ef075c61f8220a3eb1664304869e98af0c0462b504d89461a9435185930b3241328f9c53f0a1147c6305869ea177066c3988221056642ea8f7c56503ad47b62f8905a9d5b0be4367863d1d59425684a871ca3a347448e7474985ea18cc3a488608e2f1c5c3a251eb8402476e29391daa3d3069c10e51e784ee08728f2c245057d478e0ef8ed923c3080c01e91df8a46063a8eec5ff1f3d476e01c818ea3b303e47bc51d78ad247562908408a3a7148c10251d18e461f34768460f8c1e17fc5b951cf89262c925c5c5411715473675d8db9049e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d842e58709231e2d8c3e885c9178e083492b44eb8bae12060cc8bda88f31a1c3448478833306641bd8425a5ee09d419cd0932051066606d80e104ea148c82f8199166a0f0c58a419984ea148c82f82b10576088c19c805709020aa423b846f08fa0664103905d000a21e42128f3d180e30046314199804a09d4291905f05620aec11180570d1a120423b846f0d0e11f40cc856b217a3d441cd852b03da10945df8f3d03761c0a212c3c3168e06ec1088a088673038c13a846f08fa0ce421291970add1096237847d162219f4201433984ea424c33d902883331a3434385a082bb09d4240846f076641dc1d8405780ae057496d819904ea0d042b7867d25c506660cc805702ba1d6210bd2e7042e2bd2113cf8b15f20d5460a419980ae06641aa8217868e2bc20ccc15d00ae4b9457a405781c606640ae82b10576015c02d821d0d12172410b8c150bb2309210bc2b10576087434485c9042e2d4c2ec8b5e842f1a242e483c3077e30f20ccc34109d5064e0c9819918320d0c618419986ae0d1460a419397e62fdc1a58bfa82bb05747f88bff02ba0d040c98baf00d2402c979419383264bd20aec3190d1a0aec240868b057a11dc158846f0d120adc0b0831123e6143c1b0842515963e1c284852b0a8a0ce4021806700c6017419a8ae3051a089c5708ae9161a2c24136821702ba29e453d81990b7218ac7f74339a3e60d840b0842515960d041ae835909d62ba4345868d063214242a2847708de120415e8f87161a2be457e827505620adc19c8ae3051a09b45848ae905760ac410f81bd115d13ae13a9064884b47cc1ae8361068214a429384ed0a1e0c4415882b704ce419c021806700d201745718ae915fa2c145858ae10a6217345848573042e13ac5868283084913ae0ae85e504da13ac39b8198a3e72f6c7f8c1610a4647ca457c2111409109634586890a92109213ac275179e05844578acb0a4e153434686891fe222bc0e48bda9fe317742eb85c318c52b2e346868b06322b2a13ad21515da22bc0e48bdb06aa012c0da8bcb04ea3fc489b85e10cb64bbc5f751958d161a2497c450d8a1a3eb432d9194a5f3152c3274fd38f4e3c047e952f788de11f4201504f8d161a248274fd38a1e0d847e952f58b9a4bce2eb8c069fe300a47f852f18bc230f2851c6890b91173634682bb05621a242a290a3043a1732977c6870d124b7c36b92ed89ca30c28f9c68d0d160c648f948af915e2f2a975c53f03ad46565eb92df17dd22be90a81d7242a2bb48ca8bcf06922eac15d82b10d12058429188af0aba14ec10f8be304222a062d98a80915f2eac34682bb0d160ac4344850925d6087c5f182110b6622ba975c6891fed4656346868b02c20c648ca8bdb0a4647ca8cad21523294ba61d18322884b109432c52e786aa4b961b08bf2a5c730b4608834916214b861368b80a5bf1a1c34484e30dad4b763198beaa5b74b6c57e8c1906922fea96dd2db15e20d4c5f952db868a0d7c57a46618cc22faa96bd2d7069a0d645f952d7982a0d1c5fb52d3a5a60d1c1a88bfaa5a730641ae8bf2a42b07345ed80d724294b462f885850d2148560e392150b962eac5838b4aa59b19845eb52158f4a07340da8bdb242a13a634686890bae13a45f152158d0e1a245e78bcb226e196c2f08bd317de139436b4759983a2ffc1a48b0083bb14e40db81dd0eb206527bfc1f51efd336e0fa8cdaa3cf0f742c58f12a26f143c1a38faca1db14ec2a381d2a03b095c0754f238cde3eaa5d1c49d163f40742054b138566479a55bc7af1ece3be24fcc2f109164b323f7c5b516651ece169858d1e251d9e3448ba28e970b64771473385c6126489b46e580b21d2a0a3c1470dca32f2381c1dd231e1c2439940df81be39c472683571cf11b96726835f1cf1051e0a38ccd069239820a3c34506a632ca06fc0df1cc20d0c74240df86520d2c3f740478ce2383c33a8e2d0cde390c06f8ca516261d94381802913f20c7c6f181470096011c70d8d8108561594791414780e206d40a3431f809206ec038414782523c8c6c040df93f219bc3388e431c1e146429e80df1c4a0374672839f063e1d743b287670dda051c55b87b31c36017437247b38bb239043d98de30fa20efc68d47b38a721eca55bc40f0f7e386c1df8ab181ae346a0a3c1b5039a41b46dc40df828e14f41bf856b13f219c470781b5039a36e458f81f301bd27e63388e0f0cea38b429e834113f12a5e7088a61868a38123f7ce59068a39c2397c0330fdd09a6193872f0331051e530814682e7384c701835f1931051e0a3851f0abe19c40b9826923e22ada134c1730ac2147c2af8671046e47c451541738ce2148c28f81731c1e38ec6dc858b0b1a09a20b9c6710cea19bc2af85230a3e051c0b98237152e390c71d8db90b1616341278ab114a63534236849d08060ee407680c1242905ce126850b1c1e38ec6dc858b0b1a00cc0b950038e363f726eec49d07713106620912e94c319c433a855f1c1e14f471689f9868a0d7c652900d1c35037e06f8ce4828f147c291855f0cde19d4338814713f22982532c4950805298635089fd14c208cc5324a61a0063774071815513fa1a84530929921da0f7c74250ed94e62aa4567816b07b636b2801c6a102aa11144f64ddd80de3272236c47b08da100a5d9c47309cd06e66508db30372) (ReplayFast.packedGroup 6 0x3b441fe83ff111622d43a58209114608bc4364a338c42135409684930cc61c6c31347b7a58e239a231c2d50926479c5a6858b08c64462389c621092616147a787cb0eea3a92381c70301e63f7438d87230f1e1f34264879b087217c48d14703863a1c0c3e5877523361322381c31d0e061e6a330c62109aa04b441984930d1e140427983e30b42399c2ee8e6506f6288c313c78f1d49135626a84e509b6198226ace5917ee2fd4515412d89aa1884419831911f61b8c1c28383144601b42a787130f6e04b226ac6211066135431386e385aa124c00f8015001a006c1f1911b11c5189e419844d0c42135418c85051cb239143138a331a3e0f0c72a90010dc6395a519cbf517ee007c18d90b107f236146a8812501ae32a2371c3191c8a23bc00f80150dc5189e18c8e4511de007c00a86271cae1b8e20d811d1b09189e27d85050d6e193a26ac4d509c63962310c8330c420f6422a88488b130b545a6432d812a162437086e302260cb4313841e8d33239424e8698945f12b4262412d945e03cc7ee812d02661c8c08584430f9a23bc3cd918b0be211a48d14a2f86320c7420484050be211a4332866b0c3e110c21688ee941301fc2b4462187b221ac1e6868f0a0213cc00f8015001a006c31085a111c628242c58e0a9457134c26e8ec491e7111c21f88f294530b5438d8eb1168a198a511c71b1d622d747ee4a09873e0e7461348af9dca3d3a435c31d092a21ac20288798be203cc605486b863a29923d2c68909723b123acc31d0e363ac47ee879b01e61c0e2f8840a89ab137c26a86608d330c6c8b983b30b0a19ee0498c268cc3303460884d11d89188618d831d093a100c5ec83b30be2161404986988bb70c641b283531c89174623d8bd88b9b038c06e8ae519e916e62bb857b0445155e27691ac8a633cac17f887885a70b4c2c6848b0d2d145633685250d363eaa275c1f3005a0e840b78f77231d13a628a853088f31e3c7534425a59a1984626433985aa3b3c7a74275837a2eaa0cbc13d02ad0576217865281a3410c62340578672015c034854d1fe203440368197079a3efc78a844d0719015e0ae83391fe203440cb80570bb62ffc5dc80290a2a0e7423c832282bb109419c8ff118aa17840cb40d181a209d47f88197079a05742ef84eb184109d613a80d1032e307421285db184110960cb83cd02ba13aa13ac197079a0574274827509d62c1213ac42500ba00e413a855689d3015c27485b917fe035c5ac80dd18022cb22dcc5db032d155e1bb808089d3065c2ed8b00832f0ce47f8819717b50ce60688bce832f065c2ee80d106722f3a23cc75f063d0ce602b82750d1a1a2c0b083191fe213a45ff8c5520ee149c5968acb0a1200bc5dc852b0a8a3164108833901c62c0219cc1bb009241d20cccfbf0b99065e346868702ba155c0688c151fe2177461a40d18b721a343448339187e06640ae84eb01a2177c62a40d1833205742758339032e09d415d82a90d1212040688093040e11e401c90c288f3176c23c44818d1a0aec15886890b8617242a3821c81a3065c13a87d1090217440e280d115d117460de8196890306f458e43398bb206640ae84eb0bbe318a0cbc199032e057434686870672487c60143398332065c2ef8bf6832f06640ae831300ae09d4346868b0d0e1a240b083390062120428a81970a4616e41ce8a23146a21b44358a37064614243ae852b0ab214ec29e8a330ba2161c63586210dc5065e19c80f308de11f456d84810a2a0ce4018819902ba0c4c02b82750d1a1a2c343868902c219ec61a839d146a21b44358a370646161c284875d0ba214ac2e58c590dc63e4c2a18bb918ba18b40cb467b8bba12060cc815d0d1a1a1c2408557a43e30e2240c33901e640a419c80f30332057402b827508de11f420585e10aae120433d8a2308b228ca33dc27500ae155c24083d10cf628a422b8a268cf7116422a8a3c8aaf11342258dbe8903015c13a86890902155c33d8a2508aa0f4451c467b8d12188c516845507a229022abca370c4628ba240c5290d1a1a1c2d0868918aa3fa471c43398332057402b827508de11f45b69093080616e419c839f144611541ec8a30867316e413a8b6d212611f423784030332057402b86870d12120419c839d1446116422a85db0dae317a286c5e118a90ce613a90930aae120421c833917be015c13a907715ba1434596455784ea319483b8b38890309d484983290cf6155c240870320ee146463245578a46015c13a847705621a2415b847d070241ac5168557086e0a1c5128a191a1e18cc5c6470380ae09d424090771f9a2c1233dc52300ae09d4346868b0d0e1a240b0839d144621b451b8459089a11542848a33145e14f431186d718dd16e60cc8bd28a1b3f4c2864531805e4ba2275c68d0d0e487a240c5230d1a1a1c2d08b30867303745904199833210e413a8339033210e497b4479838a2c121ddc6870d121b5a0ccc481077614c42758199079a015c13a80e317ae137c3448687251228b45158a27091612bc599828f0bba3c4a1ddc19917b613ac1dd868d0d1246445f143bb8a622f5c23c865b06fa13ac5e583bb21462f8a1ddc20d17562bb41dd81bf0b961e9489b453189d6066462f8c6d182214c42ee8c668a63143c02b82750d1a1a1c34490770a4e168485e8b3d073607b401783230eba)) (q (ReplayFast.packedGroup 6 0x42246588411088a0c6418e88cb11de08d4216888f09761b6c76983e8810f12ec043446386324b6c231832709b60d141a98aef065913a61ae8cb889b7118c193831925b6136c579832c89b7118c193831925b630dc196446386324b6c23184d5065b0c6c18e832c89ab0c6426a8cab196e0d0c65f44d5863213541a7835b1c8d135618c8e4f069239a2231c319186e2bea192c49722e500ae187802b0413082418c831b063a0c942e784e3099a13641a18c2b185a1212192c2090632118c26a8325079a139427483451855118e104831903260f342728463068a30b226ac31906360c7451580df065b136c268848484130c6418d831d09aa0f3410480df09ba134c0c983250909082627184cd09b230446068ec480570c3c18c820900560cb41b683571c050db618c8e10865b0c3c1a58a60864f176c18c87ac80570c3c1b6802b064e0d641a1832c8a333cd4836432d863238543ee8e1a864f0db4187802b068603d618c8e1280570db41968209061e0c6401580f51cd20d241a38cbf1cfe07340e58dad1be2035c2e681dd1a5503d6104830f068213cc18c80f501ba05bc8b183270692331c33e8f7b198a034c1e7c3c318ed0c9e04986630e461f347a7830f0682082427983191ce219f47bd85d31cdd05be1b08fca81eb0824196830f0a0213ec27983190a0a1a6407a87230f9a3d3c89d858507462ed46768349068e081463981cd19ed03d61048699065a124c28084fb09e614147ee8ac501e62ed459288b902ea0b7c76582b304b900ae0da84c90f1e1c6c75880f51fba198c3cd8f4f0056024c28c8585076a0c9c3b286ed02de36b48e788b502ea07dc445436d84120f3c72c83191c8a393c187834109e60db406e80d31952347c1aa8e510cfa3dec1e18e5486db08241e78e5906323914727830f068213ec279836d19520d543ac8e5086db0f3c104806d061e21ac729887106da1c7a438c209079e21ac729830f00da339c0fb832d09262c9443684c90f260db63b7836c90db140427d84f30a0a2ed462988b886db17741b6486b8d1e140427985850b423d3c1cd87cb0eea132434c43cf84120c3c347850109e60c6418d886b10da39241b38ca701ba0f3c7b885a0879f082418783b5079d21b64358319061e391c3ee8e4c90d70c3c1a7886b1966035c1df8d2490d70c3c1a6834f10d632b406b83bf1a4521ae1878e070fbb13cc1a084fb0eb319f42b343cf803e0054006801b079e0f54471432d861e0d0400a800d0102082418783190eb20cb43d6c6e3194e0d2c65446e386ae0d1465a432d868213ec2798319065a32fc6548cc7196a0d1c371432d868213ec27983190f5a0d0c1ac8cb7197a0cb465c47ad868213ec2798319196632ac653834d065a32b23acc209061e0d0427d84f306321eb43ac878f0bb613241ad834f06ce3934723832d1c91176e1af85da8eb30c3c38d8eb10eb2198c7a780930b0a0ed4037886c8f5b0c3c03788708eb30c3c1a084fb09e60c6451480f50bb6396472283551c9e1b8e8b1832d8cfa15b2104c30f0dc6038c1048871065a01bc006801f00360054471887106821a3c28084fb09e615ac2d0858b0aaa333a196c6e304120c3c347849d0eb21eb443883cd0a0213cc18d80e101b60ee42c285a30aaa178c11782370b5a229c7d188ca8413038c371830f06821a3c28084fb09e60c6c19688fb23a222e407087dd0be21e6c3e586f510d6239424e82090772374459f85a290d7140427d84f30a0a0e6c5628bb50b42314a3eec50109f613cc00f8015001a141400d87dd11c621ac3e586f51fba2b140798bb505be05d46308eca90d7140427d84f30a0a3d3c89d858518a62ed23eec31b063a127420583b901e616143dbc8af1fb91d7611f82df22510cb6371850109f613cc282875d1fba1c8c3e6879b1e9e17c42c2832d11721bfc3c48bb4865b3f7439187cd0f3617c416a813d003e0054006831d00360934084840b093a0cb23aec6e30eba184c07c88b88ebb03cc28084fb09e6007c00a800d0a0a0c7400d840b093a238c07c88b904c605d45da874ba54a2b12389c2d924251b8e187834107d21b8c3c78eb11e9e1614070870386363772371c3cd061e111426446618f1e1322313c49322323d3a310c6f30bc5173e27084e3099a13646218c451d8913a661784e5189d118e9768c50861f20cc187845510d50ff62d985e2879312741f183b2865b2d34471430f80622122104c31d1e2e21e41ff408786320c7444440318c42124c7528087006220cc3c7871b1d62198c7a780930b0a04b61f183b4810f04b4043878f01eb1c6c758866307463d3a043c62109263a92018c621092600c43db84c709520ff2018c7dd025a18844198493026a1a0c187878d0f1e1e44783877f0e363ac43788fdd0cc61e6c7a7803109d214641048a230eba1d844738439089a1c242f988e101ea12ac19680a30106021c1e383c908ce173c20b866887fb0c6418e84c9098e10e425584af11c22224476412d87fa04b431084d51066124c104878f1d4a1b8a1ffc49d23450ff6096862109aa20cc18c831d1cb239141fe84591c9e0e0c3388e57082223bc21684bb12063fdc2d98e5487fb04b431088330926189c104c459144504b63108e050c42135409688330d1e19843898a3301260f8c36f84630c421edc38188e70f1e12b47588a230f66) (ReplayFast.packedGroup 6 0x223c51148d989862c1246bc14d0a0213ec07088e09187243401588068987140427d84c30b852106257885c8987054418784c30d77212404386b911fe1b7a261c30f1092021c0a68319063a036c07086bb11e612ec261842c8d771a2407a850109e634cc7308d0118023a5c35d8afb11fe168235dc3191cf2007c00a84bb0d76047474c8d9b083621020a6c30f109213ec27983191fee021c504814c887b0b74365830c829b0c3c4248ff70d1203d41ec843d029a230c0a887f9005623743658c43093e3b120a6cff701ea0c3c42483d9087a021c46c8b450f1e1c6c27986890a020c145a987f9026e3b1457d88ff029a23542d086df11ee3a3a21ec30f1092021c07a88d909761ae446b843d1d092d4e187884901ea00ac75188dd168f03cc5114b4587b24b1a595c31b094a03041d94a09870a28241c14ae18946168a45dc4a515c1130e1878849010e0c6400f8015063a23cc217864b02350b061648b4c810f021c16084c30d8e22ec2614a3d85863be245dc4bf147a055a043c2c10a0213ec00f8015060218f404382250d7e04742e3915d117528f61748370917720b411b880c915f215c40f802b059e1f948f3883b063602dc25283b9076616141e68f12810f12b436380870636215c40f8b2b07b21ecc1678f130fca204c8f38585016a41c441d4825903208c441640878582209436384c3003e005451e811d089e021a412c2c1104a0c043cb84c2904b007c00a8225023a28f416084bf0986427c0ab44c387b212b442b848b098e1e6437b882511da20b2160c2fd0d9e2ce417e86cf02a212b418682d905ba0b041ec87eb0f66200a160c6cf05fa0c3416e850109e60b642d1800d0582007c0a88109095a0c6c18e848d11760f64202843909861e3c38d814501260ee459288ae9177123436782fd061a12b424e83d9115e45a459248af85ba22bc45d4b3d8d9e0bf459cc2d706192cd6367904a965b0b945724b2b8d8e2be258ec319163a458c1a38b2186aa32a258ec3191c8a05bc7354b15860a055a588c7730f252c3619583c496172c2c22384c496170b245b04b09a4c61e3a483c8010056241a459c8d90ff22c244594851895a1f94428881f1613111c58048b58386387a3f8c8b510fa2b143f84b0595f21f9232ac4bb0ca92c062618afd9dfa45fa57dc137094a3b1257cc02b10ad2bd611e921695e7123424487fa95e3308c1864aef87a60e448664ae980ae415a572c0b51db12b8e2a7866a95c302dc1d94add87a644e256dc0b716e92b2e25280b7029d2a5e05a8eca94570bc45154a7b863a48fa53cc2e9029d29961818eec94c302d45ba48ef85ae23ba520c2e304c128f611f830120a128de18e86191467127c2054a2b858647e48fe4a298636167c05c8ef694470c74481c49f080923fe3438137094e3b1247dcecd028523de72c83a319f923be11f82608b531fec401850109e6003400d80c30b521fac89d85910f96399c6818775073e1322476c2c91df1239e11f82f90505198601588e90a0213cc006801b018616a444a809f158a33ac681871b073a1982472c3d10f3d238e77e84c891c33b642e348cb8f1e28ba435c20908aa21aa45cc2f10e6922be16c82d710fa22d42c88b2a91473d5c26047e789723ff2193c1cd031d0c3e18783270fcd21b616692108fcf21b427d84f30632159c2b483e70fcd223e3cb8108910f221c1e183bd1a21221e6fa83bf1a250cb624c84b90d92139a187c30f0d120054196830f09723ff443684fb09e60c6436685670ad21f9e03f8384893704dc24d87a4861f03d441988a301ea21b44438319070a221c28084fb0b860c3c474890d07a616cc61e8c3b111d0c3e1878155114e15940a987f7046e1f9a453c4f309f62822451c0f5110e0c9427985010b46125c18d80b90765223e5158e90910f1404279888707ca1682443c015110e0cb67e2832c910f015c15d82a902aa0f9c10188c3046a221a436c31910da46cc1c44889802a3f12438c4b7085921b607a883290d7237401587f88fbb0f4c46a47ad8b161634445471f838606dc6fc436d896e10ba0a5c2fb1f1103d607a831906da0d2c0a58a9686db0db418c8e0286db03d41a2835702960db228bc5171efd03d607a814b0e3d1d6606b8d2a8e3f381c1a18e1c8d3307d40ca45db81ba33ba0a5c0e30295173618090ba89b7037410244d583e633fa0b9c0e11d95052e0b9814b0632384c1a48e0682e70c640a5835302e5118e940835306d20d7c724443b897612121ffc34506a232b2193c60b0b99052e1a084fb06320c9c0a5928509b633220a5c32702960c641a084fb068a0d7426d8cb8864f052c231850109e60c6419384d5068a10ec1ff85cd11ca168447f858b197513561ff834109aa118c1f445cd863a439a193c4f309f60d042ed8319250a33242b38501063a0ffc2018469093e168466585cd064d176e0a5850109e60c6418e83450bb60ffc201849f0b420c9c65d45db89e613ec1a0831902960d141ae8cb90ace0c7420184690b9b011c216414b89f60d046558319194e0d44656814b09b742240a3432791c2162c47b414b89b60d0427984fb19560c646538351195a15ac2b3832708c6140400f800d063a48cc1ff8409080616840a58caf01c20424638824d03ee111443644db89e613ec1a08cab0632329c1a88cad0ace051c2318327008e))) (q (q (ReplayFast.packedGroup 6 0x1b2c1698802863705544248151009e1fe422287eb002a0f3425787b30992200c3c9879105ba48cc37986f11002154418d858507f90c6e24f86a703f317c4335404f82a21fac00a83cd02aa212400f800d064212b43d988032466127c8c48801229a042496386cb22ee1e34403919d0ffd00ce81181c3036e376a00dc03105fa1b0c32a82fd0d7d005640987f70036127428084f300360c6c1d885a3098607e41a0839b00620c6406e80d3070e00540198e6f1caa34b4662822b00a200a403886fd0df63c042e58b1b162e36b43d18df4802b0c640fc838709f613cc00a800d036a06342b486bb240206c2019c04f0f4636b401983cf1b5a012c875807107861bf468f8f01163500ce18c8e45196a349c58d8033008a41ea027c3190b9e391465a8ded1a4e00a429a804f063e084483945cf8062221c1e780290b9d221e1e18d1e8b9f012c03885b7110e47fc37d41f99066006c0aa8849006213ec27980f50b9e05440fc8567010e19f444484a31ec2230a444c01b0b9e07e407a850109e60c6c1d885a305ba22220fcc1f91639222627d84f316e2159a2e7c01b01ba130e18d83b30b9e0ed20fcc15507be212200dc1551092006c33081f9172238820fcc4c30bba07e2261c01b09f613cc26192330acd07e601885d31d11006e2798319001a1fdc0fc8387003636b403f818c8037140427985a50fee222400d888903f21fdc01886cb1116229c74481f50b66225a453c5dd1117140427985a50fee3882444c1f90a0213cc2d287f70062130c442ce8d0bae3a1a0fcc50109e616943fb81f9098638820fcc7f7110a07e418c838515fe36b428084f30b4a1b4c00d41f98632229c1c2401b801a006c87a8e8f018623dc0fc8cfc910b054421c87f702aa2124264878f0e3620ec3f28ac510251fde0aa83d910911f7606982228f5b1bbc34b41f983f2222a3d2c34d06ce329a35dd2971b591ae66d281bb191519861e883d511a916a61e8883a89b3387c70283471c21135e16b904a893707d466e437d895e1aaa192c2f516650a9e471917e828b201c45e84ad160100c60a2884907b200c20a6c31b1175051601883cd1fee051424b832524fe1e920a2c14d08aa00c41eb87dd0063135c33080311fee0534006831b0036051424d82a709b2030c1f2902c854f126447082a71e050516330837d0062053421c88490b52204c264878f160a1c6c11a831b0fee1aec168848d11e605122d4c14d09ae1984018831b0b52129405b83b88b5343d4424843909921e3c758925489af19841be80311fee053435c85a909ae2124043849f0dbd1aee3fb8885158a23122d4c6891d8a2f742d4883b0b1e204a2d4c015063616a2330c0311fee1a242c285cf0d761ae433046bb8062140427985a30b4a053435d82e91606100456546bb8062140427985a30b0a3fdc35d88490046238235dc37d208119860118ec48b9f14042798ae10b49136634484b909b2140427985a306363b141dc84c317b90df60a88ff706fa1b2c58245a99f8a0ec2261c7ad112a163c474437d86fa3fdc344814d0b52130c24f927f229916a6018850109e6168c0a8814d0872173c24a849d0b5221222e7c5cf02aa21222e7c03106fa3fdc3448ec502a2053421c801506363f145ec85ce86fb3fdc25c88490d7211a40a88031029a10e41be85cf8a0213cc2d2914d0b510df62808ff709722124043814d0976117417e803109e60c6c1f18bd9087a168a06ac4bb08b900c60188151006203547fb82e5026e1a2428084fb0a0a171c18181df057e0df405a814f16ea080406d821d1db240740cd89f686fb0b9409b850109e6129425385a1146503567fb803109361aec172814d0a0213ec2e380d508d22b941728b2b0a0213cc2d08b03080205ce05a814e81ab140427d8ff70062171c59582e5026e1a24279831d11fe16845fe8ed88063173c0ab817305b2077c7fb830301aa173c42480870d12053421c85ad0a0213ec279831900620df41c385690cc202e4069821d039210f42d08b368cc3153c16c82070b0a132496485e286fb035c16c81df06f900c616c81df06062124043868909f613cc2b38031163a035c1bec0dd0cc20872018c43d006105ce28084fb0b8d03567fb86890b9e222428084fb11ba171c181884907c62bcc0a68b0505ce077c15f823b06f60df40b9821b01aa08040b48b4517121f9490b881e968b3f9c40641739fee1a2428084fb0b8e0c0c17381df057e13cc00a800d043a05cc82b8afb81c208020b9c1df003e14143988173049528ce0ef82bf09f613cc00f8015001a1414103820301aa087482b819b02ea092a46ec5cf11123fdc42480870d12053422e84bb1d8a12741f440318ff200c446e48f381263bda470c4990f49236636586388cc313ec2798015001a039c0728201038e415a2e7c5cf029916a633085a891af03cc447c09302811fc628084f30b4a46243f842e385c644d2261c31b063a0fe41fb8a32829b130c582814d01ea23640a6830f07d223840a680e32362153c1878849091a223c1e685ad1d4e1e3c3c9871b0de6178c2c28a0911ae23ca504c2d103ee0512479c30f109222145a38ea291c3053407184c3079a0c3c42480f50b5a1fe41f191b115e61fec2a78ea70f261bcc2f185850b1e1fac46bc2e711ad23661f18832911f140427d85c311b21b2c261801f001a) (ReplayFast.packedGroup 6 0x206600692589027003490c480d801a2fc2403c00d2351200e006904c900300345b9460f801a183a3ffc00d16851d9e00687668ff700345cb47eb801a2f12308c00d0c211ef60068b6e8f5b00345cc4089801a022213fc00d04fd14b6006852c8dab00348da452f801a14ba35dc00d168118d6006916e8a23003478d4509801a4492240c00d222510d6006843488ef00347cd4425801a3e4a193c00d1ed90ac60068f5e84d700342844021801a0082113c2d715e1067e01c832683274b845d5415d82ba10940c9819f01ae2bb41b38bd2833f036c0aec2270326067c13a815d0872153c5f7805705760aa415886870d120adc3398679050a097c0e8821d04d62eac5a584e3041e28445078a0d14062814503848b059e2ada135c2bb0562087402b854f03a20adc14282750daa11dc5d586870d122fac5a5826b041e28445078a0d0916175c888447780ae0adc154825f0d0e1a245098a1d143e286c16785dd042d10960cf81930a9e015c0e88193033e1fea10bc48b095e1eb20cfc1930a9e015c0cf81d92512085c4b3419f8326067c07185d725e1067e0cf8424842f064c10b80e31f7e4b5a212c68d0d123fd210bc1931f7e085a113cbef25be05720cfc19f044e1f442404227833e064c7df854f05760ac411180d72512036c1138966833f064c2a7805705760ac40ec8bbb001a1a2c3468163033e14243448ee683ab03a47ff415d83aa05740c987eb0d762f2c2128bcf0386144431a8fac884b1a2c23b868908fa196c3de84248fd73efc0ae41d58fd6064a0aec19302ba07545eb836915d907560c9854f00ae05740ea87fb84ea259a3f7c7cb0dea45fa3edc7db0dcb1bdc77c46bb80ae2e520aec2b1056e2fbc0c986bb0506015c2a781d104ea4bdc0ae86e50fd74b4c0cc87ea82bb11dc344847d0cda413c0ae46e58d1228b415882b70506286423b847d08624b7451246bb80ae153c0e8846f08fa1b94202419397b62fbc0c987ef0d751fe6576805703822e5235dcbef0d0e1a2c35d866125ed1aee00680570d1a1a2c15482b704be49ec33b86bb0a1215040e7856e8d7713f495046618cee46fa215c057172a2f9c1278b6c83272f6c15d82b10d76064c2a081cb17f2035c240822283272fbc3fd84e50d761fbc33082b705620a14215853d0ff2064c41747f9801a1a3434587f90a111fee5f786bb0fde198415b82b1050a19c41dd47f98a424bda330c47708fa1984843842d023d1aee5f786bb0fdf19f496f46bb97de11dc15882b708fa1fbc33886610d760a0c7df842e8fdf0ac415b82870fde1fde2a081cb1eb11fbe06b87ee8fe306dc5d547ef88ee11f421882b1056e0a0c5c082bb056208745f58b4b17ae2eac20a820f161d198633886608fd7175c625835d180d1f960e181b717711e8e02b87e50f462e923f2c1f503e62cc23d3c0dd04011e8e0fb8b188e4f16dc2d98a8a8e0716dc54046bb8d161a2429e864e8c6b18d43d346618d161a247be465587da112c20145cf801a0bfc0ef823f1d7e304c09d92b92342008492e91e88b530bf486c453585660a9412e40b39b7636b2057c00d015202ca052c00d015e0292282cc99193e0d3464d44f3801a149c8da443d801a14b407343cf80123ed2187c00d24be2dca104c209061e33d41ce8ce8861f0e841d18e4e84133a0467f839f1cb905361638ef8810f40d43c7403187b2132200fc2f107b216cc599400d801a20b4043814d0d1204dc0068031003e14144128237046a0c0c4068813016a0b940ef920d16ea48ea0a6c087001a055c187843d10d5021e006882d0412021c2258849001a10e42268157029a13243cc86f710ba0bc44fc830705860b141e7881e829b0f340a68660879f2dd408280b5146e225207acf67079d021e006830f02ae29ec0828849095a03d4416885d1066207c1788087058616a441d830709121c9a104c85d096a13cc29a884908aa08244194535801a20b442e843905e212d425f8157097a23fc42b850189160b2427dcb61098913ce006830f1092055c25e8a7b11fe041445744c385ee16f4888443d8062219447043fd89721af21e7c3d9098d021e1f1814c80370b1c8fe400d82a21f9457c87f7010e0554424801b1082131c3c68f070f9e00340188a2910ba20ec59488191f4603141e7401b8036021e00681551092122c246848902a21fec51488028037006c36581511609006e3fb81551092021c00d815109ae21421e7c5b321f50ec6246831a86430be483f431f895e2ca218ec447054d0c6e17b87ee86330bf421e414585f63bb206ac0b50401013e45190e0805703cc0a140158d963d8a006c155109200541e68151009e00ac246831b0f1a1e3c3e7871b001a45fc43e8797146e1b2c079889702860a3c886400d82aa2124027848d002a0f340a8802b24660c6c3c7871b093e13cc18c800d063a0b449578143012603cc2058a23146e10e40c880d5028a12bc18f83e30e0622cc34d80e303e632346e483491b810c7e015848d05a2050c0798a2308720a9c3f84145879a051206ac2dd002a055401886cb1e063d8c19080d4863700541e681551d4a2122015c48d0a0213cc2d1802b112a0c6c38d878f258e131c48384af010e243218dcac5255e23a40498702809f054400a83cd02aa212401887eb009e1fe407a831b100e021c400845d258e12ec3c78f631d62)) (q (ReplayFast.packedGroup 6 0x11f420541938032056c00082a90d0e1a2428184f5061a168c0c981dd24061a7c439887510de12bc2c6850d0f65064e28184f50d0e168c0ae81630016141c0b386610ce2159414282750f460b6c433886908562fac0ea819285b703743fc427582c6058442f87f1172907760b1816104ea1f945d0401980020aa40b3816104be000415488e0800305940b3800105ba0afc011858511e6002c00c801301ce030c2418fc524e900062fc800103ba224c16d87e909260b5c43d81610616126c448815b111a11cc23c449b85ae13d4283865b11c6187424d469f82c6058446e449b8616390a0eec5f903ba00060b2801302ce000415f41dd861617e40ee80dd02c207dc24d45f98bf20b5c932869f101117e6186816502ce0c2c15f816102c62b9c2fc41dd8046077476d41bd9b4e06f46e546799b6607cc67141dd85b60b5c0b1800b0026058433c81b50066206c35780e301ae02041bc801d001604240b187f302d61c2c6a08d051a7e07746a147f382c23e846d646af85ae19e434fc81b05b60b5c0b181610d720074005810902c605ac0db81c10e1631ea33cc5f910120b6c16b806d0fc2206c0aa867911fa01fc24688db01f22c9422290068cf3206c249862da35e3d3a2fcc16302c2073c40445758b3e0b9c943456d8026007408e44739d621c6c16791cc84db0bc442c415b82b6054c3f0821581f2206a0adc1530fc205540ad881b10520b34429886b1fba216438d86cd0f621d4c77c882082b7115c0ad41f183e208546aa835b1a9d08561a4834f1aa107c66408c7f0686320a0afc3e109cd056e3688499001600740ad84e708e6182c8b08f9c82b7182c36884990a0613d434f911d07ca1692042c8ff10361f8407c801d001623fc0848d4d047a007400588ff021209b432d816302ca059c0b08679057e0bac2b6815b026a03e41668b6b1a7a34fc3f988050ffa21ac00d845f0ea21d4c3e7829f0e361d0435786b1027e48c431682150aea07c4042851b0bf21eac0af4805861220a23f9c2eb0fe61ff418488d28ffb0b3490247f3891a124c48086d11215056e2b6815b100915b617e856c82b71d243fe844f0812113c1f68013003a19b4202846902b519e62158679205115b6366815684db002c00e813711fe04243f9881b003a004c2b6811b02c605845d48b9316fe2da4136824f17d22f943368bec8fe700742b6800b026e23fc08487f3232622c22b6c2af02c6004c00e81670ad923fe0b381610c26097a479c1370d0e0ba476d48e390f617dc449470b90f603e43f446d58ce215a22b6c283246a0a12296c7bd1e9913ce1e990fa867714fc7fc425783363d12059c139027600842139180809b238c17d82d7061a077c609804d01660ad495c91a104ba098404481750a5a42dc8028aeb02aa02e406980e1043a01940ff825707a628c212bc3d112d102ce05983d903be238c12b82fb05ae3b6c609804d01ba034c0708509043a01940ffcd731a8a049464d416d84461b5410e40b384ae013417d82d7061a02cc0b681ff189105b68c480b384ae0bec4718ebd05ae3b6c60981df061a0cec754870b030600f404484f302da417c33e80dd01c2142405983848a0b0f4c31344f383be0cec754818304ae238c17d8c13007a02243b382d71db60c3427981550dae0374070850901664a4a279c25701a60bec0ef88e31d7e3af412b833b0e16055410e90a500b601a407089d112da4a7c282433b84ae02e4026825703fe098c29282fb0b42034c2dc425791c63afc17d8ebd03be0b5c76582010302095c41280cb2149095e16b81df05f62e1c12b80cd09e5095e7d18061028905b67ed87c3028901360ef88e305ae0bec0268bd125720afa059c06300d20872026c2fb03be02cc75482d711c6095c15f852d200a05d412d847108fe4a1c2e781830076304c04480d302aa038410e8547081a100c0b6844d089e15b4026416d881a05b422e8fdb070d05b617d82d7061a116433e804d8676259c847804c81670384471858500463afc0ff82fb03be23cc276851f01a60874059816d1eb210341c488f712ce23ee23192610dc61cee1ff8ca682db23cc28f816c8167077c17d82d711e61674069821d0a3e13b428588e30b0a008c75f830d03fe07b4126820d016605b606e8b3e8167138c1828f59081a0e1c47b82390e763cec0b680b31b7e36b247bd1a51b62071464548f385f6238c2c2802303be0b5c5c3803b182602242bb842501a6052a474c26b106614ec1c148e385ae0adc02b825f05f6238618686870d12055430986d691bb0744019885e91ab190492148c5892a3c3422a847b0809071e0e38f58918715141f38f30917b079c84048bb887e1312459c2b10d8122be323864304d51ea621f87a8914f0bc4390d10b0e42006a44bc2e9094e040c8b344f383be13ca44ac1df1e3213ce10e8ed909e60802445c2c711f6006a444c71b1d623aea443c0f3200521f658883a48d7b12ec35e486b85e2219616184932409217638d8eb11fba3b0c34a41fd8972126436082b10d8507ee0fd81fd057d215e25c85c890a306ec7e140a383ee028a424c6191e15210685c83b48c130b9c91286091e06165413542b18a863c0c2bb82b08f6318f43d8483b80c63cca419c5770a8a09aa417c4b7201d022e2bc808b073100360068b84905b003493b4825801a30ca40fc00d174d) (q (ReplayFast.packedGroup 6 0x20e42c58504827f45dc85a80f30d3646f409f4869852209c2422c8450be22d4423685850cf63dc2433c1551055218e2f886970b0a2d4242fc6191d651df68cc85b30ef9216603f920882bf125c0af46278b16189a39cc683062e0c5439c911f0fb2174c358485389721b34273471f85ae3e5a0dec71f03792146303826a909b08fc520484985aa3c4a422c49d18161e6c07987cb1ee6407a41ec59304d520de24f816682c70bf416e84a302c5104620a84111ae120ce0f28090905f00fc8ef46218c421f22416c6cd07f920a66b88d7f082235d23fcc53d0ce2159a000c0010ff1196600086588fc300043f041638002058a0b2c00102c9059e0008166832700040c941fd800207f2296c0010a5920860008832903700044574815800223a2158c0010561182600086088017000400545cf8002173a052c001014902be00080ae861f00041874813800220b22f4c0010bd1203e0008812901b000440648078002201a401c0011005200600088008c1f000430747ff80021ffa308c0010c211ef600087bc84ff000413f46bb80021aea31ac0010c69144600085108a13000428444818002120221ac00108690c9e000832684d700041354021800200820d6c303060206b2016c083005920261f6844b086105e60bc8b368ff3201c3fc4805807e10223fcc4a10a22416a3fac4a30d4d1fce311910b08862e7a3f8c18110491fb60eb803903a11fae6fd869b1bf909f613e8277057d19fe309867e8fd317c460247e785d24a5226fc4df06f63da23f0c1390a124ae23efc43f0f630f64153472189261c0657e8ea68dc7162c61346c3916a36b235cc2ff0d161a2478c868d03be087477384248cb30bfc0ef821d034e1a1c17386590a1204e48f2465985ce1a1c17f81df25723d2444a4655897618ec36383030d8119466a38125193907ee02b81fa8c9f127c42443ff86a60ffa317c35f0dc505be1ac816e8c3b0aac589449b892a126a2e2c04910a115d6225882e8adb0b648dd451985f23d12286c4950ca9075601d81d48a0f128c96045038a423c8a13ac2ad04e913f636687b081170eb4045419f8a46067a27ac59716c90ede15592908577090c83742a98a3e1c0213ac2bb0fd507f625d8f53117a22ba0c9c4bb115e1b020b3c4bb02cb0b7417e81638d9622cc00a41618d8e0dc20adc2fd0d9e089200ec48b12e1006636f8f6e80270fc4202400b8d9207f2000c0010a0613f40b1816502ce05841db800b05b24a1c100858500460064009846f0b8a0be4184801d01a602160c98d37041e380200ec2d9250e1614011801902ca058410084fd0a0e22b444c80d501ba0214932865104e900660b281670d120bf415f401385b20aa2005c00100264a1c17382e5003205841028093250e0b943fa82e7119e198c39187cd02ca3aa440d84930eb623343cd85f116ee1e3c0ad88c90fea002c00e81090f52231c227840880270edc000816502c2161441484f505420bac1008093002615d406a823111420a0c3f644f58b0a008c0b28167002611be343922280270aa416f881b046205840b280d500261f8445588a51e9e1f2c37a846e876f13d4000816302ca058441482d9076e052a27ac00102ca058406a87e102ca059c0b084f50d0e0b9c2ba9287040220dc2c280930922008c956902089eb05840b280d50026214c4228b77092611e2259c303057d0ede069820081ab0b9406a42a98a0613d40b2816104020edc943402d805a1462141c491204109b635c81b70382323a10ac2c70922050a00ccb150027004c3f08853003208540b1816702c212cc136828305420a14325885885070584141823510fd0a0e16382ed1df20a0c34f42158a1a0aa200cc50d002613d4005801d0a0e085442980190fc11436009815b11fe0a8416f850d060a1b342b6450d860a08942b642a9802613d4005801d0a0e085630e81091d65006616f826c80271f8442980130552124c16382150f9a006434a42158e4608547ee42a982ca0584154866301263b2428642a98e461f347a7858502ca0584754850c8027004c25c86cd08ae0aa4361850309fa058c0b28495183e139a154c30305420c1422b86cd097205940b08ffd01c20804154462b8d9a1f9a2b6c16302ca0aa4905821e850717c43a9888704c509b60b3816102b3097c43c825c802705640ad84fd02c6004c00e850702ce09b432c88ff0542047414144b385e20b1c249856c84db12cc3f082c7107a09b442c83070ea21f3c43088208adb1a7c87c888a8967058c2b641598fc20b1c0ac87e910b20bc432787df120a23c4259886b00360ce434f87510a261f3c358912f0ae618bc3158b788adb15b4144464f90b20bc4327872111e9193e42c82f10a0e13f432782c702c6059c0b08493114e1a7c44585f10bee03cc45b8265054248f23f4c7e110b20bc400d87510f9e1fa488590e9117d1fa6478886111811f9677d92bc8e171c6c8bf46af8916316a34fceb7060d17e6223916c80030004286c235101d126e25b844b09cd0006000882889071dd45174473895e1ac2237d17f0fd90b6e2538a7885530aa443b823511350aa61158231110509d60b181611152218c3128de1036e36da0eecdb503ea38da000c00105f62054115880e8327084c1088d14803321342fb881a8003000400c819302a20074005810909ea141c343861d08de) (ReplayFast.packedGroup 6 0x4bac46ec1d711ba073a3ddc4bb0f763c3c92644ef89de063a507d1e1040d281e29289f6940b38cc65281bf1bc5280e0ef82d922123bd24fcc4ed1a1911fe23f83f4910b2214396c5d30bba3a2209cc1390e5927de8648204936f05d45e18eca92a3356465f81251b2124364b9831b12bd242e1038527040111f643788b687eb11f41fa82be9213122c2448a82920f08f407c8252920b0da41ae8ca892031c54813425ba166096c78b48ff87da113c78448fd897616542cd876710363d4a2a4c5490a7a0e2a35ec81b0d7923e607f8f1691cb1ad447248f58c3642ca479c3ed085a019c7de48f185e20bb44df48eb916e2df2474c4a31025239627a881a878f12b41c883d1078d238e40081fc91c342d443c90f691bf12ec363908c91bb148c2b348ad915a02b401048db83c6081a259c68903be12ca469cfbf1be1234664d81bb1bad233e25684f2919b1b14237854703be171a464c767011115f62be921c918f26844e5875b1391230608c8117004122fe2d984f2916f16742cb826a915b22b401048b580ae3dd2459d16302de2c8472245598ab2157c13548b19c5a36040948ca4915f41a420148ad88ee4062455c24508dd22a695f89aa914b1b7458148a1a22a45442d4489b86660e1244cc201040a147c863489582ea3b2c102869b1785224e0928d4c9123111c4f2488d826e20345e881e108dd222e1f084550709221e173837084ff09fc9624883848a0082440c77909e505361f8814c90fb1234244895090e7166c2ca826a8bd709e42f590f08f0f13c480b46eb8dd61e1a3d5c48b098e3bec89d47858e363aba2fdc3e108aa2d42289c5130bf61eac3c2486f8d163d22431d19913d102f617889e8800702f400146e1817a1b823c3c0bd0f0d1e7605e879c8f0b02f43c246eb817a1baa42dc2ef132921560cd873101ae075a427c5510cd1085673f8e810a3e085241fc4e1199916ee27284e11cc114de2dd86ab0a6e0f12415cefb258d208e16791e6903b0bb44db481790c61a52405c23f113d201619092a30a31002e173800a82b30b7c0ba823f02b109de0ef920d0e6216b406284f2841718e41058ed2824309dc07781208fb716f487746ef8dde1d6a090c06502411cce21c8844874f0f643d943178c1a1b4c94c43158312434c402431185921f6c871429389261c643e08a091e9d053607e8f16827f2c2457b40bd8e660534439814d0e66213c43e885b097618ec43e885b027e1ccc24680bd0b5a16dc7a98816829b0a4c0a6883e852704fc188882b0e6612342558292829b04fc399848d145e04fc188882b058e21f442d8733091a1e3c3cc871b0dee053441183010c962c941838237103a0e9c12b880a8623220c188873310e6111c43743118e6604fc2468317062a0c4442a8683026a12b48244311827e1ccc2468135062e0c544408883062205942549048910721f442d488190fa1ccc9198881088e2422440c49f0e66059c439487f8c960c82188c3110d96303a43ec733027e123418b831522f611e243ac6132169219e30988ee908f091c400483985ba1b2c35143f387e62f0214ac3ed230504fe09f8295108d05ce17281728fc7078c0f090ce862720e43a8429586261f8a05ec3d9052902ae05580bd0041217e35a82b08a0b148428f87e68627219c18988750a0a215417481610c163d942c28445087e237c47c90b511d612b443e450590ea219c42f850490fb0c4418a848907ba21f457b485fa466217a43dc3e310ef11b41d9450582a2141446848758626213e223884e90e710fc41f486790ce122c3418313062e0c541ec8447087e216c427883f2106056c40e882b095a131c3c6879908ce1bdc14c92be852b3a9c3bc829490df056c427486782a2217e282882a90731f3c8cc4811858621ba189c13f0626211a3aac1050c9d0c4e189848910721f8c3aa885502a22042418c7e707560392408c82b05d202dc1188235102e2044404c59f1db10c4e3f18151062620aa3f2c7570eea00c23bec4ad11c91d56399848b02a220ac16484ad0ea90c4e2568292852b0c4c18a84ad07890a4e18b8315098a1d543c682950526119a282c3d90a091dde24587e50eb51dbe2cf90608eab0c5c18a84fb05320a6c8244165893e0592399c847027f04fc43342159f32159a09fc215027e20c210ac31107ae1ccc3aa84e51c9e112410a4755842a0f5c399844906223982399c4e109c61cca39cc4b710111cce1888e58842b085442746278c323b4a10ac457042a12544298626842b0f9410a462790b604fc41883d70a0b12d418983150ef9085610a8838890312443fe43a785de205a1b5c5f10fcd085610a81530fc5085609f83a706d6124409f83110626120442a885b10620bc43fe881d0e66213c2a88449042a006a1b5c36b027e0e9e1ed883086d70dac1818231102d0dae240849106220c5442a800b06d60b9c2828777074e027c4084505858e1bdc3918ac51df22202240c311062a189a1b5c481046a204210ac7550ede0daa09fc50507ce219c18281530fc6216c16382f10e72213c453801b107e1d4c38d849509361b6409f8839092208543fe80f310be207239cc8670a0a216c0a987e3058e11541f3873910aa126436884e7095221be2d990ee8e73219c282885b05e2054c3f18135092612d439c450587ce054c22a87e3065a21541888315108a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb40a081e9042a12fc36b84c90f221c5417e8b2114f6042c916893e842b006c0ae84bf02821b5c0f482a90d6a08541f68b2114f6046408b8a7705b2142451284ed09ee151c2d09013040d0aa635a83ed05fa12ec16b8b210afd07a60f484bf02821b5c00d82fd09761b1410a83e90b0610a43238a2f05523c9449dc0d7165216061098d168553284c0088005142107a625f81410dae006c17e84bb0d8a08541f485830852191c51782d701e20aa403980d700f2281c01085a703d2206c0be8f2d0a9e24ea10ac01b07da13243c78eb1097e050436b82fd0976057432e82d71642085435a857f94f610b4080893f00e603747dc8f1d1e3e039c00b8b1d04c20afc1fb858103d5040616b82fd0202046453c823f0346171c2bf9037027649c40734215803612fc0a086d705fa13243c78eb10cba0b5c1f484bb145e1b143238215085203c459882a9927a0aa2598c07301ba281c2d38c2919f50aa650980e525522cfc15487f89643287c03990d5201616a2540c2cf1229281e0ba850918a6281c4db421589763a0c2e985d704290a9e4d682a7124929de1158977054e244249dc4c90f261bcc38185e304263462381c58b0b1e261a32ec48912760a9c2c48a768b0712ec51786c51d062cc4108865d1be1050600d9233168a2c84244814107ba2a042c182f71666111438141858a1221cc103820503c611dc0c2826a9687249c15389ae8c9f041c01041b3836610b20a0cb45164212fc1ec83e9028217242d98e2282832d1459084bf07d2006c0a883d90b92050474885b7133905061ec899d0912249c5a1809309921e3c38d82a7028203cc32789ae969726245628926809f0c6c4cc8913009e0c744c684d713152d1e24484af063625d409f8912968b0f7400d923316422d1c2238b44968f2664244831b13e52d1659585c9089a38a25a1c48904560c6c4938989054e26bc44a8b41845e243259bc4ad15ed2cc674182131a552cae2db85b313392ca66fa820f1a592c8641b801a8d431b2c4398be10d41241e16282c914d521ee24e887a8e5b177c39648b5859a241a12cc25911692c7616f912c963712b41d3471f85f21c7a444c1df0e61095e17f8256902b0b54444469f858e1a7a157c577102902ce15780b28b9f0b7c2e74b1985de264a589c2ef13312c2e17782f1133924262458b0a844b111c27d40fb888e444200dc3d901f60894589801b12112c562c58464921324244ce92cf1335006e589822501f6264c4ce848905e212bc26387990dee4afc4c5801b0eaa244a00dc01b13392c4e4c7822584620892582c9f3160a27d2112c2250912270a112c0fb22ca131c3c687cf188e273207dc0fb044a22361188992844b03ec589822513360b24175c4ad23cd089611282eb13310896363822505420582175c4bb088e4b1c11a82370f1a1e444ba895f0e2a2234175829905360bb44c68c570c9616b41738f0709120404256839113160f1423382a706520fac4898437094e02d40858eb9029d223611a897505ce4b1c3cc86f70f221bc411b895f088e12ec58092bf058e262c4898175094e02d41b580d5029e0ab40f1888d0d8a01cc87685c6962708c407d4b11930e2c144c24b0f83c2078c1cc4abd93962724963878f1d62162458788c681f703ec411cabd095a270c41189ca961f298448c4823898e1e3c75887710b1616244118b2712322684541c09316e903ee07d898e86d7187c32386430cce21cc1b540fb81f62336115897a81f7270c25d80fb18ae16b4180864b11be0b9c2568489098e1e343c88f070e2a233425380b5029e03cc50dc4ad13920e4422383c5025e0ca40859178919b12b4263878f0e36233450bc919164a2682466c2e7020208bc4b2410182ea3d140d18a8281f7270c2568489098e1e3478385b7142e03142568489098e1e344d88f07072216dc1e2832905ce12ec82084a7016a053c07d89c90c761b1c8078401160503ee05a82e7094e053c07984ad0912131c3c68f07072216dc1e28329142e1e4438a8747088e04bc099810b00da02d417984bf045e083c072896507d203ec4d0823d04de187c226843281f702d417384a7029e04dc25d810101f62f446298ecb0b2a166c15684771036233450d4b0985be1e12582c2c91603111c9294af9858a3be2579c4c905aa48a43c74af1888e013e257804e83d30e5c0f4403d832200fc01e82da87eb0fd421d4aed889a3ef2575c5b306491e16758878495cb14fc2164ae185aa479a55bcde303763292545d2b71b591e16882878489df0b6425d88a118ae192c2a38bf9035e2a0c2e38321000a13ba541c5710b8d236e135887311b5224e4498d80950311142238a7e942f12b487d492f8aee3cda132c52504c922b650b917f125d15c60f18bd4817f077c05f81df0ae206744008249115929ee25d86b5086d1a7634e8595219d29e6325851888771a2421d437d8c3e16b41be490387da240a520c51f23a5108e2348422946f3f9c5cd838a94670e5c0484a259faa2892517c4bb18ad28b68a782a71261284608481fe927b28448bc865d03ae14f446e493b927624f2514c1e10121289646d85c69447266c4c5914f133124fe25d8b8303ae3e6446e493b927e1d6c49d41b3836610ba508cf0f142128761ba8a1c943f3efc5084a1d86ee4a3a50dc33300d52866103890b0b41284e79088dc9423) (ReplayFast.packedGroup 6 0x1c543b887410f1a3c1c385801b14ee22b411a823707ba12244c2895d256212b41c8801f03f20ea41d289890126192c51782db04ae16b40798977119e0f1409982c3257e01441a48f8f052e094253bc1fb145b08d44c34a1385e227ca441d1ed12ed16964c28909130d07ee17f813705ca077c05a80d51db21e7c44181fa82071e3c758870b026e005400d81030b4a272c25383ed1423113c30584028b4b44ec5a6897b059e18444d0410380360054385878f1d621dc43c687cf140e22b44bd858f164e08cc049896505b6040c12b861f0c963b7c4e6410381e625944e484470f221c5425f813300da040a282c6e10df5040e0cd82ff0206284492081d30a0a3bfc2d281e7043d284687a87e70dba180c30a8801145d281e1ee848913962af489d897a927f040c07e88fd8196033401041f98b0a17740fc87e691a303340ce8220919322b43f748bf833601fc8f748ad85fe04dc0ef865908de220e05d80cb019a220a3f7c2e503be02d405d80d51db2242c88385a10aee48323cfc2ff026e0b940ef80b5165a21bc485816c8e17005482044ef85920b1c4924179860612ec8aa85bf03261b0432185c10d0e077c173837d10e605e48d3437d85ce0c0c0ef8c1306fa11c401192b90b0a02c475486a70112060c302880086fb0c0c0ef88fd20c63aa4058818311910406080913b25610a9e4e5879f12f500560a8801502b613bc00d82a7246627d2153c2a7095e48cc4408af7009a1e3c38589ac854f48cc492401589de006c00a8923124a0a9c41b8926854f111c1ee8489095e2bc426089170f1a1f3c78382a70cb22444119890f03361cc4110837d20250a9e06288be802b1fbc00a82a7115a0f74963878f0e360c645a548ad895a22b2153c9f1130e0f744688ac4802b1fbc153893f088e0f7496387910de200540268b42927f20dc4f942a782020f7402682a691a31c6c3c792c68fdf122425787ef11a222b4223916d027e25e2468c4af09122344223916d141601344cf48d1891226ec1ee8aea8d5712244de86ab13e11fbe2578489030a22044568447098a1e343c787910f9e1c6c3788ac50fde234412b893d8c3e3b7a468c23f088e25742a9866b0be2127c83e48ad827e2612440c13f130d061617d848905b2077c02688ad0cb2031406687e108de21bc11d82450a12061410081a902d205142d688d1088e220426248d1a42e26aa456c9ad141627c2350c0c50b5a233a00ac2fb09761b2c00a86c10b82187c32186a08fdf2c9456289768f77267c87089aa89df1eec00d815b0fde249c25783dd23ce1ecc277804d12211fbe0ad868f0e961fbc4c484af07ba1c0c42447ef82b61a3c0268ae1095e15fc3f789ae8f77006c3dd8447115a23443be891091a3111c1ee8af2915b0b64451878f1d623b8c8a7804d12291eee3dd89230e962612451c44707ba13223ddc4ad05b22bdc3c78ee312451aae1ee8af0890f12bc45186aa85d701e40e94141a466255a027c61b0811006e02789930282013c00d82eb090e27840b3925a85d70504027801b05d6056c4f042eb8036013c1758141009e006c4ef883713c10bae4ee8ea716361e3c4bf8eb1229e2694117896902ea2ddc1754141809e264c3dd804f00361de424581408f77013c4c98c470fb21dd41ec84c9088e27723bcc2f70b7a16d61ec8b3281f716d407d4547941624721eac2d702a208fc44f891c85d7054448e4141a466277a08bc5bd07aa2cca027c3dd009d040622389f0809f006c0a8804f0282266c48982d505d5013e00d81510036013c0ad814109123a94244878f1d620c6c154404f803605440a0804f088e27c4491858b095a2122027c101022e050400d84ad009e0bf41f6844d0f7613243c68f070b6e13cc1078dd8809f12fc36b804e8203050400d8547097628bc32585ad0ef20544080477988720fb42168329095a0e4457b87790789040600d814109921e3c75888a1145e192c080832091430a9c2778b4c8a8f122425f86d702a2013c18d88a0820304042a348a1888e27ca08bc1170b06006c0a0811709921e3c758899b0b1205444894583888a264208bc01b022e056c24485830636197622289d68b07006c08b814109921e3c2c181511d62056c154458389120c6a2c0c89f124d15fe4fa9207135d13be16a8a80822f046400d84ef022e0bf40a88141061a13243c78eb105ae0b6453b865c89df045c00d814102a2013e264878f1d62122402782a9924e16244fa41e980ca046a091cb471695045e08b8119888e11144e941178036054409181e90282006c15484bf0dae0fb408b88a10ade132408c8a8b11a200e4145808100ba29ea08cc78f1d62085208bc4bf0dae1ad4264878f1d620bf42a3865d022e13bc53b411789921e3c758828920260a1408c8117054629dc10a8509040223448ed82068a8f0bf453c907f0a8e2fe2154c4bf07d108564b88589121d048e10a84bf02821b5c00d81e9145e22842b784c90f1e3ac438d812305523f9c1f480d70b02388a154c8ad145a2582091c215097e050436b801b05fa12ec36286470c8607a451788a10ade0b5c1f48583024610a449d80f102ba0aa42bf80d3257224f41598b0f001a0fe4842493da572080412c81fe8aff039403585088553169c44241878c36041c0c34215897e07a42b7895f042a0fa470f42158aaa154c53f41e98036)) (q (ReplayFast.packedGroup 6 0x1224255843f098a1e3c758810fa40e272a063c0b5091212ac21f84c50f221bc438a878f0ee21e3478387ab05b603cc09781331392263c4138113021e0f7425583910b6e08bc27983c5018e106c19586670be21f9c2c28b27004a141484547ab895610fc262878f1d62231a1e8c0bd0006122411683d10f0312ac21f84c50f1e1c6c50b43d187a21224255843f098a1e3c16c8eb111421df6365904a845b08b459b475591462792306c2d9166908b63c7871b134e45fc48f413f92962c9454d41238942102a05ec1230c1a04fc2448003017a08b44f484ab087e13143cc86f713122be44df46a9887e13ea116ca6111e2122411684ab087e13ec16189ae845b08b455240bd800604fc3068123017a15fe11a8988845b4a9c35440bd817a1c2c0fd899d045a25ca05ec0bd091212ac21f84c50f1e3ac43aa88ad0afd1d5605e8489095610fc26287990dee26bc387cb0b257d02f605a92a7017a1aa45ba8aa48e1702d40ba8ecb0a6a078440680730342448a354c5cf257d10d638d84348cab0b7c05a898d12c605d479f4611887e130a306c13f0912007a2e7c7570eea2bda2dec60d1099130630f825688ff18cc3c0437d864214641e780651f4e432a09fc123027e0c6e0a889cc862f3f043c6413f827e000c257848907ba271421f84c10f1a1e3c3e78f070b790aa60d38073039d04fe0a88123897e04fc0918156830b05d44db88d704c5048e001892709124a9c4f4843f098a1e3c38d8123030a0aa40268b4a85531e3c38d8b25135d061608f8489254e27a421f84c50f1e3ac438d899d07ba2d0c5a582a9030a0c5c0ba8b40830b26fc08a865313e618a46bf412389124a9c4f4843f098a1e3c38d8b25158a3ac4091820d0b1211fc5a592010309048e24492a713d210fc262878f0e360f7409189e9133a12241ee92a7087e13143c78eb116860aa411f822f121a1864591413f800612fc0ab813f091212bc21f84c50f1e1e3478387cf07ba16f209fc91f095e122418d8af7027e1e3c4c0871b009a0df218dc48907ba0c6c4ca45bd8d0a0e442d98edf221a0f1420b82990dd111fe5568a95009a29d21fac58913790df659289a685c701d407242bda466055a0a0c9e71612269a080c5bd1331006e30882bd0b9d000e001870b0f56006c1718101028219545d685bf0135050600d82e30e16000c0a088ad06fa0b0c00182e30202420c4d2437d90460c1c3a887cf13c2471c4da414183be02d417282070b0a1df44118b2f13bd040638582e30282000c00d84bf0e1e04044ee844706fa0fd416282c30eaa291a1fac82307a90df617484a70d0e04dc0ef80b506d6081c16d85950d5212ec181817906fa0fd440d813908fe0e647a9800f023629ec576900a8d5302d416d86dd114a17e62008e2c8203000c385870f0282006c25f85f913c2040411a86a890470bb44da45f993be122c2fc470f8e160b8c001801b0e1e1eee45687ab846a25fa387c70b05c6000c3d5890707b2000c0a0870b097e1b7c7b7870f13c11eae00d877d826e0f1c02b8ebf0fdd1c3e1788b0113b91c2e0a0800313851b8609c81088d832c9454c46a994d229ac52884ad05da24221eac3d916010b8e0a0904082cb1b4c1714141800605940ad89e102a205940a0800307b23a9c2d9878f064a1c6c4da86ab24020f52147cefb05a505960a883d9051e006c00189e1123a277496384bb095a1e3c2a382d70d5205944ef46a99d621e24771897e863b25fc16886c0851f0f640018151095e0a3c48e8547091a135c2fc428f8d5212fc36b831d123a2774963848d0b661e3c2fc8b330e360a3c360c14301e6186447745f993ba17e44da46ab923a2c944d2431d93ba247418e89a487ab1e3c1ea89de8a8f26942a389dc8d43471c527417b82f607622d0c71b08f110d63c78b36820712bc178822482031b7c91c85bf0136055a04ec19b0e6208840f390130c9a170a04cc985130e1d6c4bb401585fe3e5a001cb370006040c385801b0f321bdc00a8099175a19541ee85bf013612b4080409b85ca02d476c836b0b4102663cc86f70f1a1f3c47892bf210646644d740158f321bdc3c78eb10f1a1f3c00181030e16005400d8099013a026c0e38755147a3be41628976838f08d44bc409b85d2129c18184bb0d1204dc0ef80b51db20df425981790b2a0f1c1b583f508fe0b6c34d881b073240747a9800f019613e478e821d038e11b453d809b01c9027618184bb097e1b7c91c86c10c8610d404e836b85ca077c05a890a81330f74478836b257e02621b5c75506d50f1e0ef80d486d723c42448b05162a1aaa080c10111da49e477c410192f21eac4de409d82020f4404e82ed1df20b14588409d92f21df44de40998f7626ba001cb370006040c00a89b100361e343e783dd013219544114099a38e2732001c01b002a1c2c081800311462722001c9b10f1e3ac450383dd13921e343e790e1139a1e4437887150ee23c1c2238827091208341c8836b12f6163c11983a5164e024c04c809d05b603cc09781330222043437080030df61c3c03880c906920f1a1b5c4bb1392111c05a836b05b63d4c07985ad1435040e59b870b0912006c3c6878f0f323c1c75886f702062c5411b88cf0c821a8445688df046a25744c4825711051a86320897111aa1a848ad48cf82061e6437b878f1d62122458a87910de2) (ReplayFast.packedGroup 6 0x4e4087829b062e04e409b80870d12026400189d91386277c92d81f90f1e3ac4169823112fe3afc4c943178272026400183170536276421f89a513861f9495f87bb16310c5e92d8003013204e44ec815103f21e3c75889df05a6270c4bf82310fde264a14dc15102730a6c25f813902ae021c36584d68273026448e848d0132000c09c848d0e022a7a14dd04112ae000c04c89d90532247411f82d703f21e3c04c889f13bd0a664ab80030132276409cc1f90f1e1c6c355408781322784043809900060c5a081c43f095e0bd4319829908c21cd2043c3190536021c04c89c3021e02644d284af1021021e1d2810305360c6404c81390b7a03cc18f891d03f2021c4e14139863e24744e1886d1349040e14d83190132000c25f86dd0f2e040c246894912aa28ac4a0410383f2040c77e8138874b0a6c04c8003157221f400f431d893e186483e429b8132000c14d831793b2026421f84af062e118414c89b4862f07e418b89b48537054418c809905360c7418fc48d12390c7648e81f90f1a1e3c3e7871b063e1aac4c9804d06390c6692d809906320a6c21f81f913be1e3c758815113860bc423285d322210c664ab8099053624740fc89df0f1a1e3c3e7871b1d6221843558789136a25fc16f880a8537026400189d88533218408a847e8207040c21f81f911721e6431186f723da2a8a081ca9f159a0b0c081422d888e1bba10ac1e5004104e63608948822703e484a40c785b2412a05ec1151361026600180bd018e085404c8139091208b40fc878f1d620fac0898a2c845b122459b878f1d622c541f589e68273085404c80c7017a000c1fa822d016a0b9409b8489053212ac21f84c50f1e3ac4118829b0966026c1e38ed90b7e44ac2c28139019a032c23287f1135a28f44de429b962a266a14cc0b505ca12242568af70f1e3ac411882991db2161423289e682731a24180863d0f3e033409c4299962a2a220fcc4ab1175048e11a823712b9026610a8099018e02f42448003024612ac21f84c50f1a1e643a386f70632137c1e881c7018e122400180bd042a026409184ab087e13143cc86f70f1e1dc43c6831909be1e4437887150e820c041ee82310a0a08d41c8823703f20ea41d2895d0126066c16d80f3026604bc0858fc712ee0b0c95f829705320a6c128841908cd141611a897489bf08d44c24319800602f406382150132048c24484ab087e13143c687990dee1e3c3a0874705d204dc26f823106320f444c6823703be12cc06a823b016a19540b482db133e03cc16182508633031c10a80bd115a0c0424484ab087e13143c683dd04621e6437b87910de21c543c787710e8204dc11b895f03f20c641c89117164e262c05a82c3257e0b6c14b8299053603cc2338133025e094420cc419109e409226fc489098a1e6437b878d1e0e08dc4b782311332077c13b89bb05da2a5c4544123824610d611a8980824712b41748137016a2bdc16d87990dee048c45684b3103a2f4495f89a6824708c44ca4099818e08d421a8215018e000c9598489130212ac262878f1d6202642d2898705320a6c35783910be21ba40828122886b10d40638489087e12ac262878f1d62085418280bd000612fc36f823109be07ec04d85bf21fa4b1209ccf5308d2077c17280b5078e032c0a7803f0272008226fca61144510d610a80c7017a000c25682e5026e0c1434484bf0dbe08c421a81df013612cc2df8a650bd64b1221aca8910b6242454343f5895a173a18cc2e706310f4617688691df10c6611f8c1b07a1085606383052081044e2448b14821f08fc32b40c7821e044c06390410006271421f8489095613143c7877112f6163c5418b26821f02f408980c7042a05040a8810e854f1b3c59c410f891210fc25584c50f1e3ac40878ae111010856063800302a212b457b878f0e36247c5628980822702f4063811302a20854153831907d70ba40b04319891212ac21f84c50f1e1dc43c8871506320c0c25382e9139225ec2c78233164e259404982db01e624fc5e4812f1362042c0cd873104420acc42f828c863323344c742a7842a031c0898151095610fc1ec82a6842b044c0a880031389044e25f811302ad04fe16e877c821f244489d8924818f043c53080c682470fac09140c7818e043c8208151017a050405e82fd05be0c3409f8489087e12ac262878f1d620c6408a8003023e1e4438a83dd07ea08540988d751ae601b426f8b3e87eb04c46ba8d73038a137c6bb431987ea245a09fc0bd000604fc0a0c6cb0f2d04fe48f89e707ba16243e586f50eea3f7496384c901e6279421c917c821f031c0018141027e271424484ab087e13143c887150f1e3ac405a89b1022a26840878eb905b508b6363888682830544089c0bd0632000c08981510459031e05e8689097e031c0a0804d16763afa0a0c0c714c2050482043d1847e0c0459186350c92068c7a2414182a2031c0a08489087e12ac262878f1d6208fc05e831907a2244c492858b045e1a4460b890e87a3122421f84ab098a1e3c758871b047e0b7c3c2899b045e08540ba8b2304ba186c079888f13ed050606380bd000618340a883190eaa0934001878f0282247a063c0c711920f4209fc13f09121e0209fc489086a04fa089c489087e12ac262878f1d620f7445040c7817a000c1e88151138a0b9406389a102c2))) (q (q (ReplayFast.packedGroup 6 0x45748ad82851002032c06680ef0ac21fb401045338976113c5d6863b0b8223cc00044fb84ea087a253c45909133dc41c983b521e621ea217c42f08df11bc48283a888df0d5c1b183651959014e02f8f4300a510be95a8cbe87f7019c08e43f393060fcc4d44299800e0a620bcc07b00ea0082089ce930bc23a0a04ec09d0226167c8c4809d022605e417380b90b3e3b6446c8a910b9205444d483fb091224821fdc09d05ce05e408980b90b3e3b6446c84a315221724965926f02a23b4c1fd9093007e1dbc20085ab07c6038c77b8a1f08ea10bc1298e28863f38a46a5812b1945094e2de853315a505e604e81130172167c1738ed90c6504fe89e8ab28227044c04e813f009a044c3cb809d022605e44cb822f12d905e6129824102f1094e44a81751646440c302861703c609ac06e8fd12245069615681e3032505e68c48619112a2c8c284824300e621cc0d2912282c313ec53e822f144104fe0ab811314c20272089c655246626a40bc831f0caa0544490811313720bd409f89da8227195408982fb013a077c0a88ad915a22abc0b08491047a094c56a4179863e044c04e865502a21b2c0bc8921137227ac0b089e2863f044c04e81df041a0b9c3438659019a1f84253809d0caa054408982fb03be196406687e108de08ec173831f0a1208040b4892113b6124490b41138caa48cc4d486570caa05440898921132e27ac4dc82cd053a1c6492489da822727bc32b865502a220dc88089211352276c248811313d6110c4f146579352276c32a81510cae24842488b250e321f3c4cb89ef20564432332c0050211094e592871d0e8603e4166809d05ce1a1c90b825302d217c4100849f01621b847854657813a1954173877c8cab271c0ab8633013a22b44dc89a9013a02d40ef80d502d20b6c07982c3047a09443a091ca811f121434e808e8c6b01fc0eb443787da23cc8fd84368c67271c11889968b1f032c8ba4161822a05822c3c11f1b01151e05783b4896317c43fa440b847e49ec2b48fdb0a7a1462139c3ed087507be22c887a82c303e42218bc90c5212c408982730e21027604e8982827f124482c8b24813b058432a82fb013a18cc04e813f13de05844f581511242151c0f789b90b0e26e42d991c70fae1bcc30c9189216a161420589d08b0f44042c341ef82c2195404e8657047e095c0cd80e9113902760b0923313520b2c09f89ef13d6163c91b892101f202744dc84b5238e1f4c3a081ee813b195c0b08655135227ac2c789210a8e04fc4f782cb05ba412c2d9819b135203e44f78665052e141c04e89e30c46110c3ca87d30faa1d0437882510cd205a431a466593de12d40cd89a901f21ac43ea87150a0e02744f184430fe6426c09946558456265a319c6d31671161e329811f233e35fa244c0f91a9503a626b823f05ba18648c488ef231a42a407490e50b0e0882205c3d7091102761f684a30336027406d80d301ae073c0c883b5007e1a6c205458f82a2058209fc13f028205862c789c6827f19542c7813f1352128c4e3815105ba059c41c85f1124226e407c88b50e2e058209fc633027e065a32bc23312d9195631985478a8e276a319c58f0c6518d62a781d08c67271c0a889208c5f156c13545fd8c3242d22e7c0d301b6207c2518619020e2c7a2dec44108862b221f9c16b12d907f60fe85930b32238c40d860507e507f6251929b16ae23a430b85c103f91696251885f117a1ef213fc3030d8e47d413f88030546169440088bd04d5169636385fd1eb509fe27b85c104fd163e11a898282c326e44f18bc902c227aa253c997002a26a2238cfe3051900f617484a7228200f2155c2ab02db0acc121816c83070b9c0ef82031db20c0c3448c13030602242e085bf0ece11c44094587819600822a3c419130513ee11b82311419105633584150cc912262a885e283df1d3411e81ee88ff0bfc0cd86bb241d119624a840688c30b5442e441f82ea3b2c4db88790a690af615e8336883b3c4411042559d8e095220cc4910b1e027c56290d715b90fd63de86c487bb139470f43d185ce166c29086a6858b0b1474143a99ca239fc1af8cc0857b20ec15e43a58bb2390218fc1df05fe22aa18cd28308c61cea162c62f1ca90af62a28fbf04410a6e1c6853f07090a6600280ce84cb27dc159826484f704dc17284b2844b18ec416413184f61eb2089c1131649043e0438299026208940df810f0132000c4ec843f0956427c18b89b513862dd405a89dd0c520a6c230841d12fe1e0c16286e485370bb427d82c512fd09ce23086f8844b41040dfc299026205040434131821e0264001813113b212ac21f89c3104614044ef413182620a6459e80868263043c04c80030262276492d81be8263054409841bf8956277c4ee89c30592208c112413192ae000c04c810f13b207e43c886f10e2a1e3c758871b0f1a1dfc3a3843f09560c5c4da883513be24744ee82d51fba1a547a7862901ee17cc2fa8273083e4944098853900aa0d540df80710dfa161c3ce42998532043c04380990006047c14d8151057a1b1c4ec83171b010af604c810f000627644d289c310464afc4da89dd0ea208f43a382708537000c04c84bf057a2764255854685330a640878003013227644d281511386208c14d4317822a26d214dc43f09560b0c92d84fa8273122c232410f862e) (ReplayFast.packedGroup 6 0x76256801d098a1e3c7588462831b163c1f1817903fa0e1c0c68f110a6a2ef20fec5691f4a13dc2d18422831b0e341c384011e2214d410f825d2122079c85e83b482f703c41dd86d7231218640c68585063a4634130825f004609640f28021019a0a3c0354105897e2b6c0ab824d00060bec16b849d07760fb40e886470b9e03fc04484f1030e1aac0be8653056a067440f83950875022632380890acd03fe32382fb05ae05ec32180d700e603740598105103e008415d86528113191c0fe82fb07c642d422690f70c0e122403b80ff100209d404445cf849a000c25f8adb02ae0b5c17d81d103fa1274274861b1e1603cc018878f05a33ac438d86ef0dd21aa40a182d1130d12f625e801d11961c6c35492d889d3191c39d8f9f09d107461dd86d7231218642c285930046063418e918d04c20afc07f81e500420334039819d23ed06368c485850046141c159816d019603342e7417d82fa07440e7852101ae06321bec23f05ae0df23b8c3cf2195190e16b830302f62d240eb819d0166190c12188251002163a321c64706061fec15f8643043216a20decf5903791cee18186b50c861cea323c5c10c8e16a23b3c4cb0b851be664281c51aed13a640085a888c71be44ae4015847e005402b825e87ff162c56e406b80e606740354319a5060c6423183ff09d11d561f183828e3b1c74010474d9e5e3fe239dc27517391cd606e88408e3b02bc082417b80f205ea388c221043a14ec13a4701912632920c6c7f7039a063210ad0a5042a0acc8c646c78072425a10ac2152149195e15990908ca70acc35582748c53302440c45ef85a212340a145e98aba158c135428f9e220a3c1104581a31a061c42844c390020fbc26145358566090c400821e89873bc42f78800897b24c458d8928837b49f442081bc87633f9c2068386875f2d6c6fb42f385ae46ea147c21d1dd23b9c2a2827484e316e487941eb83be0b7c8d541a39a6639e41df8e84831b2f0c10e418582f20e12082c1e5203101de1f6918480071b1c369800300ee04140c2823f021e059421f82d7081e219c49588050dde187c0fc8701257616043c7418585ae2cd2082c10f0d8e1b4c001807702ca041408a848b03f21e3c758843f05ae130c1698989169e1e144934115937a040c4fa4105967a01da055c2d312f101de08784bf04e201dc0558627020902ae03b8271021e103c25f80ab020b1b5c26b40ab847e127416b868723121864283907d0b0a164c477918d04be03fc40280ab11ce3e9c00781eb00461c7a055c1a10346008421e8395097a17a203bc271021e10fc20784bf023e194c08280770dae061424584c3137e04543148da280ef103c08f80f1021e12fc3138077015504164dd810313e502ae21f80ab0206130c2468916815708ac4c4407796ea02ac604810516ea0b5c8c486190a0e164c1d78263031a1ffc204845d143a01da138c535091607e4138823f05ae1e3c44f810f02823ac4147810f169e08fc16b878f113e122c1d8428f95b61ba2138c48b03f21e3c758871b021e0a3c5a7827112463d3c7ee86630f3616140798093052317c48b84271821e2d3c24581f90f221bc43c78eb10f1a1d1c21f80b9045e09c448b841f12c509c6179862904e219a414885dd0d2d0a3e24581f90f1e3ac414782d313090a3e24581f90f221bc43c78eb1087e2b6c1478979122218a49258f4e851f122c14781f88a6b050417e810f087e0b5c2078185047e14d405c92b91836195c402904702ea08bc4b846578c92191432b4535828208ac4c34185881e047c4de8115045608bc4c38971017205d476589b71aea100429a416794c2055a04cc39b0131000e36986c70006043c0a8816713ce08ac4c080b9123e107c117896a82cf054448f848d02ca2244261822b13d223644c040038d8e1b4c0b3815b000605943888151030a1de438bc003124e1c5c43a865c8e2f127440a88ca8e2306140018701088a21d44ea4185a1061bba0b3c6c70da6059c1158711000605443778185095a1c5c470811907b2130c42489890b0a02e4629822f12e51c5e4f884470e0106160b3822b0e22000c24e818511c204641ec84c90f1e1c6c7588fdd0f3603cc2f88f0a830b0fb425d82fd0d12054437782d7130e02e495c84ad0b6e0f647538f41045e1e343c7838f12e23c1c38d83c502ea314c7658329030a0c3429a859d11ca10042164711800605443778911124a0ec605c822f1d4e243c3c78c531d624b444db41678456000c251816702a2189c1ec891107622622380c4c313e91be6169897083673c3c0d946ef8916123449246e992220b4c49246e584622332369c98b0da61b1c59e899d037e05944cd848b05ae0544489849d1d4e1e3c4058815132a040c4c646e190161e3a369c6c7133206fc223803102a2244c369899b163625d416b87850f1d1b4e0a88913091a111c0a0899d095e45b4262898d0f1e1c6c313861912ea23bc015c2d1005501de2ae8077070d1b1e0878adb20810596251816481f70bdc07d46c58066414c7f346c181c60ed2355c17d24d91aa6758871b05aa198c7ee8697012603cc2c291708d4f1e3c22284c48b4312342d0469d87c6211232cc1e12031195e475826a8cab0b1c3ed4633891612344a246179d62205a302c613214d16f625582ed0592122c35440ef83360bfc31e925f2486)) (q (ReplayFast.packedGroup 6 0x58e2d281a71dba211c0de4119837e058c01884bf042a0f5408c82ed003226ea08cc10f059e122c18387531d621a5425685f10a0242d408c4215837e058c16780e9021e0f542418215091611e210ac48b0f1e3ac434b8585042a2d544c2448389162c4c18387570eea11e60fc89e487ab00c44e441bf837e058e0b189f0829b43dc226814d02f2226c288416384fe03a40b1810f058612941ec8b0105da08d44de898705df05cc49f879e82c709fc4cd82c302c509fe01889ca837f122c223914f09061f2a0b1c2ef07a903a68208031837e043c0a8803105b2041446c80e90c6626b423c8ee3122903a601881bf021e02e40ef82d9040e1614074848b059e4272074c10f02a200c446c84e88063054400e8031122a043c0748163097600c400e89a7037e043c07482dd0d9609fc3528031094620e42c9801d087e1ea43c886f1098e26aa018c0e9021e058c25d81510a6e247c08781bf04fe14dc36582dd0d4a164c251883902a210fc01887910de2248c263c5f10d96199c30f92c50b820c9a074c4c702b603a426a8535003a2c6c524453581d2054400e84d50c6607e43c78eb105a625da26ac4d501d314d424587211d4e054407444c787b2131c00e81510b02173c963878f1d620b4c2d089328b9f007458d8a4c8b430074963878f1d621e244bb4581898e135600e89ac8263154409844c787b2054429a848b095a131c57e84d489d314dc49244d589d21ecc49c41fd83fa25da23ec1df05b23bd495c847c837f135436581bf0da6043c0018639045625da0dfc4d502a206fc36586390b02244c11589108b03135491984d5037e1f7c0b184a90976282c4f244d58006054426a89150b42056c4d689a70b0206fa2d0c1510c6626b44d581bf088e0b5425683d916363a9c789918712ee1e3c2c285f101721c6c7ee80f322e116063d4878f093a1c6c7588fdd0cc61e6c7a780f3012617c42c2914889ab054426a85810b42056c48f45a18b0214d40a883d909d2248a2c0c7210a6b14d429bc5a122fd135629b848b03f2054426a878f1d621f7c38986e889ab14dc0a884d48a6f1f7c29ac151124913a6415914e89ab1f7c3bb89228987150414444bd81ae1f12259c41912f512c61e484590726201c236448985de1402243c0b90b3e0b9c76c447f87c62162237c43f095613143cc86f70e1e2732231c9cb145627c2155c99b0582264a0c9d2390b7e064a0c1c689060607ac609818311fa16142cd82ab00463af2213c3030a6904562918114884706d4362440b85fe45621ddc2d708150b8e8ca82e280d7033403543b7806a1b021d8c43908dd0df6278847e83d702c40f54003849a000a056c0ad0cb10c7617284a1029d02fe10d80be85e706d451b42e3856617aa168c4b50a6d0aee67c8dac81b303647b542a7854e07dc66d42a789aa3732146c4ab138909c6177899a84b30ba487a8593101d085658d89f083fb2c6c4d6411785ee045a0e8c6e50a0906f6180828c835707d4710418d9f9e1f020c3c3d90b66121a0bec2d3158505ee3508a5c82db19ac2c284b082cf0bb44de41658ab21a02098ca090bc504560e48710820b1a241818c1305be02e408292b90965041616f81df017202a40f5820712160414010401d897e0934001801d005701340b3401d821e2b6c25f8157049a000c00e802b05f60a9a015c2d702620074377811502ca00ac4c08911130e1b840fc402ba54e1bbc0b689e7124a07e43c788670e3600aa0b2c115047e007416b824d0006190412b81650c262ef20b2c641047e0b5c93d844f1e8d045609886ef02ca4a9c08a816d130225e4081898882db0b4c3d987cb079a1dd40fc84c50e66247a08ac11513cd059609886ef003a0594257816d1222261c309849d216a0fb422784610d4e25f20b6c4af003a04c430280f307b21bbc26387b30f1e249438d929c82cb04c4377801d0e2e27d2098c10f15b600740b29040803b007408740ff87e223e200ec24d0006007425f8adb05e6055a074c78f1d621ba2044c3e305c5007656d84bf077609340018157003a0224074823f05f60b5c07f819b04ae3f1c2e686ab02620506066842681ff08fc17d82d701524a341be86b50c8a192487280af01ce00840c387fa81d312fc126800315b6055c00e823f05f61b5c18e819b04ae03a47e34089847e0bec16b80a903a228bc43f86470b7e1604460401d897e2b6c0ab824d00060bec16b80a9003a10e40448ac7023e05ec1f180f1028205e42448385071a034c788821d04420acc93d84c281130bec16b83bb07da074447a84e9011203fa054c1e501960e540548090820b03340b6401d95b6093400184bf02ae0b5c17d8105023e03c40bd801d031a130c0c3817d033a086c38e418d8b1e23440578021020e01e4939401d897e2b6c0ab824d00060b5c17d8105023e05ec0a0801d09da186c0c6845d0ade102407984bd24fa037407181bc831b007430d84ed020a093400184bf15b6055c16b82fb023e05ec256814101e206ac0c6913101e61bbc1688f848357035c03a8214831b0f8c25f8adb02ae093400182fb05ae0e1c1d88f111ff212f4072821d01e6195a00ec4bf15b6055c126800305ae0bec082811f02f6050407884c30b1e063422e856f003a2ef43c58535076e06ac412401d849a000c25f8adb02ae0bec00e927d01ae037407182710769) (q (ReplayFast.packedGroup 6 0xf6458d801f1e2624d40748946817b0b3c24580bd021d0006245810f007a000405e894e81d3161405f40bd9d4e0f8c30b878e813300f44924087813248cc29b806f007a111c491406f810e12bc0378087017a0264257810f007a000c49286ef059e085c26285850f1e3ac437480bf81723bd205ec08701320b7491980bd0006043c24384af007a247c488892305960f642d984c90f1a1e3c3c987910f9e1d0437986f10d620a5c021891b0aa205b42f140bd810e0264919803d12460f6431184c90f1a1e443e786f10f2a175c9284099807a4102043c7b1000200f4493406f891a2bf4262403d8002021c00e803d00de10fc2228099017a000c0008087003a00f40378445016e02a42528173127e144404489a2817b08d452480f5148901be0378099007a007405e406f817e03ec0008087016e000c01e801d00de1614074848b135903ee001801d007a026411a8001010e121c4bb40e9813200f400e87af0f1e3ac409c89ac817f00f400e80ab800226ba04cc01d02a2268401ec03d017e000c0008087007a02ac25289f5013208d407a8989095a197417788f10a0102660558001007a27d404c811913d102ae0008087007a0c140558099017f0c4c8f64099800215fa01ec1510079010e87b922b216900f601e82cf01d202fc34784af0002021c0218099088a02dc07d810b1636294a07dc001010e02dc001806f0b0a0f64789409981d200f405f82cf0086122c34784af0002021c00184c5042e1e343c785850f9e3ac434a85f1016e0f6407d809900de1ecc0bd4099894a0bbc07e83ed013103f60be8a5681f700f407484af0002021c252800325560e9c177897a808700040438003016e010c10b85850b1a296c037c2e51db100f601e89cb0002021c25289c507da28440374099889e100a037c001010e02dc16d84bf0dba010c2fc8b02808700040438447088a493c07a8ab4807b03a43a489b1087e000404384a5003a000c02180a9016e0bbc4e5803d0c160b6c0798511055225940f789c107be01bc7aa84c8808703a43a4843f003a026400080870006083425f86dd08c62c0c87a863904b20ba401e85f10a5606a405480b71596144420080431a02373c3f58e61005e147413440e980020c6a068c45902c902ae00084bf0415000e000810f00061b4c4ce84af0156244c246917f14161c6c4cc87530f1e1c3c262898f0872160c919869d133502ae0008003133a12bc3698151131e0b0c87780011655000e001810f015603a407d848b01a2245430889a711c203f207dc0e9015612bc00180d1122a26b424680fb0caa268207dd23301f626aa068c0e9015612bc08b80d105861f6a08bc0e901560bdc0008b2b022e11cc24686ef0fb20f649198775258e248a08bc0ab05ee000459585b481a32464068917e81fb045c4d140e982a2000c0748231134103a605584af000203a40a8810f188e0f643ec8775099210fc22289c501ea2702074c2c3165643ba055c003021e00044d784ad015627d424580e9124e1f7c8bf89e90e3623843c7865d098903a600080ab13ea122c2568003135e043c0a889cd08de12244f480f50cb902ae00084ad000626bc07e8927091a03a450580aa81fb00040a88231139903d605b83e3029903a60018001135e273458587fc817f122c257822c815748cc4f94031918210c2000c01d017e00040fe810f0172000405f80ab0c6600c44d682c9122a0f642568ea71e261e3c2c2871b1d623a8c35780f3052102ae05f80ab0002043c05d81fc817f02ac08784870062000405ec23512ed00c60008031134102ae00086d30462000401880031341000607480fd0266043c05e824d000202ac05f80bb1636260205fc4ad0916216c07a92be815702f409984ad01fa122c08c843f0b7a07e4244878f1d6202ac28280ef024502ee18184a5016e0b940b980bb078e077c76c893f220e087405f912a8267043c05e83eb0002279c07e80bd07d61da43cc86f7147a4afc11b89bd04e203bc4b8412f82920afa08cc48b09560b0c087843f03f224dc06085010f1e03cc14b87411d62094490d869681fb02f408780fd000318ec25d81370d120fb47a0844f085a0e4c1ca88f3000214442a292671595042e1f184a681fb03f4018810b02322c6c52b41198062122c0fc878f1d620b4c4bd410b81fa00c414689c50062043c05b82cf05ca129424581f90f1a1e3c7838eb10d2e161476c898f0b0a043c01883d90b6e41841dc83e3071e2c344e040fd817a0fac13f40bd8232043c07e810b017a04bc24384de825f2c4c95f87530e3645fc491410b823202f408782e9016e2b2c07e84df058603cc2cf8ed3101217c45898205257e05a412a40fd87aa02f625f803102ae0464174810f159602f408582c301fa03cc2838897025e02a449f802107b20ba4223810f1602132417681c70f2224040b1412f80620742085c2c301e6111c0878ed30ede17c41e68b01037a132205ec11905d2043c56580fd01e6141c44b80b7026e111c018868907b213243c88715025e04cc085806d017a271425d8f4107260e5440d802111e610dc5768401066a099c41840bd85d2043c56580f3088e00c41ec84c90f221c54097810b0de203f42838897017a06fc372898f015224fc0b18020837f3b4c3b785f107c610542a889c0837b1e3c14b8741246105361e483950299) (ReplayFast.packedGroup 6 0x491c116404181020024057809102aa02740a8801501b6035c10d80b30a8e073c2c292450846010410584ad037d02ce7d881d7248a0ed2048c155013a077c2848ed9121611cc804408185fe054400a80b30566091c1228109004223f4054821d0c3a1cc407880810a12280a040c155013a06240c385a7020e0374040859301220e5c06841078b4e0fcc24540d1851a24448e880d104a903c60aa809d0cc241a4297820301e20374040809108ea041a0c3c2a905b60b4c0e8410782aa027483480f101ba038c1f98e2f15da12f40e185e119f2088a078c8f70916082c1118591037902ce0598155013a0bfc0a88015050a0a1c0cd821b043216ac15f886f00ae1ae4176842b0be2198407880dd11ee06fc07c838881e317c429787a3051a24448dc82da802b0bfc02682d7047e054426b8155013a097407980f10a32095c0d38107043200542f89093216e0e2447b80dd01ce3e34437861b0849041e07885190352041c19040f1830e0a04078818704ba055404e84d705ae013435a8219002a19b436b40158336069c11f825f1f2200520c3c25d02aa027426b82ff1f8e152c35a858f1f4e40cc03386d70ce619c40c3458f8d6a027432086d68a9708fc12e81070a8619348728fa684bb0b5c02682ff0b1e09742a1854b0442035c29e859884bb0b5c11f858f04c2179c842825d05fe1fec13a859d028247a22ccc23f0c9a152c7e381d70ee1163e16b904704ba146419081a7035210f438f8219020f08fc87282d705fe166411f90e505fe163c7d3810711810e261058c0b037d061e1c4818681e308fc87282d705fe163c47381a90b3a03c4327459d847e0bfc2ccc25d208e0984842843d0c0e1fea2c9c0dd015511c617f84708b0736bc6b18129191516067098d71025232622bac5991079099616f820504ca080229bc58b0cf50b4e3a582d28a6b18847a7452b8ad20a6c2b745079b3a33440928d5e8a0335cc64d81291c39090e16f82430c02097a274c59d1f5d137e66383bf18f113563de8284895f16dc1ea4411882238621fac30107e905be25788b302de1e92264cd931b1a0d0c6c344c79c1638841cf8ce2862f0c5c4ec44c58b162bbc2c444bf8b662a4a257c8b3095e0d6c1a18cb8895f32b41a78e4885730ae43f140a783c2029c04883971431089624a84b9044a18ec42988f3118615d2256c0f30f6d0dc6368837084b30bc46204215842a08dc1198258895716343db43d989560f641188258895708ac11a817a894f072c38844a5845e08ac111418d831a1e22251c09d05190b0e12a816b0585123627690aa891735e46a48125194112266428d75025634e2241cf290ecd0ade381897f0b1a277a12ec2b700ae097223cd0d10d2111ce04e8151017e059418385850926013431682ec88df0c1c176816523a20baa231c681208a158431744598172107a10ac215046a088a0c3c31903ae3f9c0c34447813a1b7a222c2df057e207c3f880b1084110fe2c587b6887332bc6618343197510de39688850bb2178474d442f82ca0c1c2c482f688430a8c7ca40bb820a02ea1d5c3011002450a129c3ab084100060008252827f000409f441580022a420b0c00102c10276000809c8803000488043fb800248da1f9c001244d0fae000902a87bf00045c743d98002290a1eac001132d0f1e0008a8e8773000456b43b180022b3a1d4c00114d90e9e00089e2864b000455f431b8002210a189c00113a10c1e000892085ef00044ed42ef800226e2176c00113510bae00089ea85d3000455d42db8002292a169c00115410b2e0008a9c8587000455342a980022aa2148c00115550a360008a7284ff00044c142698002299a12cc00114b109560008a7084a3000451c422d80022852111c00113fd085e000896c842b0004510420b800228fa0fec001129907e6000895a83df00044a941d18002250a0e3c00112b106fe000892c837b000451841878002289a0bec001150905ee0008a7c82e700045464165800227b20a6c00113dd04e60008ad080fb05340cd813902ee01f40e7413985fe066c09c920d02660a8c1428fa9029a22fc444816514820c3c06588c11e4d05960cd8634829b04e4906813305ca0a8c0ef8ecb03360bfc0b2814d0a7629042b3889d050a19d4337816d8b5610220a6c14d0336075a0b2d20d027205dc102819b2012147c17541639aa2356c1a38d54829b035c4444149a3a221ac4f9413981a62222099c1df24423b62018c64b006104c623b8eca824702440bc41198af217a208bc405070a0fc41fd410f84ea088a085c51f2011040e345868d04d503f66b481bb190903ee22d83e70c55000e24c800281eb148c37340e991ba15ba05ec2a120a902ae33c81f503ee335a04cc523039a15aa043c001221a27ba037c53b081500f621783b1007a0ea41ad8e5a807b0d9c945401f80020fca00ec001138d000e36886088003007401e810f0002000c00f806f095e021c4d682d50132212410b83cd0e6502662c2858d017e25da043c00100de000c00f803d091a043c2438977010e0f642d98ea7064a1e3c3c9899f0e361bcc90085ef135603cc87b81311345021e01e8001091a269c21f8103133e48044d58623030d01be00080aa803f000401e80ab091a007c4d0403d807a2454000c537010e01bc2228099059e122c0878439007a000c00084af017a))))) (q (q (q (ReplayFast.packedGroup 6 0x9640b5844b08aa0af40b783d10ace13dc1cc84cd0fc205ac04e82e70d0e0fdc137408d813a112c22a883b02d6027417382790fc21a1c067808d09c6133413a427982d605bc1e8809d08aa09642b384f70ede0b9c343800f0732034c27184cd257209d61fb86a284df138c35141d98bd20762134c48b0ba60c7a0bbc1771e7e0a6212ecd591a7604a46414259a242027201ec03d071a002a12bcd910bb2366212ac3db001506a612a81a907b909562f085d71c45093e72d8e7f068639ca123c1cd0add090e1d08c28847b143434d849a830305d40c0856f051605ba10ecf111ff20872116c32b0015087e1758713043708cc13f4219845e0f520fcc1f919b207d467841f983e607dc6e341ef871623ec00541eb898e337c1ce8ce082df0e1c0b7800a82830c2418582be81831604280834b069e3272005c0c100162702060c155062502061f68ff2801708c44c882350282275c189815306060c4c040800b12f90206060875313aa246c16383131df202044d940c193aa0c0c344897d020a077c75882c10e821c6c4e780c1134505060a081dd858e3b5a0a0c1410625060e17882c910ca0ce434f831104b2060c87741db88ae10220c3c46b1765058e0b181871aae0d0c6a94187869a061a020c0411b2636141a38d8a830f0d646a7414182a6246a060c2c9239e246c09b893705ca030407982bf040208ec917408182ba054c48d823512fa07743e98231046e26444b382ff03be222404080cb028246640c381db13ad07760a9891b046a25f424982c90e36473c0a189a301e61d7411b896683b713f44e941d1860644ca0e3ce250bc238ca074c2d923c640f428f80e88387311c0a641bf8c4a0bd4342823d0f9e1d1c14e829f0d5a09bc1ea81db22a506e635a8f9f1001062616b9046830717942b986310a2505fe0ba824280c7018c81841058d1207ac18181050306304c47e8f190b7e026c0bf8925020a060c18181eb0d12304c47e8f190b7e026c0bf891d020a060c18181eb0d12304c47e8f190b7e026c16f814502aa05fc09980931232123c1ff874f058105fe0a2815503d61a241818c1311fa077c0c1810505be029c0a080811e3204cc049817f1396277c0b3828282ff05140aa81eb0d120c0c60988fd03be060c08282df014e05040408f190266024c249817f1386208c810417f820a0b7c0c1830303d61a2460988fd1e3214dc099414583d61a241818c1311fa060c08282df1e3204cc04985bf013605140b282f7176213120a2c1eb0d120c0c60988fd0306041478c85bf01360c1a0a0c7e1088904e6181880109f5041e24e82e881d33f6c0a240d18e9a0a3a05fc1d9224e073a020c4c906b20d346c1401582aa005200fc1030ff500560a880d1003e062c00a804103f20a4407c87b70b0a162c05f8138808303a43e9893d008103a600f82d903be0bec04087e110de062c02080151d6203a40e882cf240e07bc05f8585116e1a4c31f85f7038d03a616c8ee30315007e0748217002a03a40838041008e007c71981c5038632948298db8803f005402080e9020e011c3208673062a23dc06b80e3003e1f12083c0e9002a05fc0c58015020e0bb2068c0e903160274020861f002a18f406881510ada0504059417f813a02cc1198910828308cc48882db04aa3b442fb855321b5034602086b70d6a192c31e868901d2062c00a82fb02a20c2c068817f03be3bb4895814104f105fe0a8809d016606e48a3818902fe43141f941b982a2027405988f701c612f436182c30aa606a62ec8e3081a302742818fa50a46147c8f180b301a238d453180e30bb23882068c16d0352034416d41a98bee47440ee891082db163412a40e9835203a40b641a98336010400a82fb061a15b415182a5113a1cc48a1833f01ae036c2a181d7039e148c0c883cf085219041c288dc82db054404e8041002a06a4159889d0dae19043368673079e05b20d4c19b013a1cc406b81d7034f19c436b40e98336010417d925f1d5a1924074904b0b9a1ad406b821f03ae073c291827481d3066c92f82a50e620eac42a80d70ac603a20c5c09d02c9061e8e889a282d7126404e410781f247442558254808300540aa82ed02aa0274020840b22b6041c0b5915b030e473c39187cd0f1209fa0c3c20b04660a320b5c155013a06a40d3801505fe3e8c0ef82d90fc2036c06b80d308fa280c76c82010b0a015c01f80f904fa07fc3db83d30761041e0aa8151060d010600a82ff008215b40aa830d05ba0a8c14382850336085c083815502d606240c583cf1ede3b9a0b5c5a707e6298c07180dd0156131c134410785fe010418682a3050a066c2b6801502aa431413f91c105d903462c682a880830344040830b008102460488a01146902462c6858b13f5020617f910e8083055404e80d102a200540408009012201042d38107033603c40b583f302ff38bc0e181c51b6600e4650416b81e2169c0c390b721820fcc6d98e3702d6093c14687b71221041e0aa809d002a0bfc0a880d1241e087406b810703ae073c330803f02fe0c3c36b867d0811041e2d380f11fce43041f981b881e3082c11181bf0e9606f2068c219202501060408009015e039c048801500821cc4862873105fe08744378151002a03440718037076e14bc5d140d182aa027407283e3016623dc2b786cf21bd02ce1058223037e) (ReplayFast.packedGroup 6 0x19047a2410d89ae055a07bce1f1c0a063c70840878f9e021a04ac2ef060e02740b28401012a05348e387d30e363ac48e78fdd085e0bb40798605024d02561778111021a0c6c183809d02ca124c20080cb08de0bac15f82c105ee238412c825d058a09fc2c687b7184e11e429a80f7012a17d42f985af0b621baa162c10501620b0e1ea823100390b062c5874b07a609fc29a8105095d0afe04e81450aa6238410b82f70b161d2c37187b704fe024c079817504c9049e04e82eb029a0bd43128127028a43dc2178ee1010d049e04387d30faa1c6c3788fdd024e19a2158c67b083d07a663481e881d713fc0758c1a82c707bc27282b102c607f410c8e94857b331c0d38e7082c732f47388e7b09c2058c73c42bb85423f8215cc50f005e3fb215accb3030232f2158cccd19a207c465e42a9802627e2153c18706d9084e200820f854e084c1078d6c854f341c1088d08853f20a414f8e13083638aa14fc41308210a7681690771e090a6655b82168523041c64e428f9cda0604729428d8b1a09fa145c08b1f010a0e115827e817b0ab48f580bc84eb051413a896e83f30aec15381bf03f10a0647e883280e30d04038427d86820c8a13cc341065d002e1af800a84eb1554005426f86c2002a134c35d001509761eb800a84b31124005424f86b6002a123c359001508961b2800a843b1104005421986aa002a0fec353001507c61a8800a83cb0d3c00541c1869a002a0dfc34b0015069e1a4800a831f0d1c0054181868a002a0bbc3430015058e1b4800a82b70d9c005414786c6002a0a2c551001504de16691c482633cbc10e412f86021352018c4bb0061006606580188137004c04d412b8d6a069a092c2b505c5047624f812a81eb150407a411389fe0df2084c49308c10036081800c81bf2b0411a8a6e8023004433240cb81be032a083c3570015032e084815b02262eb40c580cb023a0b2c0fe80f9089e183c1f687b70806162c083411d822604740778237042d04760ad81090196062c00e82ed07be219418340cb8226032c5d685bf097618ec2278fbd11e63ad429940cb8226032c2278137175a16fc18184bb0c761a243078fbd07da14cc250861d03ca04bc20340cb82262eb42df80cb0a65044e089811784620f52089c15b00390426841815b02ae18ec36684530cfd037e22982248183404c7a282850546283a05fc523176d02c604e81650162085c0a88307083e116404986e305ed02c60a28218811f09fc00a822b07a902361fd830705aa124c17582ef029a0bb43ad81bf0f81022e29e86d4808336b40e08c9a8027004c071804080f301e403980208083027400983e70016054c045804109ca1e5c0a38f33217e0044002810903b1022e04e801309c2027425b801307ce0f940b582e70d0e0dc41f690e70572022c481808d143e424c57d408d801610b47758318802f005c084408b813a004c1f2816b05ce1a1c2cd85291e06080c26782b88083027427080138026096404e816b05ce1a1c06e808b09c6133431c86a300824ae41c08247011d0106045801305ce05ac04e84e30d4618e4781859b0b2a133406e92b90d0e0234158844b08aa180c1fb901b001610941cc800f002e04741448040811f080458783f68083136402083db062d023604e808b09c60232045c09d065a004c058808b0b3e121c93785c90c4e067c0d4408b811602c404e84d3002603740b582e70d0e0fb415c823d040d022e04e80b109a6004c06e808f011602fc01b80c101be01cc09840df813a055412c89c9046e25ba060c013017e00dc045861901ba02c404e84d3011e035c12c846d145205e4010800b203601cc22485510ade093a05fc08b0c321022045c01301ba02c404e84d3011e0cb412c815305ce472404584090c2a1a6c1028207031e01cc23b408fa57205ac1738687002e0fc404740b1813a004c0b584e7096e02c403f800b2036037a058c09d02d60b9c781859b030e0cb400980dd15be1e5c0c7820103be1724046c3a51c49022e058807900f600e41e782010016406c2b781df02c601042e481271656044a009c259013a05ac173808b065a00f41e880c1017e102448184050026061c34d808d01a605dc0c0408d813a05ac04580bf080a10240c3869b0026240c09280e50a12097408b8067001607c42ef808c84bb022c05f81d989121944093812918f9060685888fd0b9209a205fc16b0116096401e83d1017e0302095c60316cd0306295803c817f0274045812b030205ac01e83d104b2054c17381d9017e13fc27b856711b645ac05891c2817f00f405f84030c060c9c2f4853f0182002a05fc3ef215a17a405f41d982d6462430c81751646165420180bf0bda07620c0c12b024a05ac045803d07a2027425b849b0a1a0fb411e90ff0e72180c81c87f90bd20ccc3f091830bbe176471a4125824a04ac0458500825704ac3b7816b013a0b9c34384b70a1a0fb411e861905720754103412b813a022c12c815305ce3e9c1e7811f00ce16ac1c28619047e060412f412582d6022c01e83d1013a09642048903080a061c34d8125022e002c8438f7b058a07c42e9808c824b254412e81270256321a046c385001610e40958e5d1d020d0c73a408b82d602741738687011a039427184cd1e061a8c2c2808b00460fda066cca31af604946a5408d811a0334065809d0ede)) (q (ReplayFast.packedGroup 6 0x2bfc04780f181ba04b2047c09d07e608540478d6b1aca06dc0a880f0811f054404a4079832a01fc0d5406f80e6023c03c82150032065403f8567019201ba03cc08f07b101ce0398079022a412c17c82a3008e0a1208ac079022a0bfc1ec41158032007c03c819505c60f6406b84a6814b18f418080cb022a0a2203cc073014a01e416a40a580e6006406b82bb050601e6065813680e701e40a8801f0ab6065404e86db07b204e418180730ce24772039c019003e19c403c8117013a1b6c065811f080201cc2ad8195027e02940bd8787037635e20bdcb75049504fe15982a3049204e41ec4117813a0a240a886db0602032c08ac28501df09147dd40798ce2007c2ad8019032a03bc809815705f20a14171824504d601e406b80dd146503be00c867d0ce20c1c57f867700a60bbc04e809501de059413f81138b1a07cc61340ef9ff6358202cd1d905d9014e02c8f1d0811007e10d82168033007c00c82150032007c0298160811b0dbc7d94053803e055c04682ff032e0b347608eec8033007c0ab813f011a065407782e5016a0b141038019032e084200cc0ef003e055c05a82e5011a04fc0ca82c5040e156c2b2809d00321b6c4978117041605ea00cc09d003218f492f8289116e014c1f480e481df007c1ec808d027e073c2ad8565003e027417f811301de045436d80db04ce025a0fac28d02c904fe09f801f034b09fc11a801c827f007c0ab808d016a290409f82ff032e0b3477682110f8504fe00f82c2811b007c09f8447026e007c09f8157088e023416a83d905ca02d452081a5040e07d42cb836f0d7907d604e900904160f5209fc01f05aa032c0468401023e05842b2813f02d3360433e8d74827f04fc10e823102f9023600f82d5011a0c1c0cb8169016e147c11140b785aa032c08f8401013a35e41f980b70377360466a867d042a07dc6ba8565043a0ea20cbc09d059a02ec532836b201105a622382d502d2064c0ca821482d3111c09bc4010b0d030614681f5094502360cb801f803e02340608015026e196c0a680cb0d9e087c08f8b39057904de00a8151060e0274177813704fe0b64776814b08e6034c0994137813a06340b240c182a20c1c00f81bb051619c40c582990a320bb4046828501f21edc2c281370182430209bc1cf02d208ec18380f9092604da145cead050506ee00f808d0516032c3678401023e2ce46b78c8903760af610b86cf0e2600fc380428b82a203f40c5830703860a2c0b48299839e09b410b41c387aa062c58487d303850a2e183849305790a0e2e484151c8102360a882fb05f20c240c580fd156e02340b481cf042d02361838493156e085c89182bc803f054400f82fb05fa0be4184818b053203f4891808c81fb0a0c1ea401f803e03f410b830f039e05d4047401f81fa085c0e7809d003e1b5c18682d905ae455c01f8fb70e01007e0a88305003e062a115c4190761007e16b815101fa085c0e78175032a0c1c13f822b0b1a0f5401187b701e6109c11182e924d2007a07ec09d036a2adc13683090dae148c7d2828b09760c44200811f01f90c461dd8289079e477a187c151060b027423742f583261002178c09d094608ac1e341938606064a174c0150aba191c22e84010002047c6cb4223813a12343c3813884233b04906420b9c8208446f141bd813a082c2c5858d037a49bc11142e7813a42ba171c637241d0b760a682ef0d660e9a158c6ff0b0a0ac216dc82f00790b5600e818b05923b5c0a642d1813a169c1f98e3a807f073c0eb803f22ad06ae06484c30acd04d611281bf020e329a064c56f032a3baa04bc1eb0355014616a8b4d0f921bcc3b987c11e0e1f3c2c58683092204d41c883d30b6612d43718edf05a2311c279911708ce178c1e28097031e105c02880c90ed609e2169c3e1092e0e0427380dd08ea3c3204fc27f013e0bda166cb2d02ad0b160f186bb202506ce1f681b2857b0bbc57a82ec8427084c1ea42b5856a39841698ccc81d30414074428f857a0a3c08381bf1c950af67408e5d02ee39d2024c1bb009242642e24239804e3f5a0d3ce051c3a002c64d4195858a0b6c2b181951f7e072c0d34195858a0b6c28f8e21036a147c16282db0a4636b40fa81950e521cf439285cb09da158c0e7900d057a158411c893b0ba639bc58b8df484732f341068239060a0b342238de71bda06042718df0859b2c5c7084195832a381215ec523058a0b6c6d6851f0ac613b40da82bd039e40347478e591bee39c40ca87250ba6172c1668e90857b0b1416d856303963efc0d5c2bd1cb106560d58194834f381470881a719350b6e071851f0ac60b747df82db1942385c0d38e0a85b70b6c2918561036a0b8c04e8e0f192e36a436f80270a2e174c0fa83050e52383439e8bcd041a08e20b6c16d07710b8e16d856307d20e6c28581b505c6158c29182dd1f7e322c0d38daa85c71cbc34c42db89c2158c16e8fbf09ca0ad416d42dd8ac6158427688dc856b0ad40fe800b1c990b6e41f85bb05a7069c73c42bb857646ea167c2cf1c9e32a40fe8e44859f0b3c00581a71cd10b3e65a8181197d0b3658b820d17990b2e7df8c94858b158c12e42c18c32100a15fc45b0709090e36891f0845b097474887270b6e08b425f8e71028a4b0c74541eb83d605dc0f28cb283d732f41278e4c824f131c12181ea8223) (q (ReplayFast.packedGroup 6 0xb0c0ef8303004e35dc2f08d7301b21be410b4027801a0b0c0ef80cb060604c408f806b0fc2055c181800d00320b9405a80bb013603ac18e4019801a29840ab802702a2006418340278162003200cc0190386003200fc0d71fcd0076006809d015a029a00cc02b001b0074006804101fa069400a8095008e1a2418380270046000404e816504fe1edc11980f3042e127400c814504b209746bb8e2f1c4e387c129811e803b01041838027003a027c613401d80820c1c04e822b09450036175800d003a007c01380fd0002027400a82fb008e1b3c90980cb054a100408f81311b3e36746c785a70bc211fc6ca818f0432038c659404784fe0104183809d02ca0bbc0c6814c808305440d24027813a07d200cc00107c601fc87b81d71e2205ba006c23504fd000600c8151060e00340008041039202740b282ed239e03e439187b70f9a16142c6842f24de09fa00cc047000201040ca854105aa009c029804d003212ec22681b2809b009c2238047026d009e02382d5000201040e5856501960cf4200811f009a35c2006c0470002150402081950206027401382d5001a055c02b83d9033a0c0c05b85a70b4602a40f3862880af000402081c9008e009c0ab82e103d2003416a8195088e360417a83d8801b00042a08047004e0b540828f2100c20b7c02081c9032a027459d8157016a0354210889901120ab4006817f0acd009e0208151004e0c1c0c5841f0562024c3f44027804e015c0798151060e062c14687b680af000402081c9008e0b5c0f481cb0a82089c13181d9089a4222013c0010082072402382d703d2072c2a08027044e098c0ec908906f607fc0008041039602742ec85df09164914066402782a20c1c04e80f300ae000402081c9008e0b5c0f480f308020544183824d0396097c94c80270aca19f419e8581009b32140fe8168804f011c2008001024a35f4013804d1aea197c6bf404d813a0ee40b687b6804f00042a0805306ea011c20080410392072c0da8c851ac6146c01381710e561ed43b180711fda012c6c14047813a011c026804102a20c1c00081c9031203cc11f82d704be015e2f88c0b02c9013602380410002066c026810d0e160f62026c047047e000402081c9088e19dc7558156808f0104000819b008e0f6402080010342072404e804d05ca02d406a889903c21444565404d82ae011e04e815108de02740b2804102a20c1c17680f9008e19c433b867d000207243db830b0b1a162c231827f05ee15c427a40478082054406383070002066c0e482f1008e023413f858d0226374a023c2f1060e000402081c90b92105413f81131ba901060008541008e01040268015147606bc5fc815100ae0044380854117f228ec02a405789ae19c4190404d8082011c00085410fee43745c5840d03620bec0028065009a41740a8805900ae2ce433e8671086610042c180c11af1016604e851f0b72168a02bc04d013a086c05940558cfa0762026c0010a8206c40028b8b21ba011c04e82d9009a3e8c50191e30172042a020c0470002027402a86d700ae437407480010a82015c3fb809d2076014c07a821714c60fcc1f185df0081015e023801507aa12940008541008e00545fc809d00aa1b5c17e903b01ea0b6410182b300ae04ac1434057808e0eec00081510a8200540d7801107aa2fe451d85b7019901560008541008e03d4029903b13fa0b4471d83e30bbe3892023c0010a820584023856902ae0dac10a404782c200042a0809d008e015410a815705ca02d416a80bb026606b435f4055808e0584000809d0cfa1b6c0658f11042a015414f812104f6055a02ac325046e0942029c56f032a159a00cc0cb088e064a000c00100aa00640ab82d5032e058200cc15100aa006406b814b05b201bc02c80dd00ae081410082ad061a1b3c33e8677125e014c1ea8095041d015e0a8830700aa006416c806f00b201b40cf805705660ab459c86770316098407980951ef1015e00c805501ae052c16c80dd040e015c18682fd125e021202bc05500320374386819f00ae054418380d7029601bc02c92b90d9e19f43388141031609045848fb90fa6105421982dc80df016400c80dd00aa01bc16c904b05f219c48098f45033e0802037c0550032035c0ab879f0585016602a801901ba290407180d7000202743e1856909ee14f402c806f145e0fd4296846908ea111c18583b306222262037c221013a01ba02cc0550032037452080010ad214f427b80d70f8608842b7838101c6027402c808f00df1b5c04240598442100408f8257041e05f42218172800300640008059014a032c08f80550e26156c06b80dd02ae065c1728a25042501660008019039a065402a806d00de0b540a8830701ba062c04a841f00b101be16280d502ae0b643d34001803201fc0ca85670a7604540ca801900fe159c29d84f70192023c22e800100de01e4077812e80df100408f80e304ad015600c809d00e601bc02a819500fe159c06484f70a76123408a808f0802047c22e80011b2e174c6cc4115813a1b5c16a80d70576021604283d4811f1af42d4844680ab01bc00c8073011e047c207856f00ea3c741c0837906fe0b9c57f809d042a129402a86d705fa12ec8ea8fa480ab01542ef83af037901566ff8e7d1ba606dc29c8055162e1db413c408f803201cc2b782e700de) (ReplayFast.packedGroup 6 0x442031c90f12e225a43a5895c808f272c48c8c27005700ac4e540038a76000c08580b100161594053806300ce01ec784804709b5019e058800b001e14ec001810b00c6049405380b1001603a42b2800f0a763c24201811305b6201c85b87a103c601bc06885c880c702c4005853b0006042c074855f001e11ec07783ed07e20fbc338826b03c6027c03180d30a1202cc03380690a02172423880e10bbe35e2070c3d3062d02ce23d800f07e2027c0924063801e03940318124813f037406b8122813b0a040bc409981864aa47a1409187de179c07e408f9966056c73240879b2a091c6ce4079828a363a010c393072a09ac19a802080df02d4054809480db02142a28482805b01bc016806d03ca3342037ce8b1ce20864663406d838200b201bc23512210076056801d006e003c01ac03501ed016e058856e803b0074013800f016602b441d805b01c9007605980ad010e003c961801d010e003c0568027016601bc03c92c30282019c0ae80dd0b0a0eb401183f91aba141c03682471965021e01b80dd001e05ba040c12712fd01e601380b1015a01e42b7800f04ea3a2a03cc0ad00f208dc12a896880f3016405682551385016e02e8140806f02c4056856e806b00d40bb82471c2900d670481c11c0500b673d815b1979007680a8436801700b400e800b001e016c06b870d010d00b60168037003a1c34016800b001e04d406b8d270302347a016c01d0016003c0838225005a04d483c8c74805b06fc083801d0016035c3868d1c803b002c007803d003a00d4083814701ae348a00ec00f007a002c3ac800f007a002c06b8d31048e3482005c05b001e002c099805d00f200741e0900b1d26091c72f400b80b61c3403c801d00160efc723400b801e016c040809900f200740058177026206dc01685da810301e400e853f0a76176473b81771cbd01e600e800f1c39007600e805a806f003c0d34035801e052a00ec00f003a00d40a5401d803a00d6386800f00f100760a38107001e04cc02e83c12016398a005c00f006a00dc0058081020e051c0df8deb003a3792040c00f0016379c13481811be637b400ec53f003a1efa005c0811bce002c6494081820e08946484037801e016c01b8fbf0265016e0078136806b003c01a88d3006a016c12380811f7e37e2040c03500b6093c38682ca805b14740f9802c80b700d47df8de8806b003c0998135011e02446f48f510a82072c02d8dbd0ad6371402c803514820ed4147820903f2020452a823709d50246047800f026a04cc0bb80371bdd023e0078135026637c401bc5410396016c2b5803723a9021e6908d2902ee34aa040ccf519d205dc677405b80b63faa00ec0cd21120302007c09f004a021c007801d1e724b0c06088f307da19bc09f401d81c6023c012809f0569003e00e804101c6021c01280a701c2027404f8fbf010240540cc900b07da003c0898f5d0022121493582c100464ae457381d301210206043808f004a029c04e809f029e054401180731e620cdc007808107da457c343848482a3054c0a7815082a7053c74e41518bae3a820a7c5dd0ba63a7a00ec09f004a038c00e414d879e07620a2cd8902ee365206dc0530a8214ec11080db045901b60368d5d02b6141a0a0c0cd1e6501561e78054805b0e7c0164133828204ca09ac2cf026a0b3c0a28cab02ee32da0a2c2cf03ca093c7234141828a051c0a04145828a06fc0838e48828b0514728414b9c0a387c1348e1c828b06047354141826607c41348e448277021409d8ed4810302d4040413f816a014c0648ae4826f069c09b824f052104de64b82251c0d0206053808080f304dc09f81bf00f104fe70281811c2104f60db8dde826f384c70e81771c0d04ce0998e4f1c8e070472d4133826639a40c78e7e826705dc1238e72826336b40bb8dc280030b4c000412f8bf60002095c2430001049615f800082430a9c0004117853a000208ac1db0001044e8178000821b08f400041038352000207ec465000103ee0af800081df061c00040eb89d20002074c0fb0001000e001800081b70ff400040d990a6000206ac7390001033624d80008197231400040c790ae0002060c50d000102ee1968000816f4b5400040b5896e0002059c44b000102c622b8000815b115400040a988a20002053c4950001029625c800081431b24000409f87ce000204ec3e50001026e1f08000812b139c000408f89ca0002046c4dd000102262698000810f13440004085892e000203cc1071c0501ce154855680df1334000406b83a20002032cff9083901868a2875f047101660aa800080af000424b853b06de132c2e3404d8002125c29d8482808f000424a88ae808b21c4000404182a60002015c58b1385009e2718000804b1384000401d800207bc1e681628033222c000400d9b02104c70d4001803a05441838001003a0064006809d02ca0bb423991b7085d00061ea818b00020fac00c82ed003a05441838001239e021c38c401d85aa00060068001004a183400e8156804b009404e801908dd00960a88001001a00760fd82c2800300340f68001004e00ac22381571c66128409e82e5016a17840a78ce51c4a038c06d8ca5003a346c0e28025008a144404180a10e0a1c1c2e586fd160e01c46f1821900d2386a015c019061e009e00687130196047c200800d0002)))) (q (q (ReplayFast.packedGroup 6 0x164007801113ce030447f85250c0e1b6400382af04e625c408c81028023000c00985fd0869003600f800b0b0a008c04280410006003c0568021004a0224008800d13ce1a1c34d801d10ed00360208025002200840448003015a002c02c800f021a03041f6800d09de26b42928515008a10c419483311e3a16ac0ea807b1ee20394258838f0af2031436c83f50b5a00a495f829700861cfc3a28f070dea009a014c7510ea63c1c38d80278796117c59240258042000c056800b001e032c78b840901ba0fbc34d86610079008600180ad010a0104007800100de0134008916a803f007c164800b0b0a010400180ad0d3a247c48a80c10be23e0c3e387cd0e861bdc0218297257d007e347800b0b0a008c04280590082000c00780ad0d3a03fc48f80b5003e030403b88ff07da1b6429286070d1210ec010813b0309002e00180ad001500360208925002600da005c00f000604b406e803d053602dc2e88085099601040978f170cee3d2c2f486070bce075400880d522d5001627c800700e5000e005802700090006017800f01de00a4017800b005a00040078379156203740018025001a0efc0194003801e00bc005802d06f2000c742402d801e00b4712402f81ae00d4002838100f601d403f800f01ba039c01c8e8b1cb234bc67e802f07360e8c747803b0eca0ae201dc00f1d161cdc3768b07214237dc6d6852700e62ba2017c083005e143c007827d0ec21d9438486ed231e028c85081ed1d1e452c6d64039877e178469a4035800a0ddc1c0800f1ce2178473d40298052044a019ce7119e60e7c7264029819a40ca001c029025200cc0028035198e39c406b8d2f07863a441c18cfd000a000472c800d00060e8c0858e8e806b0014458802d00020f4c006403381ba034c26f8cbc801b048400689d8804b009406b81a2805b035c2f080251a6a0efc73d4025800a0dcc1bc81c6800b0014012805d001e0502002c00b0162003c0128005006a035c06480da804b002c01280330072153c01680cd066d00e6019803904de056c72c40398a9e00b42a28cc70baa334a019c039198e07ac01c803319a100e601c803b1d1500e601c803b8066025a01cc24f011d00a6014800f1b2900a60148d88806703349614029879a00fc01c839b009e00046448029006606d42b288b106ea363c02583bd00c201c46d08d670df603d42e58d6f162e083402b4033807e00e42ef8d9f010a0f340198da1207a00ec7604033807e00e40278001191200a400f83bd009200cc6c7404f807e0f3412780790e1a3222026c0ad01de3c5a01cc039009a002c0278379007d013e01c80d71a160efc6c7404d80720f3402680870e1a01e2026c381007d00e6644824f0bbe367c4588039007f17846ce403986ea363c1de8da10006042a019cf111add00c6058800b00fe1594007803c803f02d405480fa803b029c05783ad1fbd005650989f3109605240c189ab137605644c282930f9e1ac489784c10201001e0278007002a0062003c1b5001e00fc00a800700620e0a003c1b5000e016c0054007836a001c0078381010a03747b88475012a022c1c98559003e00741da803304d611ec02b801500b20a7c01c80130db23e6415082ad017a096c100403980b2168c050869b1656037c7148e3d0cbe38fa019c1b51fb60e4c23a800f00ae047c06b83f500b22cac36c859f15fe04f43e2401d836a003c00a801d0062002c00380b5010a025404580dd1fca3dc200ec1b5003a002c00a8754803f013c00a81b5001e007c00e8382803f003c019801f01ae08843fb854105fe043a019c51f14bd007e400804c802b06d4027803900a6007c00a854d006500c60da801c802b013c01c812d036a014c00f8575096200cc1e4839508f6026c0da8f11081a2e6c054803d002a01b403d8030802b026c042806f145e005436c40538a7e0f2409683930ab240ea01cc04f00720374029804f0072037404d803c8073013c1ba853f0e1a007c04d8085036a00e413584cb0af615dc02a8069173614c43ee40558e1a09b201cc5210a3e04ba00fc1b5009e007c04d80850a7e148c1358393099641dc7b8401f809e026c0da805f00ce007c179803900aa4184883847b04b5019e39a803c803f013c04d80b9076a03ac45b88210a9a007c110405f809e0ddc029c0a91e22014a02ac09b022d014e0138a04809f06d401fc01d001500ee05880d8802f13c489f4009809e06e2003c51f01e1001600780cc8007004c0018aff000d000e007853b0006014c00480a9017602d40b5903f000a0e142e18333087a0a52002c0170a76000c029800f001202a405d8013039e001480880e4800b02a4020800503b23f249548fb71fb2046a00bc0131dfe4622004c0131dfe462429d800300a6004c0568009033e148c07a90c1032200fc0a6400980820022003c00f00263bfc06e8006801314ec0018053015a002400b807f23ad005e00780bb002607641e7811f002e02640724017800605ac343857d01a6017c858903f01ce0fc40e784850336031a004c0131dfe003c002800781560202002c03b002e030a001c00500063bfc09540058082000c15b80031dfe02c400580e90aca38ec33b808d00c6001403d80dd022a100c23d80ed013a1722002c0b1001615940078a632182417405f800700120014363805503b2046c3e880cf05fe) (ReplayFast.packedGroup 4 0x66c0e480ab12f1001e00180ad001e029c06c80050002001c4ee89df23a22694082888c800f001416380010922001c079843f0286002c38d8723135a1d4c3e681050f720aaa003c005000e002c4d681050462266a005c0010902059c138823700fa25c2003c0050002162c2c48c270f6e1f3404980f90dee08dc4768231000e25844cf807d1315001e0008265020a05d44af4005800201640208919138600144e5802b008e1edc3a5809301e603e44bd89a104ca05d44b28007020a08bc4c74007800a016402089190002272c4e180511399001602c80011386010448c80130965000600280590002272c0038003015a1a72003c00500b2010448c4005800a00060058003001e02b408e85750536000406e869b10f500160068011081e000c056800b010a003c002887701ba00f428f8018800b000c056800b001e149400c807f12e2001c00285ff002e2dea00cc003015a002c0078019053600f419d80e50172261c777822900ca266a008c003015a103c00585850082003c34e80110be23e0c3e387cd0de21bdc11888ed046e244c48b890f117e01fc491803d08862b8a008c003015a002c0428041001e21dc06e80b900320a6c01e8911248a08a40328912801b003400f80850006003c008806f0f2e279a008c003015a002c2c28023010a)) (q (ReplayFast.packedGroup 3 0x25ca006c001002a229c4f089bf04ee2672005c0050002000c0568059000e003c00486d901de029c084823700de1f4c43180950952010415b85a700c63a5c22180148013000c0568005000201040078009046e018c03f8ef2801300140048031046e25c2004c00500020024018823712d100260018589087e1f3407c86f7046e23b411880090016267c45f8960801700c400d8962801300c44af4007800a001c5168003015a000400382b7001e029c0528095000a01047a78c270f6e1f3404980f301f21bdc11b88ed0462018c282800b001225dc20c89a48017000c03f8001015a169c007806b086e152404881950272) (q (ReplayFast.packedGroup 2 0x243c48b807d1225001e0028003008200da001c00303ba0012001c003015a003c00380bb002615fc0024007800a000c0538059001e001c00486d900de002c4fa89f1114e279a005c0a7001e000c0568059000e002436c8095095203bc0378005000204243e987530ef6218c11b88ed0462002c006896900a2) (ReplayFast.packedGroup 0 0x8041000a000c48e8007002613bc4928b4d0f9a1bdc11b88ed0462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31718 : (runProg 6 (evenMask 217) (s31718,get4 s31718 0) p31718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31718 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4180,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1142 u88 88),Z5325,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2178 106),(R Z6550 u98 98),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2976,(R Z7629 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R Z191 u76 76),Z4323,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1406,Z5550,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z6755,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3102 u92 92),Z7798,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z502,Z4706,Z502,Z502⟩,⟨(R u93 Z1592 93),Z6008,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R Z7021 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3357⟩,⟨⟨Z926,(R (R Z5216 u15 15) u79 79),Z926,Z926⟩,⟨Z1864,(R (R Z6252 u28 28) u92 92),Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R (R (R Z7352 u28 28) u64 64) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4206 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1197 u88 88),Z5368,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2219,Z6584,Z2219,Z2219⟩,⟨Z3000,(R (R Z7707 u28 28) u92 92),Z3000,Z3000⟩⟩,⟨⟨(R Z268 u8 8),Z4386,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1484 93),Z5620,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6834 u28 28) u92 92),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3206,(R Z7845 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5068 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1734 u42 42),(R (R Z6060 u28 28) u92 92),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2550 113),(R Z7130 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3456⟩,⟨⟨Z970,(R (R Z5236 u15 15) u79 79),Z970,Z970⟩,⟨Z1940,Z6380,Z1940,Z1940⟩,⟨(R Z2781 u120 120),(R Z7394 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3773⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4232 u15 15) u79 79),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1286 93),Z5411,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2251 12),Z6622,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3035,(R (R (R Z7729 u28 28) u64 64) u92 92),Z3035,Z3035⟩⟩,⟨⟨Z293,Z4502,Z293,Z293⟩,⟨Z1500,Z5740,Z1500,Z1500⟩,⟨(R Z2456 u64 64),Z6857,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3260⟩,⟨⟨(R Z693 u16 16),Z5118,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1818,Z6106,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R (R (R Z7238 u28 28) u92 92) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3564⟩,⟨⟨(R u24 Z1001 24),(R (R Z5258 u15 15) u79 79),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u39 Z1987 39),Z6438,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2831,(R (R Z7530 u64 64) u98 98),Z2831,Z2831⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4256,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1356 u92 92),Z5467,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2298 45),Z6674,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3060,(R (R Z7753 u64 64) u98 98),Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4600,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1532 93),Z5960,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2479 80),(R (R Z6984 u28 28) u92 92),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5195 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,Z6162,Z1834,Z1834⟩,⟨Z2669,Z7307,Z2669,Z2669⟩,Z3635⟩,⟨⟨(R u93 Z1076 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2067,(R (R Z6518 u28 28) u92 92),Z2067,Z2067⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7586 u28 28) u92 92),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,(R (R Z4122 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4190 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,Z5330,Z1146,Z1146⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6558 u98 98),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2983,(R (R (R Z7691 u28 28) u92 92) u98 98),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z221 65),Z4334,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1410 u92 92),Z5575,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6778 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7804,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z506 u76 76),Z4727,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u80 Z1642 80),Z6016,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2521 113),Z7064,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩,⟨⟨Z930,(R (R Z5221 u15 15) u79 79),Z930,Z930⟩,⟨(R Z1868 u98 98),Z6270,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2743,(R (R Z7361 u64 64) u98 98),Z2743,Z2743⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4210 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1203 24),Z5379,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2225,Z6594,Z2225,Z2225⟩,⟨Z3009,(R (R Z7714 u28 28) u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u72 Z277 72),Z4410,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1488 93),Z5645,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R Z6840 u98 98),Z2382,Z2382⟩,Z3211⟩,⟨⟨(R u12 Z574 12),Z5073,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1765,Z6074,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z7138,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩,⟨⟨Z980,(R (R Z5242 u15 15) u79 79),Z980,Z980⟩,⟨Z1948,(R (R Z6406 u28 28) u92 92),Z1948,Z1948⟩,⟨Z2785,(R (R (R Z7512 u28 28) u92 92) u98 98),Z2785,Z2785⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4236 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),Z5437,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2262 12),Z6638,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3043,(R Z7735 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4534,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1504 29),Z5780,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6863,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3293⟩,⟨⟨(R u80 Z709 80),Z5139,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1822,(R (R Z6126 u28 28) u92 92),Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z7243 u28 28) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3575⟩,⟨⟨Z1019,(R (R Z5265 u15 15) u79 79),Z1019,Z1019⟩,⟨(R u39 Z2001 39),(R (R (R Z6494 u28 28) u92 92) u98 98),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7538 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4266,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,Z5478,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z6694,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7769,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1536 93),Z5980,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),(R Z6994 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3321⟩,⟨⟨Z883,(R (R Z5199 u15 15) u79 79),Z883,Z883⟩,⟨Z1838,(R (R Z6190 u28 28) u92 92),Z1838,Z1838⟩,⟨(R Z2676 u120 120),(R (R Z7321 u28 28) u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3644⟩,⟨⟨(R u93 Z1088 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6526 u28 28) u92 92),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R Z7590 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4195 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1155 24),Z5339,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2197,(R (R Z6568 u64 64) u98 98),Z2197,Z2197⟩,⟨Z2987,(R (R Z7697 u28 28) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z244,Z4358,Z244,Z244⟩,⟨(R u29 Z1469 29),Z5580,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),(R Z6808 u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3179 u64 64),(R Z7814 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z5058 u15 15) u79 79),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z7099,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3432⟩,⟨⟨Z934,(R (R Z5225 u15 15) u79 79),Z934,Z934⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6350,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2754,Z7370,Z2754,Z2754⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4215 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5385,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2238,Z6604,Z2238,Z2238⟩,⟨Z3017,(R (R Z7719 u28 28) u92 92),Z3017,Z3017⟩⟩,⟨⟨(R u72 Z285 72),Z4422,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1492 93),Z5708,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6846 u98 98),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5086,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1799,Z6084,Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z7152,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3500⟩,⟨⟨Z986,(R (R Z5247 u15 15) u79 79),Z986,Z986⟩,⟨(R Z1971 u98 98),Z6414,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7516 u28 28) u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4244 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1328 u28 28),Z5445,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2273,(R Z6652 u64 64),Z2273,Z2273⟩,⟨Z3047,(R Z7742 u98 98),Z3047,Z3047⟩⟩,⟨⟨(R u72 Z380 72),Z4547,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1508 29),Z5810,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),(R Z6873 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3302⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5159,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1826,Z6138,Z1826,Z1826⟩,⟨(R u56 Z2645 56),(R Z7249 u98 98),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3614⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5272 u15 15) u79 79),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u39 Z2032 39),(R (R Z6502 u28 28) u92 92),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2843 56),Z7553,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4296,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1383 u28 28),Z5500,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),(R Z6721 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3083,(R Z7775 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z455,Z4682,Z455,Z455⟩,⟨(R u29 Z1557 29),(R Z5992 u98 98),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z7004,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3333⟩,⟨⟨Z907,(R (R Z5206 u15 15) u79 79),Z907,Z907⟩,⟨Z1850,Z6198,Z1850,Z1850⟩,⟨(R Z2680 u120 120),(R (R Z7344 u28 28) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3672⟩,⟨⟨Z1101,(R (R Z5310 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6534 u98 98),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2946,Z7605,Z2946,Z2946⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4200 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1187,Z5353,Z1187,Z1187⟩,⟨Z2205,Z6576,Z2205,Z2205⟩,⟨(R u106 Z2991 106),(R (R Z7703 u28 28) u92 92),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z257,Z4374,Z257,Z257⟩,⟨(R u29 Z1475 29),Z5599,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),(R (R Z6830 u28 28) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,(R Z7832 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z558,(R (R Z5062 u15 15) u79 79),Z558,Z558⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6048,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7123 u28 28) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3451⟩,⟨⟨Z962,(R (R Z5232 u15 15) u79 79),Z962,Z962⟩,⟨(R Z1920 u103 103),Z6366,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,Z7379,Z2777,Z2777⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4219 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5403,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2242,Z6612,Z2242,Z2242⟩,⟨Z3030,(R (R Z7725 u28 28) u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u72 Z289 72),Z4452,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1496 93),Z5719,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6850,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3245⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5099,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1813 u103 103),Z6092,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7177 u28 28) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3522⟩,⟨⟨Z992,(R (R Z5253 u15 15) u79 79),Z992,Z992⟩,⟨(R Z1975 u98 98),Z6428,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u39 Z2801 39),(R (R (R Z7521 u28 28) u64 64) u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4250 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1350,Z5459,Z1350,Z1350⟩,⟨(R u106 Z2282 106),Z6660,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3051,(R (R Z7747 u64 64) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u72 Z386 72),Z4580,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1528 93),Z5867,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2474 80),Z6950,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3312 u120 120)⟩,⟨⟨Z830,Z5184,Z830,Z830⟩,⟨Z1830,Z6148,Z1830,Z1830⟩,⟨Z2662,Z7265,Z2662,Z2662⟩,Z3619⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5279 u15 15) u79 79),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6510 u28 28) u92 92),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7581 u28 28) u92 92),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3885⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4316,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1401,Z5526,Z1401,Z1401⟩,⟨(R u109 Z2321 109),(R Z6747 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3090,(R Z7781 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u12 Z471 12),Z4691,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1580 93),Z6000,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7011,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3341⟩,⟨⟨Z922,(R (R Z5210 u15 15) u79 79),Z922,Z922⟩,⟨Z1854,Z6218,Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R (R Z7348 u28 28) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3680⟩,⟨⟨Z1114,Z5317,Z1114,Z1114⟩,⟨(R u106 Z2166 106),(R Z6542 u98 98),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2967 u42 42),Z7612,(R Z2967 u42 42),(R Z2967 u42 42)⟩,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4184,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1143 u88 88),Z5327,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z6552 u98 98),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u106 Z2978 106),(R (R (R Z7688 u28 28) u92 92) u98 98),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1407 u92 92),Z5557,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),Z6756,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7799,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u106 Z503 106),Z4708,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1594 93),Z6010,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),(R Z7030 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3359⟩,⟨⟨Z927,(R (R Z5217 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1865 u98 98),(R Z6254 u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2731,(R Z7353 u98 98),Z2731,Z2731⟩,Z3724⟩⟩,⟨⟨⟨Z35,(R (R Z4207 u15 15) u79 79),Z35,Z35⟩,⟨(R Z1198 u88 88),Z5373,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2222,Z6586,Z2222,Z2222⟩,⟨Z3005,(R (R Z7708 u28 28) u92 92),Z3005,Z3005⟩⟩,⟨⟨(R Z270 u8 8),Z4388,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1485 93),Z5622,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R (R Z6835 u28 28) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3207⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5070 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1735,(R Z6062 u98 98),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z7131 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3458⟩,⟨⟨Z971,(R (R Z5237 u15 15) u79 79),Z971,Z971⟩,⟨Z1943,Z6382,Z1943,Z1943⟩,⟨(R Z2782 u120 120),(R Z7397 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3774⟩⟩,⟨⟨⟨Z88,(R (R Z4233 u15 15) u79 79),Z88,Z88⟩,⟨(R u93 Z1287 93),Z5426,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2252 12),(R Z6626 u64 64),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3037,(R (R (R Z7731 u28 28) u64 64) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z298,Z4516,Z298,Z298⟩,⟨(R u29 Z1501 29),Z5741,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),Z6858,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3261⟩,⟨⟨(R Z694 u16 16),Z5122,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1819,Z6114,Z1819,Z1819⟩,⟨(R u113 Z2612 113),(R (R Z7239 u28 28) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3566⟩,⟨⟨(R u24 Z1002 24),(R (R Z5259 u15 15) u79 79),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u39 Z1996 39),Z6442,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7532,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4258,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1357 u92 92),Z5468,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2303 45),Z6676,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3066,(R Z7755 u98 98),Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4602,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1533 93),Z5968,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2480 80),(R (R Z6987 u28 28) u92 92),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5196 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,(R Z6168 u64 64),Z1835,Z1835⟩,⟨Z2670,(R (R Z7309 u28 28) u92 92),Z2670,Z2670⟩,Z3639⟩,⟨⟨(R u93 Z1077 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u72 Z2069 72),(R (R Z6520 u28 28) u92 92),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7587 u28 28) u64 64) u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R (R Z4123 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4191 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1147 u88 88),Z5331,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6562 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z2984 106),(R (R (R Z7692 u28 28) u92 92) u98 98),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4336,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1411 u92 92),Z5576,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2332 45),(R (R Z6795 u28 28) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7807 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,Z4730,Z512,Z512⟩,⟨(R u80 Z1648 80),Z6020,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2522,(R Z7067 u64 64),Z2522,Z2522⟩,Z3382⟩,⟨⟨Z931,(R (R Z5222 u15 15) u79 79),Z931,Z931⟩,⟨Z1869,Z6278,Z1869,Z1869⟩,⟨(R u56 Z2748 56),Z7362,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4211 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5380,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2235,(R Z6598 u64 64),Z2235,Z2235⟩,⟨Z3011,(R (R Z7716 u28 28) u92 92),Z3011,Z3011⟩⟩,⟨⟨Z282,Z4414,Z282,Z282⟩,⟨(R u93 Z1489 93),Z5646,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R Z6841 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u12 Z580 12),Z5074,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u39 Z1770 39),Z6078,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,Z7145,Z2575,Z2575⟩,Z3495⟩,⟨⟨Z981,(R (R Z5244 u15 15) u79 79),Z981,Z981⟩,⟨Z1953,(R (R Z6408 u28 28) u92 92),Z1953,Z1953⟩,⟨(R Z2786 u120 120),(R (R Z7513 u28 28) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4241 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,Z5438,Z1304,Z1304⟩,⟨(R u106 Z2269 106),Z6640,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3044,(R Z7736 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z329 72),Z4536,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1505 29),Z5787,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6864,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3294⟩,⟨⟨(R u80 Z710 80),Z5142,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1823,(R (R Z6128 u28 28) u92 92),Z1823,Z1823⟩,⟨(R u113 Z2616 113),(R (R Z7244 u28 28) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩,⟨⟨Z1025,(R (R Z5266 u15 15) u79 79),Z1025,Z1025⟩,⟨(R u39 Z2003 39),(R (R (R Z6496 u28 28) u92 92) u98 98),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7546,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨Z139,Z4277,Z139,Z139⟩,⟨Z1378,Z5479,Z1378,Z1378⟩,⟨(R u109 Z2314 109),Z6696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7770,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4619,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,(R (R Z5986 u28 28) u92 92),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R (R Z7000 u64 64) u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩,⟨⟨Z894,(R (R Z5202 u15 15) u79 79),Z894,Z894⟩,⟨Z1839,(R (R Z6191 u28 28) u92 92),Z1839,Z1839⟩,⟨(R Z2677 u120 120),Z7327,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3645⟩,⟨⟨Z1091,(R (R Z5304 u15 15) u79 79),Z1091,Z1091⟩,⟨Z2083,(R (R Z6528 u28 28) u92 92),Z2083,Z2083⟩,⟨(R u113 Z2934 113),(R Z7591 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4196 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1158 24),Z5340,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R u106 Z2988 106),(R (R Z7698 u28 28) u92 92),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨(R u29 Z1471 29),Z5585,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),Z6810,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3180 u64 64),Z7819,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z5059 u15 15) u79 79),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6030,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z7103,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3433⟩,⟨⟨Z936,(R (R Z5226 u15 15) u79 79),Z936,Z936⟩,⟨(R u109 Z1905 109),(R (R Z6358 u28 28) u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7371,Z2768,Z2768⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4216 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5387,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2239,Z6606,Z2239,Z2239⟩,⟨Z3018,(R (R (R Z7722 u28 28) u64 64) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z286 72),Z4432,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1493 93),Z5712,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R (R Z6847 u64 64) u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3237⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5089,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1800,Z6086,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R Z7157 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3501⟩,⟨⟨Z988,(R (R Z5248 u15 15) u79 79),Z988,Z988⟩,⟨(R Z1972 u98 98),Z6418,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7517 u28 28) u92 92),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4246 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1330 u28 28),Z5454,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2274,Z6654,Z2274,Z2274⟩,⟨Z3048,(R Z7743 u98 98),Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4550,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1509 29),Z5854,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),(R Z6880 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3303⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5160,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1827,Z6140,Z1827,Z1827⟩,⟨(R u56 Z2646 56),(R Z7251 u98 98),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3615⟩,⟨⟨(R Z1038 u88 88),(R (R Z5274 u15 15) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6504 u28 28) u92 92),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7560 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4306,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1384 u28 28),Z5501,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),Z6723,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3084,Z7776,Z3084,Z3084⟩⟩,⟨⟨Z459,Z4684,Z459,Z459⟩,⟨(R u29 Z1564 29),Z5994,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R Z7008 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3335⟩,⟨⟨Z908,(R (R Z5207 u15 15) u79 79),Z908,Z908⟩,⟨Z1851,Z6202,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R (R Z7345 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩,⟨⟨(R u24 Z1107 24),(R (R Z5311 u15 15) u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2121 109),(R Z6536 u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2947,Z7606,Z2947,Z2947⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4202 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z5358,Z1193,Z1193⟩,⟨Z2209,Z6578,Z2209,Z2209⟩,⟨(R u106 Z2992 106),(R (R (R Z7704 u28 28) u64 64) u92 92),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z265,Z4378,Z265,Z265⟩,⟨(R u29 Z1476 29),Z5602,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),(R (R Z6831 u28 28) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3195,Z7833,Z3195,Z3195⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5063 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R (R (R Z7127 u28 28) u64 64) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3452⟩,⟨⟨Z967,(R (R Z5233 u15 15) u79 79),Z967,Z967⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨Z2778,(R Z7382 u64 64),Z2778,Z2778⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4220 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,Z5406,Z1254,Z1254⟩,⟨Z2247,Z6614,Z2247,Z2247⟩,⟨Z3031,(R (R (R Z7726 u28 28) u64 64) u92 92),Z3031,Z3031⟩⟩,⟨⟨Z290,Z4464,Z290,Z290⟩,⟨(R u93 Z1497 93),Z5720,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z6851,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3254⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5102,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1814 u103 103),Z6094,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z7180,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3546⟩,⟨⟨(R u24 Z995 24),(R (R Z5255 u15 15) u79 79),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1976 u98 98),Z6430,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u39 Z2804 39),(R Z7522 u98 98),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4251 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,Z5461,Z1353,Z1353⟩,⟨Z2285,Z6666,Z2285,Z2285⟩,⟨Z3052,(R Z7748 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4582,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1529 93),Z5954,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2476 80),Z6952,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5186,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1831,Z6150,Z1831,Z1831⟩,⟨Z2663,Z7266,Z2663,Z2663⟩,Z3620⟩,⟨⟨Z1042,(R (R Z5280 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u56 Z2042 56),(R (R Z6512 u28 28) u92 92),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2852 56),(R (R Z7582 u28 28) u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4318,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1402,Z5531,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z6751,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3092,(R Z7786 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z491,Z4700,Z491,Z491⟩,⟨(R u93 Z1581 93),Z6002,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z7012,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3351⟩,⟨⟨Z923,(R (R Z5211 u15 15) u79 79),Z923,Z923⟩,⟨Z1861,Z6226,Z1861,Z1861⟩,⟨(R u113 Z2714 113),(R (R Z7349 u28 28) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3682⟩,⟨⟨Z1128,Z5318,Z1128,Z1128⟩,⟨(R u106 Z2172 106),(R Z6544 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2970 u42 42),Z7615,(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4186,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1144 u88 88),Z5328,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z6554 u98 98),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2979,(R (R (R Z7689 u28 28) u92 92) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z200 1),Z4328,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1408 u92 92),Z5572,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z6768 u28 28) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7802 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u106 Z504 106),Z4722,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z7042 u28 28) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩,⟨⟨Z928,(R (R Z5219 u15 15) u79 79),Z928,Z928⟩,⟨(R Z1866 u98 98),Z6258,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2734,(R Z7354 u98 98),Z2734,Z2734⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4208 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u88 88),Z5376,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2223,Z6588,Z2223,Z2223⟩,⟨Z3006,(R (R (R Z7711 u28 28) u64 64) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u72 Z275 72),Z4402,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1486 93),Z5642,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z6838 u28 28) u64 64) u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3208⟩,⟨⟨(R u12 Z567 12),(R (R Z5071 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1736 u42 42),Z6066,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2553 113),(R (R Z7136 u64 64) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩,⟨⟨Z972,(R (R Z5238 u15 15) u79 79),Z972,Z972⟩,⟨Z1945,Z6384,Z1945,Z1945⟩,⟨(R Z2783 u120 120),(R (R Z7490 u28 28) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4234 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),Z5433,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2260 12),(R Z6628 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3038,(R Z7733 u98 98),Z3038,Z3038⟩⟩,⟨⟨Z300,Z4520,Z300,Z300⟩,⟨(R u29 Z1502 29),Z5774,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6859,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨(R Z695 u16 16),Z5125,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1820,Z6118,Z1820,Z1820⟩,⟨(R u113 Z2613 113),(R (R Z7240 u28 28) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3569⟩,⟨⟨(R u24 Z1008 24),(R (R Z5262 u15 15) u79 79),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u39 Z1998 39),(R Z6446 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2835 u120 120),Z7533,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4260,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z5471,Z1358,Z1358⟩,⟨(R u45 Z2305 45),Z6680,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7758 u64 64) u98 98),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4604,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1534 93),Z5974,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2481 80),(R (R (R Z6991 u28 28) u64 64) u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5197 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,Z6178,Z1836,Z1836⟩,⟨Z2674,Z7315,Z2674,Z2674⟩,Z3641⟩,⟨⟨(R u93 Z1082 93),(R (R Z5300 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u72 Z2071 72),(R (R Z6522 u28 28) u92 92),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2895 49),(R Z7588 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4124 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4192 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,Z5335,Z1148,Z1148⟩,⟨(R u106 (R Z2188 u98 98) 106),(R (R Z6566 u64 64) u98 98),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2985,(R (R (R Z7693 u28 28) u92 92) u98 98),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,Z5578,Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R Z6805 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7808,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z515 12),Z4732,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6024,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R (R Z7084 u28 28) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3384⟩,⟨⟨Z932,(R (R Z5223 u15 15) u79 79),Z932,Z932⟩,⟨(R Z1870 u98 98),Z6288,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u56 Z2749 56),Z7364,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4212 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1206 24),Z5381,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2236,(R Z6600 u64 64),Z2236,Z2236⟩,⟨Z3012,(R (R (R Z7717 u28 28) u64 64) u92 92),Z3012,Z3012⟩⟩,⟨⟨Z283,Z4418,Z283,Z283⟩,⟨(R u93 Z1490 93),Z5652,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6842 u98 98),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5083,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u39 Z1783 39),Z6080,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),Z7148,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3496⟩,⟨⟨Z984,(R (R Z5245 u15 15) u79 79),Z984,Z984⟩,⟨Z1960,(R Z6410 u98 98),Z1960,Z1960⟩,⟨Z2787,(R (R Z7514 u28 28) u92 92),Z2787,Z2787⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4242 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z5440,Z1307,Z1307⟩,⟨(R u106 Z2270 106),Z6648,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3045,(R (R Z7740 u64 64) u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z332 72),Z4542,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1506 29),Z5804,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2468 80),(R Z6868 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3296⟩,⟨⟨(R u80 Z712 80),Z5143,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1824,(R Z6130 u98 98),Z1824,Z1824⟩,⟨(R u113 Z2617 113),(R (R (R Z7247 u28 28) u64 64) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3596⟩,⟨⟨Z1031,(R (R Z5267 u15 15) u79 79),Z1031,Z1031⟩,⟨Z2030,(R (R Z6498 u28 28) u92 92),Z2030,Z2030⟩,⟨(R Z2839 u103 103),Z7547,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3879⟩⟩,⟨⟨⟨Z141,Z4280,Z141,Z141⟩,⟨Z1380,Z5494,Z1380,Z1380⟩,⟨(R u109 Z2315 109),(R Z6700 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3079,Z7771,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z441 65),Z4620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),(R (R Z5988 u28 28) u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z7001,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩,⟨⟨Z905,(R (R Z5203 u15 15) u79 79),Z905,Z905⟩,⟨Z1844,(R (R Z6192 u28 28) u92 92),Z1844,Z1844⟩,⟨Z2678,Z7328,Z2678,Z2678⟩,Z3649⟩,⟨⟨Z1095,(R (R Z5305 u15 15) u79 79),Z1095,Z1095⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2939 113),Z7597,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4198 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,Z5347,Z1161,Z1161⟩,⟨Z2199,Z6572,Z2199,Z2199⟩,⟨(R u106 Z2989 106),(R (R Z7699 u28 28) u92 92),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z255,Z4364,Z255,Z255⟩,⟨(R u29 Z1472 29),Z5586,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6811,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3181 u64 64),(R Z7822 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5060 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6032,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7106 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3434⟩,⟨⟨Z959,(R (R Z5229 u15 15) u79 79),Z959,Z959⟩,⟨(R u109 Z1906 109),(R (R Z6360 u28 28) u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R Z7376 u64 64),Z2769,Z2769⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4217 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5388,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2240,Z6608,Z2240,Z2240⟩,⟨Z3026,(R (R Z7723 u28 28) u92 92),Z3026,Z3026⟩⟩,⟨⟨(R u72 Z287 72),Z4436,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1494 93),Z5714,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6848,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3242⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5092,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1811,Z6088,Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R Z7162 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3505⟩,⟨⟨Z989,(R (R Z5249 u15 15) u79 79),Z989,Z989⟩,⟨(R Z1973 u98 98),Z6422,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u56 Z2796 56),(R (R Z7519 u28 28) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4247 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1333 u28 28),Z5455,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2279 106),Z6656,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3049,(R Z7744 u98 98),Z3049,Z3049⟩⟩,⟨⟨(R u72 Z383 72),Z4556,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1510 29),Z5856,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2472,(R (R Z6921 u28 28) u92 92),Z2472,Z2472⟩,Z3309⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5162,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1828,Z6142,Z1828,Z1828⟩,⟨(R u56 Z2647 56),Z7257,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3617⟩,⟨⟨(R Z1039 u92 92),(R (R Z5275 u15 15) u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u39 Z2035 39),(R (R Z6506 u28 28) u92 92),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2846 56),(R Z7563 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4310,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1385 u28 28),Z5508,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2319 109),(R Z6738 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3086,Z7777,Z3086,Z3086⟩⟩,⟨⟨(R u12 Z460 12),Z4686,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1566 29),Z5996,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z7009,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3337⟩,⟨⟨Z920,(R (R Z5208 u15 15) u79 79),Z920,Z920⟩,⟨Z1852,Z6206,Z1852,Z1852⟩,⟨(R u49 Z2694 49),(R (R Z7346 u28 28) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3677⟩,⟨⟨(R u24 Z1108 24),(R (R Z5312 u15 15) u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2122 109),(R Z6538 u98 98),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2957,Z7608,Z2957,Z2957⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4203 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1195 u88 88),Z5361,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,⟨Z2994,(R (R Z7705 u28 28) u92 92),Z2994,Z2994⟩⟩,⟨⟨Z266,Z4382,Z266,Z266⟩,⟨(R u29 Z1477 29),Z5603,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6832 u28 28) u92 92),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3198,(R Z7836 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5064 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6052,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7128 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3454⟩,⟨⟨Z968,(R (R Z5234 u15 15) u79 79),Z968,Z968⟩,⟨Z1936,Z6374,Z1936,Z1936⟩,⟨Z2779,(R Z7387 u64 64),Z2779,Z2779⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4230 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),Z5409,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2248,Z6616,Z2248,Z2248⟩,⟨Z3032,(R (R Z7727 u28 28) u92 92),Z3032,Z3032⟩⟩,⟨⟨Z291,Z4468,Z291,Z291⟩,⟨(R u93 Z1498 93),Z5723,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6855 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3258⟩,⟨⟨Z671,Z5112,Z671,Z671⟩,⟨Z1815,(R Z6100 u64 64),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z7204 u28 28) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3547⟩,⟨⟨(R u24 Z996 24),(R (R Z5256 u15 15) u79 79),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u39 Z1983 39),Z6434,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2807 39),(R Z7524 u98 98),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4252 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1354 u92 92),Z5463,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2293 u76 76),Z6668,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3054,(R Z7749 u98 98),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4584,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1530 93),Z5956,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2477 80),(R Z6958 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5193 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1832,Z6154,Z1832,Z1832⟩,⟨Z2664,(R Z7271 u64 64),Z2664,Z2664⟩,Z3632⟩,⟨⟨Z1065,(R (R Z5282 u15 15) u79 79),Z1065,Z1065⟩,⟨(R u56 Z2044 56),(R (R Z6514 u28 28) u92 92),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7583 u28 28) u92 92),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3938⟩⟩,⟨⟨⟨Z183,Z4320,Z183,Z183⟩,⟨Z1403,Z5537,Z1403,Z1403⟩,⟨(R u109 Z2323 109),(R (R Z6753 u28 28) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3095,(R Z7790 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u106 Z492 106),Z4702,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1583 93),Z6004,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),(R Z7015 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3352⟩,⟨⟨Z924,(R (R Z5212 u15 15) u79 79),Z924,Z924⟩,⟨Z1862,Z6242,Z1862,Z1862⟩,⟨(R u113 Z2719 113),(R (R Z7350 u28 28) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3684⟩,⟨⟨Z1139,Z5321,Z1139,Z1139⟩,⟨(R u106 Z2174 106),(R Z6546 u98 98),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2973,(R Z7617 u64 64),Z2973,Z2973⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4188,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1145 u88 88),Z5329,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2185 106),(R Z6556 u98 98),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2982 106),(R (R (R Z7690 u28 28) u92 92) u98 98),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u1 Z201 1),Z4332,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1409 u92 92),Z5574,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2329,Z6771,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7803,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u106 Z505 106),Z4724,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6014,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z7055,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩,⟨⟨Z929,(R (R Z5220 u15 15) u79 79),Z929,Z929⟩,⟨(R Z1867 u98 98),Z6262,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2736 56),(R Z7356 u98 98),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4209 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,Z5377,Z1200,Z1200⟩,⟨Z2224,Z6590,Z2224,Z2224⟩,⟨Z3007,(R (R Z7712 u28 28) u92 92),Z3007,Z3007⟩⟩,⟨⟨(R u72 Z276 72),Z4404,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1487 93),Z5644,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R Z6839 u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3209⟩,⟨⟨(R u12 Z569 12),(R (R Z5072 u15 15) u79 79),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1737 u42 42),Z6070,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2555 113),Z7137,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3489⟩,⟨⟨Z979,(R (R Z5241 u15 15) u79 79),Z979,Z979⟩,⟨Z1946,Z6386,Z1946,Z1946⟩,⟨(R Z2784 u120 120),Z7494,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4235 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z5434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2261 12),Z6630,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3042,(R Z7734 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R u39 Z316 39),Z4530,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u29 Z1503 29),Z5776,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6862 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3291⟩,⟨⟨(R u80 Z708 80),Z5138,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1821,Z6120,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R (R Z7241 u28 28) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3572⟩,⟨⟨Z1018,(R (R Z5263 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u39 Z1999 39),(R Z6448 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7534,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4262,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1359 u92 92),Z5476,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2312 45),(R Z6688 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7762 u64 64) u98 98),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4612,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),Z5978,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2482,(R Z6993 u98 98),Z2482,Z2482⟩,Z3320⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5198 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z6182,Z1837,Z1837⟩,⟨(R Z2675 u120 120),(R Z7319 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3642⟩,⟨⟨(R u93 Z1083 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u72 Z2074 72),(R (R Z6524 u28 28) u92 92),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2921 113),(R Z7589 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4194 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1154 24),Z5338,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2189,(R (R Z6567 u64 64) u98 98),Z2189,Z2189⟩,⟨(R u106 Z2986 106),(R (R (R (R Z7696 u28 28) u64 64) u92 92) u98 98),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4352,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1468 29),Z5579,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R (R Z6807 u28 28) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R Z7811 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z5057 u15 15) u79 79),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1659,(R Z6026 u64 64),Z1659,Z1659⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3385⟩,⟨⟨Z933,(R (R Z5224 u15 15) u79 79),Z933,Z933⟩,⟨Z1871,(R Z6290 u64 64),Z1871,Z1871⟩,⟨(R u56 Z2750 56),(R Z7369 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4214 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5384,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2237,Z6602,Z2237,Z2237⟩,⟨Z3016,(R (R Z7718 u28 28) u92 92),Z3016,Z3016⟩⟩,⟨⟨(R u72 Z284 72),Z4420,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1491 93),Z5701,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R Z6843 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5085,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z7151 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3498⟩,⟨⟨Z985,(R (R Z5246 u15 15) u79 79),Z985,Z985⟩,⟨Z1966,(R Z6412 u98 98),Z1966,Z1966⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7515 u28 28) u92 92),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4243 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,Z5443,Z1327,Z1327⟩,⟨(R u106 Z2271 106),(R Z6650 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3046,(R Z7741 u98 98),Z3046,Z3046⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4546,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1507 29),Z5809,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2469,Z6869,Z2469,Z2469⟩,Z3297⟩,⟨⟨Z722,Z5156,Z722,Z722⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨Z2628,(R Z7248 u98 98),Z2628,Z2628⟩,Z3613⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5268 u15 15) u79 79),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u39 Z2031 39),(R (R Z6500 u28 28) u92 92),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2841 56),(R Z7551 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4294,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1382 u28 28),Z5496,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),(R Z6712 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,Z7772,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1555 29),(R Z5990 u98 98),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z7002,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3331⟩,⟨⟨Z906,(R (R Z5205 u15 15) u79 79),Z906,Z906⟩,⟨Z1849,(R Z6194 u98 98),Z1849,Z1849⟩,⟨(R Z2679 u120 120),(R Z7331 u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3656⟩,⟨⟨(R u24 Z1096 24),(R (R Z5306 u15 15) u79 79),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z6532 u28 28) u64 64) u92 92),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2942,Z7598,Z2942,Z2942⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4199 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z5349,Z1167,Z1167⟩,⟨Z2203,Z6574,Z2203,Z2203⟩,⟨Z2990,(R (R Z7700 u28 28) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z256,Z4368,Z256,Z256⟩,⟨(R u29 Z1473 29),Z5598,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6829 u28 28) u92 92) u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),(R Z7826 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z554,(R (R Z5061 u15 15) u79 79),Z554,Z554⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6046,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7120 u28 28) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3437⟩,⟨⟨Z960,(R (R Z5230 u15 15) u79 79),Z960,Z960⟩,⟨(R u109 Z1917 109),(R Z6362 u98 98),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z7378,Z2770,Z2770⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4218 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5389,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2241,Z6610,Z2241,Z2241⟩,⟨Z3029,(R (R Z7724 u28 28) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u72 Z288 72),Z4446,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1495 93),Z5715,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6849,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3243⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5093,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1812 u103 103),Z6090,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7169 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3506⟩,⟨⟨(R u24 Z990 24),(R (R Z5252 u15 15) u79 79),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1974,Z6426,Z1974,Z1974⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7520 u28 28) u92 92),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4248 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨(R u106 Z2280 106),Z6658,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3050,(R Z7746 u98 98),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4568,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1527 93),Z5866,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R (R Z6948 u28 28) u92 92),Z2473,Z2473⟩,(R Z3311 u120 120)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5163,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1829,Z6146,Z1829,Z1829⟩,⟨Z2652,Z7259,Z2652,Z2652⟩,Z3618⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5276 u15 15) u79 79),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6508 u28 28) u92 92),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7580 u28 28) u92 92),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3884⟩⟩,⟨⟨⟨Z177,Z4314,Z177,Z177⟩,⟨Z1400,Z5519,Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z6740,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,Z7778,Z3089,Z3089⟩⟩,⟨⟨(R u12 Z470 12),Z4688,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1568 29),Z5998,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z7010,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3339⟩,⟨⟨Z921,(R (R Z5209 u15 15) u79 79),Z921,Z921⟩,⟨Z1853,Z6210,Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R (R Z7347 u28 28) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3679⟩,⟨⟨(R u24 Z1111 24),Z5313,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u106 Z2165 106),(R Z6540 u98 98),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2959,(R Z7611 u64 64),Z2959,Z2959⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4204 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u88 88),Z5362,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2214,Z6582,Z2214,Z2214⟩,⟨Z2999,(R (R Z7706 u28 28) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z267,Z4384,Z267,Z267⟩,⟨(R u29 Z1483 29),Z5619,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6833 u28 28) u92 92),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3205,(R Z7839 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5067 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R Z1733 u42 42),(R (R Z6058 u28 28) u92 92),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2549 113),(R Z7129 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3455⟩,⟨⟨Z969,(R (R Z5235 u15 15) u79 79),Z969,Z969⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨Z2780,(R Z7391 u64 64),Z2780,Z2780⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4231 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5410,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2249 12),Z6618,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3034,(R (R Z7728 u28 28) u92 92),Z3034,Z3034⟩⟩,⟨⟨Z292,Z4490,Z292,Z292⟩,⟨(R u93 Z1499 93),Z5738,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6856,Z2435,Z2435⟩,Z3259⟩,⟨⟨(R Z692 u16 16),Z5113,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1817 u103 103),Z6102,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7216 u28 28) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3563⟩,⟨⟨Z999,(R (R Z5257 u15 15) u79 79),Z999,Z999⟩,⟨(R u39 Z1984 39),Z6436,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2828,(R Z7525 u98 98),Z2828,Z2828⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4254,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1355 u92 92),Z5464,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2297 45),(R Z6672 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3055,(R Z7750 u98 98),Z3055,Z3055⟩⟩,⟨⟨(R u72 Z392 72),Z4587,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1531 93),Z5958,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2478,(R (R (R Z6982 u28 28) u92 92) u98 98),Z2478,Z2478⟩,(R Z3316 u120 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5194 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,Z6156,Z1833,Z1833⟩,⟨Z2668,(R Z7282 u64 64),Z2668,Z2668⟩,Z3633⟩,⟨⟨(R u93 Z1070 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u56 Z2047 56),(R (R Z6516 u28 28) u92 92),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7584 u28 28) u92 92),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3963⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4322,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1404,Z5548,Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z6754 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3101 u92 92),Z7797,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u106 Z495 106),Z4704,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1590 93),Z6006,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7017,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3353⟩,⟨⟨Z925,(R (R Z5213 u15 15) u79 79),Z925,Z925⟩,⟨Z1863,(R (R Z6250 u28 28) u92 92),Z1863,Z1863⟩,⟨(R u113 Z2720 113),(R (R Z7351 u28 28) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩,⟨⟨Z1140,Z5322,Z1140,Z1140⟩,⟨(R u106 Z2175 106),(R Z6548 u98 98),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2975 106),(R Z7626 u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4168⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31718 ok31718)
