import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s28590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087653934) (lf 57349) (lf 57349)) (node (lf 11142328850567594852366) (lf 7379481342685233922078) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871693) (lf 8560027915313891016712) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 1107986671322398776) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 900799099506311300) (lf 107214061289518) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730988573316399126) (lf 8855446057362144362542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 140746884251660) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577872054) (lf 1153055660998295662) (lf 16577872054) (lf 16577872054))) (node (node (lf 79724123619464) (lf 95667175669776) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 761933) (lf 9002749780780306956310) (lf 761933) (lf 761933)) (lf 3359007)) (node (node (lf 1466531) (lf 11677646894) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 16510050422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369543845) (lf 17181229094) (lf 15369543845) (lf 15369543845)) (lf 3359067))) (node (node (node (lf 1597579) (lf 704579) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 7379481350381815316524) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 7231952413996934955016) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946257) (lf 972885277557784644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3020005381) (lf 918839882200670272) (lf 3020005381) (lf 3020005381)) (node (lf 9076653869361651826838) (lf 1008906378532274230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 118756785979406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1693418338862694456)) (node (node (lf 117110136283283) (lf 9297933711458680799248) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243487) (lf 698140415546802196) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 7969885235038023893014) (lf 6375989279) (lf 6375989279)) (lf 3522863)) (node (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 1130538759554515012) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 135252279214136) (lf 15503777959) (lf 15503777959)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 878300893987373086) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 1080958476085805100) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 9076689871766028861448) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753663525096) (lf 8707836089169320017990) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 25840603766799) (lf 1135017070347386952) (lf 25840603766799) (lf 25840603766799)) (node (lf 516157) (lf 1080973869248593992) (lf 516157) (lf 516157)) (node (lf 15034163412) (lf 9076770939857856561166) (lf 15034163412) (lf 15034163412)) (lf 210014640652382)) (node (node (lf 86871553228934) (lf 94568603549726) (lf 86871553228934) (lf 86871553228934)) (node (lf 140750441922748) (lf 11007123492) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 127554355527716) (lf 1892581) (lf 1892581)) (lf 3227973)) (node (node (lf 1400875) (lf 13422411848) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 138005219033168) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 15570108496) (lf 15906726091) (lf 15906726091)) (lf 3359103))) (node (node (node (lf 10134560903) (lf 900814488306475052) (lf 10134560903) (lf 10134560903)) (node (lf 134702322458773) (lf 900815588220796974) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 8781289767206029213708) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 140753326932048) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 711647915559436422) (lf 131954482479182) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466539) (lf 1135039055815114838) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1062930883168305172) (lf 2056415) (lf 2056415)) (lf 3449251)) (node (node (lf 999903581552459926) (lf 105564659515436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115943859833552900) (lf 13154607172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1153030367264423972) (lf 1876069) (lf 1876069)) (lf 3539279)) (node (node (lf 130303739125901) (lf 16912449614) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 140754334695542) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 134156257230956) (lf 139104127639757) (lf 139104127639757)) (lf 918841536031588368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886237248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 8264952079822667284510) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464516) (lf 8560036922513145774088) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856700463) (lf 9076770962947600744504) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 109960827576452) (lf 1135002771931029550) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015777091751) (lf 1135006070466002996) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 6051207674188580175886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913385)) (node (node (lf 9731948680) (lf 109960827043856) (lf 9731948680) (lf 9731948680)) (node (lf 16980123837) (lf 10403020812) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 107762206408726) (lf 16980386013) (lf 16980386013)) (lf 3178785)) (node (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 1130511270958104632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 8560262118987189125158) (lf 7449927719) (lf 7449927719)) (lf 3490139))) (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 810742496161595436) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929432590) (lf 9076626821371245559816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657386792662171752) (lf 140750642348100) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 112711552835723) (lf 105558888177728) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825655861) (lf 1080969471202017344) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 1153022669206519822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056435)) (node (node (lf 116560313360530) (lf 7822230214356251344912) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953575599) (lf 1130504671472320532) (lf 12953575599) (lf 12953575599)) (node (lf 6510288977) (lf 8560262110191096102934) (lf 6510288977) (lf 6510288977)) (lf 3424567)) (node (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1044943975603830854) (lf 48933166964745) (lf 48933166964745)) (node (lf 925801) (lf 127556503011396) (lf 925801) (lf 925801)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 918821190502998046) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 7379508373079091216430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418129) (lf 1107960283043332104) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662547) (lf 9076843028238220197958) (lf 16443662547) (lf 16443662547))) (node (node (lf 43433863667727) (lf 954875276826345539) (lf 43433863667727) (lf 43433863667727)) (node (lf 516139) (lf 1080976068271784012) (lf 516139) (lf 516139)) (node (lf 761939) (lf 1153003977911222292) (lf 761939) (lf 761939)) (lf 1720439936224313406)) (node (node (lf 819742003734659206) (lf 105563719991326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 581699) (lf 1044925283906158628) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 135250937036836) (lf 1876131) (lf 1876131)) (lf 3162439)) (node (node (lf 15772000427) (lf 131954818023496) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 1130537661385048152) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 16509747280) (lf 1941613) (lf 1941613)) (lf 3473791))) (node (node (node (lf 11208351879) (lf 954870334929666092) (lf 11208351879) (lf 11208351879)) (node (lf 9002839869819446395028) (lf 7822338317239982850094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 101164465455116) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513980596) (lf 140753863868496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 783713206178758790) (lf 116561319477332) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056363) (lf 10402988040) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 1153051256911921172) (lf 1728667) (lf 1728667)) (lf 3383707)) (node (node (lf 532511) (lf 116559775957036) (lf 532511) (lf 532511)) (node (lf 125908377215173) (lf 1269840) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 9003074047650059616292) (lf 7315693637) (lf 7315693637)) (lf 3260753)) (node (node (lf 846771849111306380) (lf 138552693194836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1053954476615417994) (lf 8707493781512778776584) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823917) (lf 135255903092846) (lf 132507057823917) (lf 132507057823917)) (lf 79170609111056)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 9297978755151535980574) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 9127460872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436268774) (lf 9003083065844430651448) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13624254603) (lf 107214464008244) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669463) (lf 8265006136212335362102) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 7305649321597894688782) (lf 48934106587207) (lf 48934106587207)) (lf 7986815033)) (node (node (lf 10134659219) (lf 9664380944) (lf 10134659219) (lf 10134659219)) (node (lf 1135012671898681516) (lf 10403037198) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1826911) (lf 127553416003606) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 1026915284114751620) (lf 12080234548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 1130538758749208632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 107764488110136) (lf 16577798375) (lf 16577798375)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 16107724912) (lf 4630618117) (lf 4630618117)) (node (lf 16308953267) (lf 864785691690139692) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434573) (lf 8560172030501967134728) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107241) (lf 1153051260133146692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552835717) (lf 918844288233209928) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362543157) (lf 1135012667535835200) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 7969885230639977381902) (lf 5973401685) (lf 5973401685)) (lf 1711436585663037500)) (node (node (lf 47832447049751) (lf 900799095546380304) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 10403102742) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 6789149506826970382372) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3350935)) (node (node (lf 7046750245) (lf 112163071557696) (lf 7046750245) (lf 7046750245)) (node (lf 44535120437257) (lf 1130534361642156102) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 13288210502) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 954849988058832926) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 819750794927980590) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553310987325458780586000) (lf 9076770936559321677832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 1153056757825585222) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723245044590043142) (lf 1135019264605519939) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1548467) (lf 8855446073854818779212) (lf 1548467) (lf 1548467)) (node (lf 1558297154291384394) (lf 127553281785876) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 141303419248833)) (node (node (lf 172045) (lf 116558836432926) (lf 172045) (lf 172045)) (node (lf 1630403) (lf 16845684774) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 9076626836764408348708) (lf 1892515) (lf 1892515)) (lf 3342663)) (node (node (lf 1417261) (lf 13690912844) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 1130534363923857512) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 135254426697816) (lf 68727060930637) (lf 68727060930637)) (lf 878288798419763216))) (node (node (node (lf 13356032135) (lf 1080971124496269356) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796967) (lf 95663283617838) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 130851279847436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1153049062452035672) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898509) (lf 1135023662652096579) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575925) (lf 891797947497889800) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 6125057705276382412822) (lf 6510321749) (lf 6510321749)) (lf 3326217)) (node (node (lf 532497) (lf 138550008840236) (lf 532497) (lf 532497)) (node (lf 8412670172896167502018) (lf 15570526312) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 108862791794726) (lf 16443580645) (lf 16443580645)) (lf 3539285)) (node (node (lf 8707709974640019669132) (lf 131956428636256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 82472499068936) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 7305793459875714990136) (lf 139104127590605) (lf 139104127590605)) (lf 1134986279256612880)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (node (lf 1071952929991475342) (lf 1080950779504345118) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806791) (lf 130851011411976) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436235950) (lf 7969885260326791331908) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1155085) (lf 107214598225974) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 8265060179407863906358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 9076536752677232869390) (lf 65426781003847) (lf 65426781003847)) (lf 7852466233)) (node (node (lf 14161207443) (lf 7084261372214724771856) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 85221681266702) (lf 532543) (lf 532543)) (node (lf 6376054863) (lf 17181098006) (lf 6376054863) (lf 6376054863)) (lf 3359023)) (node (node (lf 3691372583) (lf 131953475846196) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453701) (lf 138001863278660) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 127555697705016) (lf 16040911047) (lf 16040911047)) (lf 3195235))) (node (node (node (lf 10000343173) (lf 774706001822973982) (lf 10000343173) (lf 10000343173)) (node (lf 31339638579237) (lf 94563771990060) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523123217) (lf 891787498379329544) (lf 44535523123217) (lf 44535523123217)) (node (lf 1153054011731837160) (lf 1071965570347958342) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 918828891648401546) (lf 109956934729795) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105565532897460) (lf 109956934778952) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 1071934784022380558) (lf 5973385289) (lf 5973385289)) (lf 141304224719085)) (node (node (lf 10256777044239291965446) (lf 9298077826646756917264) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 141300197728441) (lf 972862741730230294) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589668568) (lf 107763145932836) (lf 140752589668568) (lf 140752589668568)) (lf 3522881)) (node (node (lf 3825508361) (lf 123158187999296) (lf 3825508361) (lf 3825508361)) (node (lf 57730333810761) (lf 138004547862608) (lf 57730333810761) (lf 57730333810761)) (node (lf 131957033582792) (lf 130855172161606) (lf 131957033582792) (lf 131957033582792)) (lf 3441021))) (node (node (node (lf 2617434119) (lf 1134993975838007326) (lf 2617434119) (lf 2617434119)) (node (lf 134702859493557) (lf 7379562416274619760686) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901350691461164236816) (lf 9003074032256896827400) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7852433461) (lf 1062977062656868432) (lf 7852433461) (lf 7852433461))) (node (node (lf 96216999387271) (lf 5772001347) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564851) (lf 138546787303502) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 9002839851673342902292) (lf 2056413) (lf 2056413)) (lf 1157563658807279808)) (node (node (lf 10551960982613777367054) (lf 138549069316126) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943860034904130) (lf 1130538757541249062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 8560181053094384680996) (lf 1990851) (lf 1990851)) (lf 3490125)) (node (node (lf 11068532865973856059404) (lf 14227767374) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044945627757707400) (lf 1130538762373087342) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 134155988795496) (lf 68726792233005) (lf 68726792233005)) (lf 864770297789153296))) (node (node (node (lf 9740205138888510980100) (lf 900827139535339566) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93696104730989123407855654) (lf 954858784286212142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 8707754992490189996044) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 1153052362060709992) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361882121) (lf 1135039055815114819) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074925) (lf 1130522262853320712) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 7305649325995941199894) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 319523) (lf 109962840309806) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 15973179502) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 129753513033766) (lf 15906676933) (lf 15906676933)) (lf 3473751)) (node (node (lf 61026049777679) (lf 6715389548831227346974) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 6125057697579801018376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167084) (lf 9076689898154307928120) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 13087522846))))) (node (node (node (node (node (lf 90117) (lf 12080930868) (lf 90117) (lf 90117)) (node (lf 11142328850567594819598) (lf 783713201815928862) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 91268592222216) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 140749837041720) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 954858784151855150) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107957927) (lf 8264961099116549947444) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 9003074034455920082956) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 1153056760509939822) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 79724123619464) (lf 98965710602256) (lf 79724123619464) (lf 79724123619464)) (node (lf 1024061) (lf 1130537656016338952) (lf 1024061) (lf 1024061)) (node (lf 1024093) (lf 9076536757075279380502) (lf 1024093) (lf 1024093)) (lf 3408159)) (node (node (lf 1351717) (lf 123156980039726) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 16846340214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 8560118003799113007142) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 1335443) (lf 1597526) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 783720898397323308) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 7305739390291907379208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 1044942872669454404) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5167751181) (lf 105558351306816) (lf 5167751181) (lf 5167751181)) (node (lf 9076653868811560468630) (lf 1080963973643943990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 127552879132686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693418338057388088)) (node (node (lf 117110136283269) (lf 7379481334988652527632) (lf 117110136283269) (lf 117110136283269)) (node (lf 516143) (lf 1130493676355878932) (lf 516143) (lf 516143)) (node (lf 778271) (lf 8560181045397803286550) (lf 778271) (lf 778271)) (lf 3375413)) (node (node (lf 819750800901554310) (lf 12214452278) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 140754334285892) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 17181376568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 819741998096760862) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 8855446056262632734764) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418185) (lf 972852292208951304) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986913395) (lf 8781623065464292442182) (lf 7986913395) (lf 7986913395))) (node (node (lf 43432789811215) (lf 112161125417036) (lf 43432789811215) (lf 43432789811215)) (node (lf 499763) (lf 1135017065582346312) (lf 499763) (lf 499763)) (node (lf 14564360392) (lf 9076870019049658892302) (lf 14564360392) (lf 14564360392)) (lf 210014640652350)) (node (node (lf 100066162565266) (lf 95668115193886) (lf 100066162565266) (lf 100066162565266)) (node (lf 140750441922744) (lf 16845668388) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 129753378816036) (lf 1925349) (lf 1925349)) (lf 3260741)) (node (node (lf 3154485291) (lf 116561655005256) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 1044953871208480856) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 15838576720) (lf 15906726059) (lf 15906726059)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 900827139401121836) (lf 11208302727) (lf 11208302727)) (node (lf 6936804533563976614036) (lf 900815588757667886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 9076437672385918910476) (lf 16309182611) (lf 16309182611)) (node (lf 139104664330421) (lf 1099009158747635792) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783705509597364358) (lf 138546787237955) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466523) (lf 9298240000213807661152) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 140747421122580) (lf 1826971) (lf 1826971)) (lf 3482023)) (node (node (lf 999903581552459918) (lf 109962706092076) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747322053) (lf 16845930564) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 8560262117887677497380) (lf 7315726437) (lf 7315726437)) (lf 3178833)) (node (node (lf 103915460010125) (lf 14227783764) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 76974940848136) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 135255768875116) (lf 130307900154029) (lf 130307900154029)) (lf 79170072240144)))) (node (node (node (node (lf 1106053) (lf 12885450816) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 9297969747952281223198) (lf 131403384971407) (lf 131403384971407)) (node (lf 990904631520952460) (lf 101164197019656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 8781695115361749106744) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 1135014320159031342) (lf 1138699) (lf 1138699)) (node (lf 105015777091735) (lf 8265096207105371308084) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 6125057700878335901710) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913369)) (node (node (lf 9731932296) (lf 112159850332176) (lf 9731932296) (lf 9731932296)) (node (lf 12685058221) (lf 16845471756) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 108861718052886) (lf 14832804045) (lf 14832804045)) (lf 3211553)) (node (node (lf 125906229436549) (lf 105565196386356) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520135) (lf 138001057972280) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 9076843010646034153510) (lf 7986798663) (lf 7986798663)) (lf 3539291))) (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644899552838074382) (lf 7305793433487435923464) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662171728) (lf 8560262135479863541828) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 95117487743109) (lf 1080969471201927232) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362543159) (lf 9298113881832055013440) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 7305793436785970806798) (lf 1777753) (lf 1777753)) (lf 2056427)) (node (node (lf 954862087049461892) (lf 9297969740255699828752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 1098963531162615828) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 9076770944255903072278) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1130531063107223622) (lf 57729259986953) (lf 57729259986953)) (node (lf 860233) (lf 129755526299716) (lf 860233) (lf 860233)) (lf 3424633))) (node (node (node (lf 1105927) (lf 918841536971112478) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 810743595673223214) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843385361) (lf 140746615816200) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 8781713137456840015942) (lf 16443662515) (lf 16443662515))) (node (node (lf 81604190059559036492267526) (lf 954875284275494988) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 417835) (lf 1135019264605536332) (lf 417835) (lf 417835)) (node (lf 761931) (lf 90169885884436) (lf 761931) (lf 761931)) (lf 141304224686305)) (node (node (lf 1302683) (lf 109961766567966) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 1130537657895387172) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 17181212708) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 11745452171) (lf 138551887888456) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 1130538760896692312) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712109) (lf 2097232) (lf 62129722712109) (lf 62129722712109)) (lf 3506559))) (node (node (node (lf 13355835527) (lf 94563771899948) (lf 13355835527) (lf 13355835527)) (node (lf 9002857884217955877012) (lf 8265060175009817395246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 108861046964236) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513849524) (lf 140753998102608) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1187857) (lf 1008922877850550356) (lf 1187857) (lf 1187857)) (node (lf 2056347) (lf 16845438984) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 1153052356423565332) (lf 2056395) (lf 2056395)) (lf 3178761)) (node (node (lf 794655) (lf 11543429164) (lf 794655) (lf 794655)) (node (lf 117111478853765) (lf 2056272) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1153055656032239652) (lf 7852564549) (lf 7852564549)) (lf 3375445)) (node (node (lf 1062952877763674276) (lf 15033172054) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 78074452492296) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 17181818990) (lf 139104396091597) (lf 139104396091597)) (lf 107212048089104)))) (node (node (node (node (lf 1597573) (lf 13691805772) (lf 1597573) (lf 1597573)) (node (lf 131404458745999) (lf 8855301933377975222302) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097415308) (lf 118756383326216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796782) (lf 9076897063737167347768) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11476787339) (lf 1135006073083625524) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 900819986267308086) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 8560027918612425900046) (lf 65426915254343) (lf 65426915254343)) (lf 7986683961)) (node (node (lf 12013707411) (lf 123154966773776) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 16845488142) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 129752439291926) (lf 6510338135) (lf 6510338135)) (lf 3391789)) (node (node (lf 1026919682161262724) (lf 116560312827956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035937878814244998) (lf 891820488761327684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 108863999754296) (lf 15638257863) (lf 15638257863)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (node (lf 16308920467) (lf 8855301941074556616748) (lf 16308920467) (lf 16308920467)) (node (lf 44535523155985) (lf 8707745983091911983112) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363565) (lf 972886377069412422) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 774698310208405636) (lf 109964249645128) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 466997) (lf 918844280381472840) (lf 466997) (lf 466997)) (node (lf 6510288983) (lf 8560181040999756775438) (lf 6510288983) (lf 6510288983)) (lf 1711436585662906428)) (node (node (lf 10256632915856606773254) (lf 8265042144118633463824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 16845553686) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 7969741127546529169444) (lf 123709958095064) (lf 123709958095064)) (lf 3375425)) (node (node (lf 3825524745) (lf 12885540928) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745221) (lf 140754334302278) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582820) (lf 118760544075846) (lf 131957033582820) (lf 131957033582820)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 86867190505502) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 7822239238048180518958) (lf 134702591025331) (lf 134702591025331)) (node (lf 101553901283135817486237712) (lf 8707908112678497615880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566579) (lf 1044953867785797712) (lf 8389566579) (lf 8389566579))) (node (node (lf 87420906365067) (lf 1135019269370642508) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548459) (lf 9298167931624653324364) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 134150351650836) (lf 1827037) (lf 1827037)) (lf 141304157569248)) (node (node (lf 1279072875734794252) (lf 10603905054) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1663171) (lf 1130512369261789222) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8560172045895129923620) (lf 1990891) (lf 1990891)) (lf 3375437)) (node (node (lf 59926403915789) (lf 123158993305676) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 1130537662458789992) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 17181638744) (lf 68727060930605) (lf 68727060930605)) (lf 878296495001272336))) (node (node (node (lf 7305658333200028598407) (lf 1135001675037114412) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508519) (lf 1008901980485697582) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 17181016076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 9076897081329353392216) (lf 974951) (lf 974951))) (node (node (lf 44531361898505) (lf 1135023667417153620) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362575917) (lf 1130512367248523272) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 90170020102166) (lf 6510321741) (lf 6510321741)) (lf 3211535)) (node (node (lf 794641) (lf 98967723868206) (lf 794641) (lf 794641)) (node (lf 8412634141899923931268) (lf 16846225512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 11140726822) (lf 15638241477) (lf 15638241477)) (lf 3359063)) (node (node (lf 1062952877763625100) (lf 138553498501216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 7231799291609604079624) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 882806687403638840) (lf 130307497500845) (lf 130307497500845)) (lf 1135014318145765392)))) (node (node (node (node (lf 1597575) (lf 14227767363) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260750) (lf 1008893184392740894) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523106831) (lf 134149546344456) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 8560181070686570725444) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3020038157) (lf 1008906383028650038) (lf 3020038157) (lf 3020038157)) (node (lf 9076653869361651925158) (lf 9298077847537477845046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 91268994875406) (lf 65426781003799) (lf 65426781003799)) (lf 7047159865)) (node (node (lf 7748434236364146507923) (lf 8264852992934283558928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309039) (lf 137998239399950) (lf 4228309039) (lf 4228309039)) (node (lf 778327) (lf 7305793441184017317910) (lf 778327) (lf 778327)) (lf 3408175)) (node (node (lf 56628540203047) (lf 138550545711156) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 1044942876092203076) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 129754720993336) (lf 16040911015) (lf 16040911015)) (lf 3309923))) (node (node (node (lf 11074084997) (lf 878296495940796446) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 1008900880974069804) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192783) (lf 7969885227341442498568) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990184) (lf 1107994367903793222) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828891447050372) (lf 109964249710664) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416630964) (lf 1080973869248528456) (lf 12416630964) (lf 12416630964)) (node (lf 6510288969) (lf 140747018469390) (lf 6510288969) (lf 6510288969)) (lf 9445872513900345000124)) (node (node (lf 100615985488019) (lf 1080943082922950672) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115624304824) (lf 1107970730551590934) (lf 106115624304824) (lf 106115624304824)) (node (lf 140752589652184) (lf 108862657576996) (lf 140752589652184) (lf 140752589652184)) (lf 3547567)) (node (node (lf 7046897701) (lf 131954281152576) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852041) (lf 130852286480464) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957033566408) (lf 135253218738246) (lf 131957033566408) (lf 131957033566408)) (lf 3473789))) (node (node (node (lf 4764917767) (lf 783720904101576748) (lf 4764917767) (lf 4764917767)) (node (lf 101716973625493) (lf 864786791201767470) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1153051256106614792) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1071984262045827152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938927759) (lf 123156241842254) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564843) (lf 1080987063388209230) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1153029266679037972) (lf 1810587) (lf 1810587)) (lf 141303352131776)) (node (node (lf 105014031999119) (lf 95669054717996) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926090784102505085681668) (lf 140754334040102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 8781541981979301953572) (lf 1990819) (lf 1990819)) (lf 3359055)) (node (node (lf 90673421238057828838834188) (lf 704590) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262138234951729288) (lf 1130538762775740532) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091627) (lf 135255500439656) (lf 139104396091627) (lf 139104396091627)) (lf 878307490117713936))) (node (node (node (lf 110510650499207) (lf 918829992434565166) (lf 110510650499207) (lf 110510650499207)) (node (lf 93696104730989123407855638) (lf 9298113871936450363438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237781) (lf 1153030365653811212) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 9076897090125446414440) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 1135039060579942512) (lf 5435957261) (lf 5435957261)) (node (lf 499765) (lf 1044920334828765192) (lf 499765) (lf 499765)) (node (lf 8389369941) (lf 8560027923010472411158) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 1351843) (lf 112161863598126) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 16846274670) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 130853024677926) (lf 15906676901) (lf 15906676901)) (lf 3490135)) (node (node (lf 11142112669538808283150) (lf 774706002561171486) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 90169080578056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 1153030368606601272) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 11544059948))))) (node (node (node (node (node (lf 155653) (lf 12215148598) (lf 155653) (lf 155653)) (node (lf 91277957943849737030778894) (lf 8855220868584682405918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 6789149491433807593480) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 8560262128882793775160) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960357789828) (lf 95663283527726) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 7822284277342989189172) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 1153051256375050252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577773750)) (node (node (lf 79724123619464) (lf 100065222246416) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953559221) (lf 1130538755527983112) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 8560036930209727168534) (lf 15101305045) (lf 15101305045)) (lf 3490079)) (node (node (lf 3557138469) (lf 131953073193006) (lf 3557138469) (lf 3557138469)) (node (lf 98531217785703672605851654) (lf 2097307) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 9076626837863919976486) (lf 7047274567) (lf 7047274567)) (lf 3440987))) (node (node (node (lf 1597587) (lf 15033172003) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 7822203208151649861676) (lf 3557187603) (lf 3557187603)) (node (lf 100948774286038799349235726) (lf 828737103596027912) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 1062957271447371844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95117487743115) (lf 107215269249088) (lf 95117487743115) (lf 95117487743115)) (node (lf 1515577) (lf 8265060184905422045248) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 130851414065166) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1693417238545760312)) (node (node (lf 98966046916740) (lf 783705505234534416) (lf 98966046916740) (lf 98966046916740)) (node (lf 516127) (lf 10403086356) (lf 516127) (lf 516127)) (node (lf 15101321375) (lf 972859988790345750) (lf 15101321375) (lf 15101321375)) (lf 3391797)) (node (node (lf 1035927981531652258) (lf 116560447045686) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 108862053679174) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 108864805060676) (lf 1908841) (lf 1908841)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 864777994370547742) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 9298167914032467279916) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 1044909887320621064) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679251) (lf 9076770970644182138950) (lf 7852679251) (lf 7852679251))) (node (node (lf 43433863553039) (lf 112155421147203) (lf 43433863553039) (lf 43433863553039)) (node (lf 499755) (lf 9298239987019668127816) (lf 499755) (lf 499755)) (node (lf 15034163400) (lf 1153052356020912142) (lf 15034163400) (lf 15034163400)) (lf 210014640521278)) (node (node (lf 100065692762246) (lf 98966650126366) (lf 100065692762246) (lf 100065692762246)) (node (lf 140750441906360) (lf 1130504672546062372) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990885) (lf 130852890460196) (lf 1990885) (lf 1990885)) (lf 3293509)) (node (node (lf 11745468587) (lf 13422477384) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 1130531064315183192) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 15972810832) (lf 16040943787) (lf 16040943787)) (lf 3408255))) (node (node (node (lf 13355786375) (lf 918828892922937388) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 9298059828740921819182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089987672217763986) (lf 1153002877862707212) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 134705544077493) (lf 1108016358136594512) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 783713206245908618) (lf 138551552344142) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2056371) (lf 738675560167014408) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 9002983966861419020308) (lf 1728715) (lf 1728715)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 112161729380396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 13288824902) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1153040262869221412) (lf 7047258181) (lf 7047258181)) (lf 3211601)) (node (node (lf 130304812884133) (lf 123159530176596) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 6789032397843495747592) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091621) (lf 17181802604) (lf 139104396091621) (lf 139104396091621)) (lf 954842291477438480)))) (node (node (node (node (lf 1138821) (lf 13087801408) (lf 1138821) (lf 1138821)) (node (lf 105015105872015) (lf 819741999371829278) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062962225558880396) (lf 107761266884616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 9003056044246666379320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9597722763) (lf 954862087988478004) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 1008905279020646452) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 90169483231246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986913337)) (node (node (lf 1204243) (lf 9664315408) (lf 1204243) (lf 1204243)) (node (lf 16980091061) (lf 1130531059214909452) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 10066984982) (lf 16980353237) (lf 16980353237)) (lf 3277089)) (node (node (lf 810742502000967812) (lf 109963242962996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126457260597442) (lf 1130522266074546232) (lf 126457260597442) (lf 126457260597442)) (node (lf 6912794663) (lf 8781713119864653971494) (lf 6912794663) (lf 6912794663)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 16107462768) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 7084369473998944649260) (lf 16308936883) (lf 16308936883)) (node (lf 44535523156041) (lf 882780299124572168) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657386792662138960) (lf 9076843027138708570180) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112709673787525) (lf 1135012667535679552) (lf 112709673787525) (lf 112709673787525)) (node (lf 466999) (lf 1008911876090413120) (lf 466999) (lf 466999)) (node (lf 53332287348821) (lf 8560172033800502018062) (lf 53332287348821) (lf 53332287348821)) (lf 2072701)) (node (node (lf 116560313360516) (lf 8265006115321614434320) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819292335) (lf 1130537656821645332) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490649) (lf 1153056754604359702) (lf 141302345490649) (lf 141302345490649)) (lf 3391803)) (node (node (lf 3825524773) (lf 138550679928886) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852101) (lf 1130533262130511942) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789404873) (lf 130855037943876) (lf 132506789404873) (lf 132506789404873)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 86866653634590) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593222676) (lf 810743596210094126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192721) (lf 8560262102494514708488) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 1153051260267364422) (lf 16577880275) (lf 16577880275))) (node (node (lf 81605370651179753903570950) (lf 1080976068271767619) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1414164371881738282) (lf 8265096220299510841420) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778323) (lf 8560027921910960783380) (lf 778323) (lf 778323)) (lf 141304224686273)) (node (node (lf 1269907) (lf 112160789856286) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 140754334023716) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 8560118002699601379364) (lf 1990887) (lf 1990887)) (lf 3227975)) (node (node (lf 15772016811) (lf 13690847308) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 140754334449752) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478797) (lf 127557845188696) (lf 68726792478797) (lf 68726792478797)) (lf 3539327))) (node (node (node (lf 11208417415) (lf 107213927137324) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424645268) (lf 8855355985369596788782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 9395896332) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 9003056061838852423768) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9346855575561) (lf 1080980466318344259) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150015983770) (lf 882790748243132424) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1153055654958497812) (lf 1663131) (lf 1663131)) (lf 3211529)) (node (node (lf 4362330129) (lf 123156845821996) (lf 4362330129) (lf 4362330129)) (node (lf 125908377247941) (lf 14496784472) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 101166210285606) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 1062944631225090188) (lf 16107044950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710789) (lf 8559955857719852957704) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 17181868148) (lf 139104396091565) (lf 139104396091565)) (lf 1080943082922860560)))) (node (node (node (node (lf 1138823) (lf 639043) (lf 1138823) (lf 1138823)) (node (lf 855780147877691534) (lf 86867190595614) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523139655) (lf 127552476479496) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317913796782) (lf 1153056756886061112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13624270987) (lf 1135014320561684532) (lf 13624270987) (lf 13624270987)) (node (lf 105015642742935) (lf 900819986804178998) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 8781388847497343172622) (lf 48934106488855) (lf 48934106488855)) (lf 7852597337)) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 891797947900542990) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 130851950936086) (lf 6510338127) (lf 6510338127)) (lf 3457325)) (node (node (lf 8412526040113556504708) (lf 12080300084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126457193447558) (lf 1130512371275055172) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257831) (lf 12348686392) (lf 15638257831) (lf 15638257831)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 16912449603) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 8855337969871575646252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 9076680864566774104072) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363561) (lf 1044943972181082182) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 918813498284261508) (lf 954873077803057219) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 532537) (lf 7822338331533634011208) (lf 532537) (lf 532537)) (node (lf 5973401673) (lf 972855590743834638) (lf 5973401673) (lf 5973401673)) (lf 1711436585126035516)) (node (node (lf 10256777031044682629126) (lf 918813494055895056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1441187619047702584) (lf 882790749182656534) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 8560036937906308562980) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408193)) (node (node (lf 7046897703) (lf 116561118134336) (lf 7046897703) (lf 7046897703)) (node (lf 48933166948361) (lf 127553751547984) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 127556637229126) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391869))) (node (node (node (lf 1543626759) (lf 1008895937332641822) (lf 1543626759) (lf 1543626759)) (node (lf 134702322573461) (lf 819750795464851502) (lf 134702322573461) (lf 134702322573461)) (node (lf 101553901350691461298487312) (lf 9076842994153359736840) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8389566549) (lf 1062968266563715152) (lf 8389566549) (lf 8389566549))) (node (node (lf 96216999387275) (lf 116553870327875) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548443) (lf 123151745466446) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 17181081620) (lf 1810643) (lf 1810643)) (lf 141304157569216)) (node (node (lf 1302559) (lf 123155906297886) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 972868789379727398) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1153029267752779812) (lf 1925315) (lf 1925315)) (lf 3391821)) (node (node (lf 11068316684945203691532) (lf 131955086458956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296258756) (lf 140754334580840) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722466349) (lf 129757942218856) (lf 62129722466349) (lf 62129722466349)) (lf 810737552788455440))) (node (node (node (lf 1122313) (lf 1135014320024813612) (lf 1122313) (lf 1122313)) (node (lf 65424633258023) (lf 1080959575597367342) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307530437) (lf 828739302619283468) (lf 119311307530437) (lf 119311307530437)) (node (lf 974935) (lf 1153056759033544792) (lf 974935) (lf 974935))) (node (node (lf 5435957263) (lf 131948912230467) (lf 5435957263) (lf 5435957263)) (node (lf 532541) (lf 85221278613512) (lf 532541) (lf 532541)) (node (lf 8389402717) (lf 6789140491931134230550) (lf 8389402717) (lf 8389402717)) (lf 3244303)) (node (node (lf 794689) (lf 100067235512366) (lf 794689) (lf 794689)) (node (lf 8412670170696942895236) (lf 15838961772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 118758396592166) (lf 15638241445) (lf 15638241445)) (lf 3408215)) (node (node (lf 1433647) (lf 138554572243056) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 7969669054559328321544) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 891813886658396216) (lf 139104127393965) (lf 139104127393965)) (lf 10940039198)))) (node (node (node (node (lf 1204363) (lf 14228676692) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 9298167906335885885470) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806735) (lf 135249057988616) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 8707755023276515573828) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 900825483422752832) (lf 5167521805) (lf 5167521805)) (node (lf 9076653869361651925142) (lf 100061330128950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 101164599672846) (lf 65426780905495) (lf 65426780905495)) (lf 1693418338862825560)) (node (node (lf 1220629) (lf 7527046280379342618640) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 1071941932995690510) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 8560172038198548529174) (lf 6376054815) (lf 6376054815)) (lf 3457327)) (node (node (lf 88859811120685952352403462) (lf 105565330604086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1130531062973005892) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 130854232637496) (lf 16577781959) (lf 16577781959)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 783713201077731358) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 1135001672419491884) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412305) (lf 8560181037701221892104) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541484) (lf 140750776565830) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 918828891648401540) (lf 1080973874818842696) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12886417590) (lf 8855392028460266979400) (lf 12886417590) (lf 12886417590)) (node (lf 12691792317210438565960) (lf 8560262105793049591822) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9445872513899808129212)) (node (node (lf 100615985488007) (lf 9298113855443775946768) (lf 100615985488007) (lf 100615985488007)) (node (lf 1153027620231151800) (lf 140754333909014) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 11006509092) (lf 843877) (lf 843877)) (lf 3178821)) (node (node (lf 7046733833) (lf 138551351017536) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874249) (lf 138004682096720) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 17181491270) (lf 7449976939) (lf 7449976939)) (lf 3506557))) (node (node (node (lf 4765048839) (lf 810742501865848876) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025317) (lf 864786791738638382) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1153056753664835592) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 1108013059601662032) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96217938911371) (lf 131948912164899) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564827) (lf 9298167936022699835476) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1153030366190682132) (lf 1827027) (lf 1827027)) (lf 3293443)) (node (node (lf 855771350710796430) (lf 98967589650476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 12349300792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 9002902910864219226148) (lf 1597603) (lf 1597603)) (lf 3408207)) (node (node (lf 95119232770189) (lf 15033172046) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 140753864188020) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873101) (lf 17181769832) (lf 132507057873101) (lf 132507057873101)) (lf 900827137522073616))) (node (node (node (lf 110510650499205) (lf 918841538044854318) (lf 110510650499205) (lf 110510650499205)) (node (lf 93696104703966975552176150) (lf 1080959575597432878) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 1044912086343876620) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577872102) (lf 1153052362329145452) (lf 16577872102) (lf 16577872102))) (node (node (lf 5435957257) (lf 86871082516496) (lf 5435957257) (lf 5435957257)) (node (lf 8389107765) (lf 1130531058946473992) (lf 8389107765) (lf 8389107765)) (node (lf 761941) (lf 8707601875600417259542) (lf 761941) (lf 761941)) (lf 3490077)) (node (node (lf 1368227) (lf 11677581358) (lf 1368227) (lf 1368227)) (node (lf 56630687948871) (lf 16375832692) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 134151559610406) (lf 16443547845) (lf 16443547845)) (lf 3211609)) (node (node (lf 11142328850567594852390) (lf 8264916051025648255006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 6789140484234552836104) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 1044936275599687736) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 13087637548))))) (node (node (node (node (node (lf 155659) (lf 12885426211) (lf 155659) (lf 155659)) (node (lf 96218744414351) (lf 810734799580200990) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 7969741112153366380552) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 9002983986652628320312) (lf 7584210991) (lf 7584210991))) (node (node (lf 109960827576454) (lf 1008901984982138926) (lf 109960827576454) (lf 109960827576454)) (node (lf 135802102669491) (lf 9298023803242437673012) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 9076870017950147264524) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 135805928259766)) (node (node (lf 9731948684) (lf 105562780467216) (lf 9731948684) (lf 9731948684)) (node (lf 12953559213) (lf 140754333794312) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 101165136543766) (lf 15101305037) (lf 15101305037)) (lf 3522847)) (node (node (lf 99517413499013) (lf 138550143057966) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 2097403) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 8560181054193896308774) (lf 7449927751) (lf 7449927751)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 15033720928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7717953587) (lf 8264925065921484406828) (lf 7717953587) (lf 7717953587)) (node (lf 100949364644900102929465358) (lf 8560117987306438590472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 1107993268392165444) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112709673787531) (lf 954868679756505152) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737953558581) (lf 1008911876090347584) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 17181032462) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2072827)) (node (node (lf 116558232961156) (lf 8855220860888101011472) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575607) (lf 16845537300) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1044917583902015510) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 1035923583015338118) (lf 12214517814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 138001997496390) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 13153992772) (lf 7584161865) (lf 7584161865)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 900806791725080606) (lf 13221666949) (lf 13221666949)) (node (lf 93089501971846011145191444) (lf 9298239971626505338924) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 1062924286098538504) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 8707908146763358076998) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863536651) (lf 112163272900684) (lf 43433863536651) (lf 43433863536651)) (node (lf 516147) (lf 1008918473160114252) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1153056754067488782) (lf 778333) (lf 778333)) (lf 210014103650366)) (node (node (lf 100066162565254) (lf 100066161770526) (lf 100066162565254) (lf 100066162565254)) (node (lf 565315) (lf 972867689868099620) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 134151425392676) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 11611234443) (lf 123158724870216) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 1130533263338471512) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 16375513168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023))) (node (node (node (lf 10134610055) (lf 918841537910636588) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 918829986730311726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 90169349013516) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 140753461166160) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 783713206245908614) (lf 116554004594755) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1400987) (lf 747682759421771784) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 9003074038853966594068) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 253969) (lf 11543363628) (lf 253969) (lf 253969)) (node (lf 112713432342661) (lf 16845946950) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 9076843009546522525732) (lf 7852630117) (lf 7852630117)) (lf 3244369)) (node (node (lf 130303739076749) (lf 131955623329876) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 8559919828922833928200) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 134156391448686) (lf 132507057823949) (lf 132507057823949)) (lf 954870333050617872)))) (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (node (lf 131404458746023) (lf 8855256897381701435422) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464460) (lf 108860778528776) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 9076843020541638803512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11476770955) (lf 954870335466537012) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 9298167918430513791028) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 7231862345302922264590) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986815065)) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 140754333827084) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 118757322850326) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 1026919682631049378) (lf 112162266251316) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 109964519030918) (lf 1130537659237564472) (lf 109964519030918) (lf 109964519030918)) (node (lf 16040927463) (lf 1153056755678101542) (lf 16040927463) (lf 16040927463)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 16107044931) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 7969876220142187741192) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657386792527921232) (lf 1153049061109858372) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 112711552868493) (lf 918844280247222339) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543157) (lf 1080969471202082880) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 891790796914212878) (lf 48934106603593) (lf 48934106603593)) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 7527172381168909221904) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 140754333892628) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474265) (lf 91270471270436) (lf 141302345474265) (lf 141302345474265)) (lf 3522875)) (node (node (lf 2617548809) (lf 109964048269376) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874309) (lf 1071965573368102982) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 17181474884) (lf 132506789388489) (lf 132506789388489)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 107212987547678) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 7084369475098456277038) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298487368) (lf 8707836055084459556872) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9224480056519836713138) (lf 1153055658313941062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81605370723237347941498886) (lf 1080976073842098252) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1564861) (lf 8855392030659290234956) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 8707601874500905631764) (lf 680011) (lf 680011)) (lf 141304224555201)) (node (node (lf 1269899) (lf 10603839518) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 11141341222) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 9002839860469435924516) (lf 1892547) (lf 1892547)) (lf 3260743)) (node (node (lf 8633859947400709554314) (lf 116561923440716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 1130533264412213352) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722662957) (lf 130856380121176) (lf 62129722662957) (lf 62129722662957)) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 1008900885470511148) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 954858784151945262) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 127552744914956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041811574325428) (lf 9076843038133824847960) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1140973581) (lf 1135023665269669972) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 1130511267736879112) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1153056754470141972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227913)) (node (node (lf 6510092319) (lf 131952938975276) (lf 6510092319) (lf 6510092319)) (node (lf 117111747289221) (lf 16846094424) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 107763280150566) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 1062952877763674252) (lf 16912449622) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 8707529810309797806088) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 17181884534) (lf 132507057627309) (lf 132507057627309)) (lf 1134996725959720976)))) (node (node (node (node (lf 1204359) (lf 1597518) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260774) (lf 1008893184392675358) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806795) (lf 129751499767816) (lf 61028331806795) (lf 61028331806795)) (node (lf 131957436268718) (lf 891820483728162884) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7453250302387237781643) (lf 100066497577014) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 8265042165009354391606) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 9002749776382260445198) (lf 65426915254295) (lf 65426915254295)) (lf 7852597305)) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (node (lf 4362592303) (lf 1130512367651176462) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 135249997512726) (lf 794719) (lf 794719)) (lf 3506477)) (node (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 107762542051396) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 118759604551736) (lf 16577847527) (lf 16577847527)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 16913031292) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 8265060173910305767468) (lf 1482805) (lf 1482805)) (node (lf 62127843434569) (lf 1153029265873731592) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347177) (lf 1062958370958999622) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7527046280383705464964) (lf 954873085252239432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106115288719541) (lf 8855355999663247949896) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288981) (lf 1044913185855504398) (lf 6510288981) (lf 6510288981)) (lf 14020088509751603462204)) (node (node (lf 10256777044238822162438) (lf 8855355968876922372112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 141300197744825) (lf 85222218137622) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668572) (lf 101166076067876) (lf 140752589668572) (lf 140752589668572)) (lf 3473729)) (node (node (lf 7046750217) (lf 12885606464) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 138004279394384) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 129755660517446) (lf 128108541542600) (lf 128108541542600)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 1080950779504255006) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447589) (lf 8264961095818015064110) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461298454544) (lf 1153049057083326472) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566517) (lf 1108004263508508752) (lf 8389566517) (lf 8389566517))) (node (node (lf 87420906365063) (lf 10939449422) (lf 87420906365063) (lf 87420906365063)) (node (lf 2056381) (lf 131948912230478) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 8707691946493453205524) (lf 1810635) (lf 1810635)) (lf 141304157438144)) (node (node (lf 2080563215) (lf 131951999451166) (lf 2080563215) (lf 2080563215)) (node (lf 1613893) (lf 1044926383417786406) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 7969885242734605287460) (lf 1925283) (lf 1925283)) (lf 3457357)) (node (node (lf 11068532865973856059428) (lf 138552156323916) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 972888033719779464) (lf 1130537662727225452) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792429645) (lf 130857453863016) (lf 68726792429645) (lf 68726792429645)) (lf 878300893047848976))) (node (node (node (lf 4899086345) (lf 864786790463569966) (lf 4899086345) (lf 4899086345)) (node (lf 65424633159703) (lf 1135002771931119662) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 1153029266142167052) (lf 134704738771155) (lf 134704738771155)) (node (lf 974903) (lf 9076870068527682142312) (lf 974903) (lf 974903))) (node (node (lf 1140957193) (lf 138546787303491) (lf 1140957193) (lf 1140957193)) (node (lf 8389140541) (lf 137997836746760) (lf 8389140541) (lf 8389140541)) (node (lf 794717) (lf 7231862349700968775702) (lf 794717) (lf 794717)) (lf 3260687)) (node (node (lf 1297089473536049168) (lf 105564793733166) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 8412670172895966150788) (lf 16846258284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413)) (lf 3424599)) (node (node (lf 25841409253391) (lf 6641602572536254922782) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 8559964864919107715080) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 8560181064089500958776) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 1335382) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 9298239963929923944478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 17180983304) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 9076689904751377694788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217707533) (lf 900827140743299136) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076626847213796245654) (lf 1008906378532208694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 9530114062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693418338862825528)) (node (node (lf 5704687637) (lf 8855211853688846254096) (lf 5704687637) (lf 5704687637)) (node (lf 516151) (lf 1130534357884059662) (lf 516151) (lf 516151)) (node (lf 778319) (lf 891795194960723990) (lf 778319) (lf 778319)) (lf 3506479)) (node (node (lf 100617059360903) (lf 109963377180726) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1130537660042870852) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 134152767569976) (lf 16577781927) (lf 16577781927)) (lf 3375473))) (node (node (node (lf 10000375941) (lf 810734798842003486) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 1008900880974135340) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434513) (lf 8707754990291166740488) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 8560262136579375169606) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 1135017065582231619) (lf 1171471) (lf 1171471)) (node (lf 12886417588) (lf 1008916274136924232) (lf 12886417588) (lf 12886417588)) (node (lf 123709622493385) (lf 8781623034677966864398) (lf 123709622493385) (lf 123709622493385)) (lf 9335178535360133824700)) (node (node (lf 819742003734659206) (lf 9298239956233342550032) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231151800) (lf 747687708499165220) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 118758262374436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205)) (node (node (lf 7046897673) (lf 112163608428616) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745161) (lf 138005084799056) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 14496235600) (lf 16040960235) (lf 16040960235)) (lf 3539325))) (node (node (node (lf 9597689991) (lf 819749701120606252) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025301) (lf 8855301942174068244526) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 78074720927756) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 1099008059235991632) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96217938911367) (lf 131948912164931) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056383) (lf 1135030259721961558) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1044916484390387732) (lf 1827019) (lf 1827019)) (lf 3416479)) (node (node (lf 999886538786652302) (lf 100067101294636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 16845832248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 9076689887159191650340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457359)) (node (node (lf 130303739125925) (lf 16107044942) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 140754334679156) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873069) (lf 130857722298476) (lf 132507057873069) (lf 132507057873069)) (lf 918813493921603600))) (node (node (node (lf 79174032212100) (lf 95662746656814) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407757334) (lf 1135002771931185198) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 1062926485121794060) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805928259766) (lf 1153055660864077932) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 79724190736521) (lf 94567664025616) (lf 79724190736521) (lf 79724190736521)) (node (lf 499757) (lf 1130533257969762312) (lf 499757) (lf 499757)) (node (lf 8389369933) (lf 8781388851895389683734) (lf 8389369933) (lf 8389369933)) (lf 3522845)) (node (node (lf 1400995) (lf 116559910174766) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 16846323828) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 135251071254566) (lf 16443547813) (lf 16443547813)) (lf 3277145)) (node (node (lf 11142328842320922066958) (lf 8855211861385427648542) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 112713566560397) (lf 7969732104954111623176) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1071957873766563896) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 11678277678))))))
set_option maxRecDepth 524288 in
private def p28590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5636a85389fa7070c1004fd18b02065236fc605087e1b7a3dac2010f6a1edc38d4fcf8b7e184a7e6c08d01653f2e32386689f93186c31d416385aa0b3c29281629f8f142436a41ab865e0cc40d54e958c0a3a527e2c32d05313f0e2ad80269f8304440a04fbf8a823ef62a186129f7715e420386009f731d543db875c9f3f15e477b4f979f2e3e7c64f4fb793ba182c4c140b7811a02da342c6a70dad1a06340854d0d093ed66e18dc50c3e370275fc14b1d7e13ba7d9c59f03553ec60b389569f5f0ca478e41f181c6071c04681f09f4f0d04195853b82e63e9a29cc53b09a614e27d6c7cd0e5f0b3439d872e9f5709ec7d4c7c70e531eb43944fa782ce25527d2cfa11f461af60b986bc9f4714942994fa182e2059c4a44f9f81de31b27cec08d01693e6e0a780b49f33117c3274dc79b8e37027cbc0f501f6317a128c25102493e560bf81c7004d39ce194833a9c2716341c2c3490709382670986970d2a3822709ce130d3639ca7c9c22905d9381607e80f718f91a36346868b1c093e4602381269f1f05f42cd855e9f1b01440298d869f1704642324f89820e021a49ec59b00c6069a495c05f020d24a649e892b0caa24a249ec6570cb224f27c3c4751ebd1ebe3d886ec8e933dc43b146eb8e921ebc37547c18f821f0c3b54f85802e00740704f8396fe1a245c14f81877a0e8c5794f7f838a0852498c41b12613df65c7823f16593dee2378f798f721dbe3d6876e9b8f371c3448dc89ebf0d3c1e7803d06e919362af86a90c9a13ba0f0c5770c661ae42fb81e1080e3d7c2fc4f778b1e16ca7bac31706693dce05f82048f571ee435086e18dc21eaa1aec34706b90e061a483809ee31ebc3a44f6f89b613b42054f6d82e226ea7b4c0f701fa31b27b3c8fd02d2241a74ec2150c2911de4888905026223f20f0cf690c6615dc35c85f90bee1b4c29781e109da102c05781e71dd2199c25f85b9010e2dc45a081bd15d1078635c86330da614bc29686d5060e15dc0f0840b09d6039c7748e9d1d9e07147b341e1860e15dc05781e70802078432486670cd211dc27782df1eda0cea324c6a90c913db612982ed0d52199c25f80870b722dcc5a18f6b837a2baa7b4c6330aee1ae42fc85f70daa1b4c18385071ebe14cc0f084e109c6039c7748e9d1d9e3d9e334825305d93d961a38565075e0d727b1c46b13c93d860e282ec9ebf1b5418380e71dd23a7476781c50cd209740f446498c9213ba7aec6630d7502f60888126817302e400680bc9eb7142c1b1840a9eb319d43604f578602176435a4161829605827aac4ff0ba23a5235ec17113710d1628786bc825b1a9c35d86bd0c8e15dc2af41298252003c096434382f600ec2bf825d032502261a282cf0685021e044800b010d3d4e0378f189ea33a343c743718ae60dc27a7c5750b693d360be828d03513d2e2ca81a89e930a5c7984f478ae216ca7a2c59d1e87191c14886829e8308c41764f3f8a16103a79ec22905353cee00e81409e7304440a24f37869e05ec02480269e6b0f0c7974b1d963e2c742774f338b0201241b947458f1a1d12798c6470d053cbe2c98f2a9e5b044c1764097829e025a3bfc79d0efd0e3e1a8838e9e570d441c84f298b32168410b4f2386a23c8a754c20705d91d7e754875e9e4f16fc3084f258eb61eca791c5a107213c860be81aa9e3f154c3344f1d838a086a78dc50b090d3c662ce839586a20e5278bc3510b420e5278ac17d0b4206aa789c5ef08193c4618483408eb71f0c3ad4f0f8a0e102a786c6a70d793c2e3d8873e9e1316840d447738f861dca371c6e30ebd1c4e3db87129e0f1dcc3e187b28ef71e5c3bd4f058dc21dda781c50f08213c061838eca8efb1cfc3d8877c9dff052c0a780e09dfb16a46eb4efb8cae0bf43594ef98b5206146a04ef78b7e17e276fcedf0c553bd639387ad0f713bce2cb86108e471f043e187229de3071410b4eef8b2216c2776c5710cd215342d845bb8a8219fa2dcc5b90a8216ea775c5a91dc13ba62a685530c213b9e2a085430c213b9628f8e9e9dc7165c33f4ee18c0a3b44316c62d1dbf1f043e1879e9dbb163c2dc4edb9d66174c3dd862b0f471b8c3d14eb385fe3aca76cc6c51daf3a343d94ed58f8a3b4e7498ec29da3147c30286c09d9f0c1c19d4ec385f63b0a766c17f03020bb2765c1c503dd3b261f384ee9d8f1a9c18785f50d7d3b162d4862c9d87140c32b86b2862b0c5438746fb8f6e1bea374c6e906693b0606f81629d7f04640b047258f6e1c9275ec35306aa13ba75dc4b108ba11ca75cc45d09453ade03783909d6b174c0ec4eb38a06174c35a4eb184523a260e2830b05d91ba674987348dbf0c042e9862b0f3e1e8437486df0eb61ed435a84c71d113abe0b889088e1f088c13d46198a061aca30bc7af0e1d039e30b854b0c310396072801501cd1ce63e683350dcf1b9c39c47218dce1c82756c6070cee1b0a755c6050a3e19dc3604ea98f4a1f22753c6c71d4b08043e4871d8f4a1c72751c6071d43148c3634e9f8c0a1b1a74ec3290da93a6e100879f0e331f0c38c4e998222009a74bc14b02c53a5631586b50f423a4e3db87b49d23017c07047018f861c02747c7cb0e0b1e5c3824e8d8f861f02745c7c10f921ba437187b30ebe1ad4744c4cb084d3a1e182833a8dfb0c2c0f546e58dca1bf2742c3e50811) (ReplayFast.packedGroup 6 0xe4e8388c9320c60e4c7f88c990d12325a678ccf100c63e240424d61859e0a8a678c08701d641bc82f909120fa34f4262852702be35846788d3d0836427267bc03d06e715cc1b94cf180ae106c2dc861d19ee33c401e8573202e16341b990950b1e0fac6818cff08aa07e43b186171ee2067433d83889ac3424483784c520fa057c82f8d3d19f242747ae8fed1ac142760ab894ea0df417c8378d3ca137137c29b5099807a425e0318084a12b16442db50919a7a417c8484d579aae27740af894ea1270cac0ae4091812202d2812c5912049424669f83a11a75423e538813114a142362c8900aa11708bc08d47b78f6e34da67bccf9073233da844c4e50815421e283840b210b137c29950838ece1d020afc52502bd355e2948d569ebb107420d8d5a9aa33d746a8868f1a9942061f38096a0ff055c67d507d9fd63e2601b8f88a0f70fc41ae507986ba14f41c24c8f99220e6464750738c3a41ca83bc4b3138941d62c28384a0e71d9c22b507199260e8c648506f9a760e8c6a0506399260ebc6474ff38e92115a7b2c3f11ec93d763498f5c9fdf3b042dc4fed8c6a16e27aec69b1acd3d6677490509d831b440444eb5865e32562928e968f87106c20c8c948f6f35040da8d2e8f5b166c0d347a784de050a3d2c9b902d225523cec17513751e6e07a8c8c8c933af4324479780da418a3cac3a91fdd07862df81e08f1b0c0475a478b86923fb2128c11304a11a36344868c8f131a9c7ae43618a363d621acc34706b10d6e1a3835a862b0d1c1b042a7854e0c520cec17903390e1e1a483868f0f0cc4760438386920e0a1c4c34907111cee1d98ff28e0f1cec38346ff8e761bfa396c7970e591d663cb87948e631e5c3ac46f18e621bc2004c78d00111d5e3d287568e4f1eb439346dd8f6e1b72166c7b705991d563db87548f031f0c3c0470d8f3a1c323b3c7a70ecd14fe3cd853e89a31e2c26847858f0a13423c1c78709a11e063c084d08e5b1e2426846dd8f061342166c72d0599002636e8008a0db154c2fc506b8b1a017420d8384a063015c81847b187521ec2136c35104d906ae0be81aa9fa305ec7e8493d82fa24f27ccc6a91f313e2e1aa8f8a9c27017470943458d4e0d12767c3291d9d0dc61a783709e9f16547a7411b829a046a327c6a90c9d073e0bf81ce834f05f40d341a582fa06921f4c35307d106560bd8194832705ec0c9418f82f6063a0c8c17b0321068e0be81a286ef0d3c1bb45c78d56171a35dc6a70d7508d60c0823488cb0d54232418d82f606320afc14b02bd05960a5816482bb052c0ae46bf8d4e1afa30cc3030c310dce1a783729d6f167475b500780da401a78ac0711e293cce1a78f329d8f143c763506985c20b6c14d506785760c1415e5065804e153c0d3506382fa050c06d81a283e7084407341ed83da0b4c0f946f98df21e7437b506180ca0e5282fc065071d3fce0198ff2a0bb0074059505b8b323caa82cc3c907270d441c94eb1865a3ac20d4c06302fa24f42cd8209041e06a282bc06320291c463988710a0ab0f9c20741a98352414e14182eca0a3165c33e504f807a0f3c7f5504d8cee268a825c07f001a038a824c28f057940560be90148edb1edc3b64ff3868e15947f9504586924112798c59f051e3cc2324c6491f1613ba823c0711e2d40f62bb903c86bf0d1c1af4fb3861a0bb214bc06d02fa0a5c7d9414782fa051a822c495070d1dde26887770f5a1e120a3c28d028d410e0358394a02b167c80a50418b3e19f281fc047017940f635c85f6826f043c09b500d80de403223cc47909dd3ade1a88eb6a077142c24450398b260a861a882a0a06f00f4042503580720212801c573200540ce01380d31f81400e23f90028e571f0c39582cca063161c21083849e9700e4040439186a2164c1e583908deb05f47a5448f807201fa245c48b09aa123a09ac30703d1032e2b886351eed001e02b8349092a055c1c381350e9a001c3d386f501950dd61a78374819f0e140678fe70e9940be2b8902d8b2216ca815c2e1042940a61698214a04f0f4c812c5b70a8a19f280bc3d1202d408e1488144a043097c15f501f8a9e1544013501d850a0bb2202c40507fe13ba3d8c05320011e663d887990a7d406e0be81a8a033164c1e190178ae616da39fc73f00f1405614781a8a02718c42c78614a02318c47935003869e400a7fccff90bed1ebe0e682ec8e7f1ebc39f4ff7805a3fda807c593072940362c98351078e0e42805c6470cf9400e0239002a01318742d950078b2a3d32802c2970d01400e1e68374a0030d242c58493070d3ffe005801b0afa11f41ba4ffd9e161d2a7fdc4df0811184e2a986129ff3154c3334ff7868e15ac234835e9feb01c47914ff388d60d7a7f8c57d08fa3d7a09ac349070e04d47f0874e9fdf12544e24fed8b1612741c34feb80c202121c9c59d054301941c9429f853e0b6415040b7806e03fc05b4fe98ae216da7f3c7a70de93f96007800b027d3f8e0058140871b0d441c64fe18f3a1be2784c3d3010d09b6035839084d309b41688268828f01c47844143828e005c0a14fdf82f601040c64fdd856a262a337cc6f18da188c638466b8a0a12fc29946018cde151433545fd8c02150c2fe4fdb8a121b2c29b4fd98f761c563d287149557195c32c8aaa9faf3f5c4ef843313a93f5e224843f1399)) (q (ReplayFast.packedGroup 6 0x43f487f89c9060e0c9429181671212440c4e190c701ce37aa4e1d1030d9e272c18185030d8e1f147498ec30c321ad44c686550b9217444e189bf0a0a02bc2078107021633f41f3910580be03a2881c605138143fe87f90fca20317b478650ff860e1b441a08327133e19dc0a18681138a04c469650f98caa43e287ec16b138d43ee3de87590a5543e633b90d3217d43de2f790f5815e07ba879c4fb1df53b7e76f86c68d0f165c34350f1935e05a44a550c98cf6088c86450b78612431a3b0c331216d1c1e2ce838c89370324290860b084e1d743b086e30dba1c1c3e4815909361b22877c75f084543b628f90eb87c6438a874c5c907f5439e30586c699db047c67650e58f8a3a4c77d50e38d8e1d7c21350e184d6437e17081eaa1bb02640a950db89f6195435950d98caa186286bc75f0d91435676b86b2a1a71a84868c6e10f8d433e22e86c9219b1cb43e550cb8ede11ba864cfad0d91431e19483409c8b12d472250c58652086a861c67b0d89430628f90bf863e19dc36250bd89ba121285dc2f909f2028c85cc11f02a542de06d8c94a16b036c10d50b38b2a0692390c7210ec142c637087b8a15f00ec042477b8ef61f2a856c7310f7942ae2bf818e9a531ee437086a4997b32f40ab8d28a1531eec3ab83fa9d0f0c9c15b8e86a14f01140c650a5864a0564362812f0ce20a72851c575031d4286037838ea13f243448080c911f9427601d81909d33019c74c4fb38cda199c1148fb288f301a423c507d887e112483e505b80d6416a848c5750b6504e603481388c271534309507f8082064283ec35d1ffb3ff4709503d8b0240f281cc045207141ee3258234a0f315d47bb47638b0201243b14f4d80da3d32839c017024941c6022857f04c2064a837c9df085e27c2835c775093d418e2c0804906ed41160e782ec8b8b17140e7503d80920dd281cc5752067096c0c950318ada0d72808c56d20f53f9e1f285c69f9f08a414e4fc1879a16da7c4c5950b6d3d962d081a69abb161c029802b083203e41c286eb8dd601e20f1c25703c5355e1e480849aa700ec0414d518afe064a67fc5990c7533f61858eca99eb02bc2064cf18aea0642666c4dd0a65078e0f1818c992f10bc4864a1580be01fa3d6c03b03d91d8e80d81a703263ac40c847118b02064a37cc30706760b6c0f746f79f5a1b0a379c581032114f6030807e882700ec0c6439180ca0e42206c40d09ae104a23dc5ef0c7511e6108859b1e410cf60889032827308443d6413388f611e2087c05b2089000e0018c8c821b0c9c19e40d180620fc422987650ec63c2c7b8907880b3188c6a240558b3e069a002c1cd0abd000e001800520ae1c4469e8d511a91001e0ab849d1429001669e87110006018c02c8397000a0f4c2ca81a7203607d4137810d0ce2401400386031a7e03d420d8d3700ae1a6464b8157092a015437c8138800f07d469e8d3f01ea106c29480d1000e15bc3a690730b65043602c800507a634fc69b86931a91034607a841b0a52001c3a68fe70ece015422b8cff0c4233f2003c05720620e0c24a8cfe800b34f407a871100ae106c001806300b20e5c00383cf19ea354c6ab8d670b3e40140d3901b19f641fc0fa826f01a21bcc37b8fe71e163f843a68133070a0434002810f0a7a33341af803919e1355e69e87111aa3106c6814cf580b2000c03187111a7a0e5c67a841b00ae16141c2874d1fce03d42cf9005034e07d402a8cf29a0719d44ed4cf59a6e1a446a440079a7a03d41cb8d3f1aa2167c80281a703ea35042c2869b000e33d267cc74907091f0e2a585f68f4f096419c82be80ab01546ae47118006018c78b8d3a819b12cc4f64003991a34bc69e8cf900b20e5c00183d307a241ac3a887110e9a1d9c7f380f5083634fc69c85291a02115c1f7861d1a8603346ab8cf2819b163402b87a703ea07e46a2858f1f9d000e02c839719f234f4835874d0ece3f9c3a58f0b01ea015c20d8d411eca34fc1e78d39000633cc03087c2800734fc1e78d390aca0e5c0ab80cd00060d7c2d484671a06115a3e1c56520d61d44388874d0ece3f9c3a58f0b0b1a015c20d87a703f235142d4845308ae0fbc2938d430982352c2df86331f12119c665835f1f82000c3e147a78f4e03427c4c03306ba0d7c1f5846d207a351a7b2cd4100b20e5c67c8d3d20d61d343b380f508360de4255852907aa340422b83eb0c3a18943118d431a8a352c2bc85bf0bee1ae434a8d4699f3016467c83cb1a753d167738f7699f3016467c8d3b079234fa67cc05909563d1467c83d500ca35043478f191a913d163db8d3b1a821a3c34a8d491e8a351a3d3c1550f4e06727aec58f202135760ab80d09a07149c2604c97992e340a6acd08308a5355e24a89da99f312ac02c8d3d078a356467c868f0d2a055c6af8d5d07263d746ab4d019c261d242284cf188ce049a64cc56f0b651a1e7748686992f33fc1c98d00992701847e04285850a0512648c25f0909323e2cc8394991712cc4884c898a0e10223e1c1550199191e090811a88ab00c47b243938c8e414202ccc8d1a7a016482f8d3b083627021c4cd3f092e352202ccd3d19e2016464580631e4640dc6474059a0fa33c464490911a7a01641c990391922323c2c6857319ee0fac04380eb212a13142dc90171932149c30e858f093a1f0c1c4874908a9) (ReplayFast.packedGroup 6 0x230c39f8ae8918704dc5b6802f16e200ec1e48b4103623c8c5a7473f829a053c0de81bf16822d7479b884b16c20edc5b4845501f21cfa43dc18703d1212e0298051009e2d945a78147166116d60a6814f0ab23f0a09bc02f16e205340a78137004e05ec0be83f3968206c45a7413796d200bc5b88b0909da136c0a5834f16c2102c1f8884b0b5211543a0876707e20ebc07d816b08b100be58483f309da053426d814f026e00bc013834f06a22d845b28b6908160fc41cc88b10b6a2db41e98ae901f2042c3f045b5869e2d842aa856f09b613a42558b850c6e17dc35c8b7d090a11a4465402f805e2db416a82e702f607a42ab817d07e615bc58484ed05ba136c5b485b516c2102c1f885fb0c622de410b887b0c16230a2dad003237500be09b892f07e615bc5338ae9005e2d941e585b4805f00bc1d08b68805f299c5748b0902f62d0401781371e6a1cf47b78b6120222da27b7c92f202d3cd60be8b4f00ba16340bd8b41029a052c7b8810f20022cc45c08149052206b45ae4a6782f62d040be81af169d24be0a6814f203d1ec60fc8b4e826f0fcc09b83f58ade0fd42d94137925e3cd409b85931f822d941eb87b0925f3cd4574813716c22c241f982e705ba2da47b780f907e20ec449783c716ca014c7f0858f0b2a3f045bc8b4f042e2c4420c81f914cd3f862b78fe11eba2de27f0c41920120342497cf3515d204dc5b083f316d20ec458483f101f23dbc2b7892f020a16dc7e0c2e705ba053c0a5858f0b2a085c0744f898a9617fa79ad1bd161124c62b785b6826f0fcc2b78049007a011c5a08ae9026e2c923d8cb6915d20e9458480f916220414498474f829a052c0a045b58b6a0fd631b8b84826f06e40d78b5d169e4054803859520362e04598826f009e3f045b68497026e3f843a787b11e6a2d921f9c2e705aa07bc1f98b7516120fd45b08049007a2d0457491bf037a06bc5b88b4f0ae60f347c451bf807a2ba45b680491682074c0de81b9035e2dc45ae8b4f202a401c5c08b31092e25aa1facb0916ea0fcc1fa81d3168201148dd51b58afe46d21fac4db09da0d5c2088b0916ea0b5417381ef07ea25928dec039237705445924af187322bc27f2c28d1fc941962ca81a690cb05f483243f385aa0b9c0f784ed09b62dd458491bb081e2d040e9886507e62da28ddc2d505ce07bc8dcc14d029e06440bd8547004d21960a6814f10ca219c01347898a1a0c343c451b78b4201c43b151b584ba063a8d9c5dd0bce157a8d8c5790aee12128d7c51709ee1b728d6c34f06a610228d5c4f322b546a632e86610abd403e1ef900f07ad1de63718778a34f0c8c3058ea6a1e30cbc09e815c923305cc0b589189c5f388c622839f1c691fd625d84b513d505be3fa816f104d38a61cc83b11845315e1d883af18ad30de7148c37077a38ba4e1c9c321e145ce27f90a922c13bd61929172849b0bcc8b2421d9dea093210cc21d05b608627abc4f321f63d5a8d2c5eb0811451e28e9146a34711743c051a18ce20a6a8cfd069042d46762ea9155886245528cdc67522ad46663ba8e9321b1465e33a845d07c613e486686c4a32b04c468b51778a1245da8c9c60b1d4a1b228c8c57f0321463e27a8efa8497196c125518d86123c328c5c3090d9e0d028bac523064a19ec8ba518980d2068a8c3c0a303b139e62d48e789d6f3adc791829aa2a345443dc4ea1864a3a82668cc6f02a23342751c3211d4545a628185d322d21ad28c2c0c90e4308043908426a3070bfc85d865b0dfe1efc8b051778d9e3c3287fc4ff0d6943f633b82231f5a1b124e1d1771296270c87e896321fe272c75987b31d1a3a7c4e050ff864a0c2436790c7138243fc4bc8ee50386032475251779392252c87e8ec1054a1b4429c84ab22ee0c24182898d138a272c8c0c65722ff19d48bec7ab0c3145ee35090d10d8945de4a590c706820c9c8bb899ea2f33ea436451778a460c944e089c512f219dc064860b22eb04c436491739d1e05628b8c57b031d1c7e382871ea2df08ec0a946b18ba60c0432b86b10f721eec393871522db06140eb916b859609228b4c1c30f661eec38c87150f4607f40eb81b10c51459e0c7857f0af61afa8b2c1c303b1458e0c28248a2c3176427f86b6a2bf3a34772515d89fe3d5a8adc3e307f5456615a8334a2af117425884a2a2ab0c6430291538a3e3b7a8a8c76f08e5453e18c83348bbf17a42ef855ea29b0c64892c51b2249452e18c86c49387270c4a551498a2e42fa4e1c9c302d226ba3e0c45d096219d423987c10d89451e19291249db3147419286751db24362880c30f220145162838532a28302ac8a04e9f8a420c9474f51438c0e1b1a8a0c0a5004d44fe05785f5221d44f626f840ea27715e41ba46e98dd21aca89cc523217d0fde85683f6a26f3ea43625135815e042a899c5a90d45447617e911ca203142488051318b360692897c6770d8a434434f512d88c2046a895c1af1aed44a60cf80d904291dc637f8770a2031b2c88051278d9614e2892c6750d89448e29080c902b144860f4911f8af6064a88ec24b0e4e446e3dc86b28c5f16a431751198606140c88bc5c90d69445618390c684f3066413c51138cea19dc54a511187c6109a887d085081d443627f85d122170c0c35a51098b521a7a883c069004d440e3038edea1ff181c3028a609387))) (q (q (ReplayFast.packedGroup 6 0x41de1a7835107a916ee2a285ba9edf0c2c7b7506182c23a5c03380e2a063010c1bb4ff9803a05127fbc3df20c20f527e8c06303453f0616581fc9f370d8c2044f6f83d63d9e12782ec9ecb027c7b1c43322b51cc62ec87309e6f07247f34f35887e18aa791c32f05d9093638a824c9e2313942044eff8ba243fa398c09f03b11c5e39887169d730c2c0c481c503d51836306860f0abd382619191028897112c83e4e07863e44ba068c39901a13576284913e968f0c8c8a149198a262d1a0b7c91902dd2c860348b2099ef014c8de4bc3885e46aa358c2b30d612ed61d28d5c850b045c14244bb897641da5b0c52316c12d5e18f8b56975f00d48184ba9876a3fda5d2c30122c11e2e2ba819283c701040f1405b80b61e2a5cdc32b19292cd670486890d221a3c703478782961e1a12ac25516692e5e1a891ba8de701243794b93861245da5bcc3d119ed2db60248fd096cb45ac0ea4b61864a1b125abc51b21852d56283853084eb3a3436182750e552d3e3668f10969314943688536968f12b475c44d187c613e42684b419d2e270a59fc217043602348834b3985ee436a59bc5f50689126624c86dc88070ff420184ee84ff15dc017427d84fe0b1c13e41ab8356058259ac11320f52cc60308f3896332fac65181b719351d3e0a6814f0e9d2c262bb8ff895cf3c2c2c24ae580ce03a2501c05f140524b605785f692333f045d2839d172d212e2108ba48f631ec41cf83b117491ec65c983a5172d1d4608f89028e9f05ec02080268b0b15941ae43f596ea01ce03983f5125a16140f3802900e200ae03983f5125a16140f3802900d22d94588802b08362da22c2cb71037a2d021fac00715d100ae03983f3175e2d945b8884b037a16145a0838503ce1d440778b090de200ac03c43f396e206fc5ae407380e6001c1f981e7005201bc0338f5d16f22c445b2802900ce0b7403682e7042a03bc21087b102022492039c3f303ce00a400382e705ba052c1fa85930b2a163c03982171ec9079e02081e687e7001c1f982e28b6b15bc79b43f38b2a0fd2171cb4f168206bc57441e185c6078457d42e385c62d5c0d78b4885c706dc0de8b3e83c32b9c0d88ae482df2d545da400785ba05bc02f82e700c60854032800b000e0b5419d910b03c2021c08381e707e62da479a8b1c83cf15ec0f3819083c30b7400382d50676138c0b7806500be442c0a58fa100c6002c0a684db05c601ec48c85370a6612fc1e9812707e62da4588857b03262c640f0826682df1d3c16e800705aa0cec27184db05c600a401b8b61125e16d4042807f072e05bc29983d307e6406c33e829c82df1bac0b7474f80c21d3a3cac795168d2c8677f8a0381fe00a239fc1f90842423c5014007800e1cfc0308b308e7f001c0a6814b005200dc042892f16c22db41e883d30e7e050427484db090e138c2998b37166a2ce459085291ec52db61f98f4d16612d860f38f6e96ab2e6c5d44007800e002c01b8028926b3e847b34795978606c45aa400796c23c8c003806307e63d742b7806500c6017c0a78935238642542c8807b0b663e6c2f780b2800f3c8c5b0808500fe00a407f800707e60f4c3ca8b6c800f05340a7817d202a009c1a8814b16d22c445b28b810836001a791cb61238a0214791817d238147162bc805f00c601948e083f31eba42548e1c2dd05ce08545b48b1116ca2d3c5bc8b81163207e424e8a70a3830f441f9c3f316e12d8617382dd029615ec0c881e701de00a402f8063042a2c4484f892b005124d627684db081600a402f806501de2da45888b0916c22d9420d8934a37f0b9c16a814f016a02e402081eaa37b0e7c1c251bb829a053c0be8071004d46e627684db029e02e40598043081124d61f88399126a01ec559510b8296407e4d9901382d2253a808c00b01d14026841835c9fcb01a40744fe18a06442a59dc1310cf62cea7b2c10b01c92ebe5b883ab16c92c7648d8b19883a106c5d7416f829a053c0a589c300fa009c0a5816f10112c560388f64923713b427184db09d22c6458e8419162924660a5891902ea05a448d4919829624627e1cae9125b2d3c0db8b7081df00a458480f701de2ba402f8b10923324644964fc187460ebc5c94f6f807646e279bc6370b653cd62df90129e4705340a7834f007a009a5cdc39917353c7e1e985b69e2f07a42fe4c918b2a16ca5c2c2d505ba0cea592cf1f0bf1299e1ec89c29187028c4b741378c66165c79340cf80ae033a017c5bf1f1d00a60178b71026e00a434d8b5c8dd7052c1edc7f902d22032014c137005e2dc40a6814b005204fc14883da805304dc0a6814f00521e541a786eb004e05f45a747958956053426d84e9029e2d8439f8b25090e11ac40e8819004d1cfe0a684db09d2049c64881248dd700bc5b8814d029e3cdc0d88b40805304dc0178b71161200a45a781b1036e2d0401d8ae887b71a3c5c0402980523c5c5b2402980522cc42558b7106f216141d38495021e016c3a587511e161bc43758ae90f2a01e41ed8367013a2742375c03d00722d8439d8b24826f00bc5b88b09029604dc39f8b650b0a1bac574803d00762d845a0839d037606c45ae8b4f16d2415c22a8fe517021cf45988f7100b612741c346eb837e0eac0db8b5d169e40545c080530052052c07b8fe516621bac3c5473f826e00a40178b711612) (ReplayFast.packedGroup 6 0x31340d78d88a597149c0ba86bd120d15f62be8666a5930b84169826aa58f4b1c6b68d77037e300a963d2c7182a06d460552c7836e06cc6cc52c58caa45f2961c575212947f6033806923f94b060328108a57f07e46e752bd8a9a15043334279863609e295dc4b713694ae6259896aa56f0aac4824ff9802a3fe28b9c5d9060245ca95ac51d02620562959c3190e724492958c5590a8e19b2957c1c303f945a630382ff22d14ab637991711fbe1032955c1851a953ef67bb858f1f794aa65a38ed71dfd4a9e76b86b4a54b088c522516b85da0a0c10a4adda2d626a2547c57f0cd12a2e5458add151d2a2e32b8a8aa547019c0a052a18c4a372a63acf6918212f9663a80fb01fa2f9263acc7501ee30928f8c00d23e14a7e93091eaa46300ec03f4a438a3e03145214fa9863e19ec9188fa904f142e617d90b89f733ee45404e959d2a1af285cc4fd21713f060cc82ad1f8209e27d3ce8d06c13a5674a83091f4d43ae28f860521d53a5635e853b25163a52868d0d10d4549fe0e1927e9d2b27c44f9896d0602174c4ee85031d29490e0db8d80a14f429c9214a8b8caa2a2a8ddc1f91b012b8e199928695a70bdc35a464d8b3a1932568c4df237529160e182f90599290e3058a80847b1c4c166823d03ad28de51b8ad3148a17545714a379486174451b4a4395a2290a59bc30f166d4a1e9438996a53b0c3c176529b8af617da94cc01d002e038a341d0ad1ec5117e22f8682a52f142c27783ff09192b7632c8adc8c97192c334525f861e17d492f8ec6a52b088c124446388c6193a8bcc31f22f20a02949c6a904660bb256ac51b0a3e2b52948c6d3222948c628d9230a51f150c30d4a8187c610cc213427384e62a04946c60514e509ce3038272a5170cac944c30706814a1e15889b8a50b17243145279844649e44f552838b26157a940c32b169d08ee11d81d48b8b082c2e2527f8636181c28d90c8a4fb0b4c19d527b859608e40ea5279863e19ec7d58b56964b15dc59242038af6080a93bc19f042949d61498214a4e708bc176527180821e2a937c1bd1b31080e01d819283ff080c16481fea4db3b0c935ced722493b4e2b885b30a9a19a2381ced30e05092e08f824aa0fb165483e526980720492933c5410cd1499628190e5227108d608b82348e23012438852638ae219a2930c00f002e01fa92fc1ef03d649760208d50a4b7486436d5259808200fc1314aa18cee2a8292bc329169d495618c8ee4a4a70bcc0eb52518016049a927c30d227e1afa90fc0bd243d4936133804504c9492e3108d9ca4931a0470a52478042004c0595245861a198c28686bea487142c20884e50919490601e840ca47f487c01d8262975f0e5c5d7523d8a9a16ca91dc3051ce52b462ec8ad0a47315d42b88268a46f018c37a4f1b86c63c6a91ac17f02fa085a90fc263243e06427eccfd903b548ce2bd85f8a46319ec36447af8d561eba7e2c2071f8948be2a585f8a45b04f409d8026a45748a40368214a0f71aa483d522984360854913c59b203547c600580e28b8b024c2e24c5fa3e2317c07680f318d948963bd849e9d2b10fc74a52239dae1bda83fd21f20fe098a910c7b321b5487e131857f04cd1c86197829a8d6f0c8c062860b0a3e10cc1f1872083b30c040ec8fd90d6d3c8e1148f22a27f09942bd913ea327147c8c9521da1860bb290dc039024d486628785eb0d7d4806900826484eb0c8c38c8274a42f070c0ea521580863f32752c60706463a945a3521387de2eba908c3230c0e0802907c32b1d2d47b62858408a39347b40ea44a38cf211742588131094530260cc91c8980b06ec6bb4beb97d632740dc8c8c97f330145fc81bb1811481e27384d9090d44ae9038d4122563052903d207036e06f469750e38a3e438a8f6c18323d9483602f80630429482e15a89b89d5b0c6c7565209983e36040d78d4aa3f70c2c12791faa40f2fec0d88c02a40b153c2aa8610a4070ab44d4520185b20cfa1f6c3ed08dd2ba63028aa6954319d455043f387e62ba28afc31f22bd47fe1ce8c38a3fb08a414c51fb83be0bb28fcc16100ce3a5a8fbc7b31d1a2d5a8fac03700fd317e5f58c5f01f2327a8f9caeb16be06fc5b951f197d62f8c0788c1083ef09c40fb51ef8cce09aa8f6c11d04c52b6e23284ee8def0c8c89242738c162b6a0fbc31b04e607dc37b504b80be412a8f5c061028947a6394827ca3930ab48e451e780c601528f2c21b042a166c8f1c0632035478628d8b46a3bf17242074eb986623a222f4c5e91d7147760978160a3b719dc51751d98bde07b21a2c5eb0689439e28f90e6a3af16ac351512f830244ba88bce93222d4756269913ca3a71aac0e482ec84eb09d40fe51d180be020a6fec3ab1bf9473e21c837b08493cfe04c8f3ea39b05341158e88a2c3037c8b051cba2ba42b47b251c9993a46246b641fb859607ea8e3ce97011a41828e2c29d238701b40d351c1855626a27cdc50b1f3546f61b1840c9ecb13fc2ec8f64a3770f9c83051ab86ca3fda8bbc2e105a60b9c002516b93d604c44aa516181ba009a8a1c22d0c9d44fe1328267008a064251bc5d3146d44be1158026a20f0c2c7448ecd045a157a881c50b06c63c4424250ff842e41f410d50c387ca0f9c0e7508f89b613b48dc840e800b3b3400282ec99e30104678507d80d2406a83dc22d05d9)) (q (ReplayFast.packedGroup 6 0x180c34882e909c20b7c49c91d101062d4c58b821f00c207e4530892302ca030c500403380622e9c9418bb7006600c45d39283176e0d4435584eb05d6138426c817b0afe19345478b8a86b31aac35392d080672efc3449327178100c65b586ab006200cc2c786110c6a2e1a019c03116c600cc1f783f106b20de40f38633161d0de65b1803307de2dda1acd0af08a62f3c5ea805680672dcc857803308a600c41bc869105d20b5c02b8bd5013207bc1ac803b1dce06421accb7707b2189455b40578d560ba416f861101ce166c10a403396e600c402b8b63215e1a44353856517aa2c4c20d903315961d2c785858506b200cc32a8b2697ab04e45858b51036e2bac02f920680af00c402b8b6281a3166c30d40578c3a015c3548b73162604e45a881b7036a2bac5af834320a23e0a02bc057083603c4068403196f642bc5b18419006241c45ea529b81fe47d25ead0af16ee114e35586a7253500c68578b6317aa187495e8b6303ce00c41f88b0a80632d8c20c90af16e615941bc869115660f64018835d1e16114a018c1e700622c2a229c4190b0e1a443a58765070a114c02580eb24614af68578b630c762f562ba84190d561a9c5ea85f716ee41c61f7862115912f562ba86910d561aa40bd861d20e20fbc1f88b7703ce2f52903c0ff246141c65648ab3118e16b42af503380ae106c83a4bd58c6e2c3a20fc41f0f012bde2bf8af6973301148194b9597aa1a245ef4b27964e41c45bf4af78d521a9c83892070ccd2bbe57783a5073e2e62577caf707322bba5c4caf3257a2e52348cb890d222d9c57583a516d542be27584d90816079c2044f81a63a2bcc1ce8aee8a7714ec966891297571af4965891297433e0457b83ab174d2e263488b6717122e7e5b5839916c52e3e1cb808697132e2434883970de64024799808705d2017c031806105ae43dc5b38b8f1666138416f82e9042a039c0b282e516e62c4c5a88b7b0b220a8c39f4b8f87462daa5c4c03b072e021257ccbab173a0e645db4691872e1a448578af88d231a44582d28316e51a4698f83bd160a40245c486910d122e3c5478bbe971313841a8817b09b21aac27582eb0b0219345e04b058d522c149928ba0960b1a443448b89151e2e7a57cc17b263e2bbc2c084e106a2136435584eb05d61934582928315fa2bdc1cb903d07722be423e868916054c7e98f83b7072e0ebc82f8af6a65b4c9c582531fa5064c7c57e8397215f0194857528382f615d4941532b939626fc2ec8962a5cb1aac354835125c94ca63118b7aa64f1aa4992c59d0cf94c8e3448de2951f1aa43538a8ea6432e0c3218b7e951f0974547531f87622eda989c67517c14af61d88ba69deb148c77a52838d561aa41a89282971f1a9c3449313171e11f495e531d87560edc5ca4a558cea295298dcba3073e2c1a44cc67511314c6616b82df0d4e0cec36a44818902199a3d2cd4d0f494c5e5c88b8c9aa7354c1d183af1729354e5d3839d17312e2e5e0869117152e366a98b8ca62b14cc34253138d221a3c5c653118a8219f2987c5970c35402635586a902f60d3c2c0855e8acf159c23483ef06b12e4634d868f1721354e3488bca927f2eac5ce839f15f915a61f785692012116235dc3090d7524e60318d5283570a340d54937927224fc2ec8936927317542e98938a113142c844848ca4eb0b8493a530d8bde18f2985c16113854c26292832b02c1497612e925c9ad70f942074d65835a36026aacd551ad611a46b253078df6054a982c60513c1230e46189d48e8b06e46a143158e8a0c52981c50b0909494600b9250a60302bc0f65201860a480235dc6cf0d754bfe18486cd06894bf60c28d3ca5f7164c1c64fe785624aca2f0c5e11fcd4be636d8b369f5b070c7d68b46a2a343cc32d9150a5ef01a48324159864a056295ac675094d128e28e84a2a1cf0c7495a4ad58a2e2b52231c32321cd08ce1198462a5eb0b9c1fa85c905aa07ba852c52321492cfe91a8b3e96cb0be45b247c18a361f02864c31f219143f618f90fc89370c9424d516d85f245b219ec06706793ade0378eb6a5e70dac3238026949f0c7c5275293829a4a4a978c16b0ff14afe61783af1899328665092bf1ae94bbe18086b2a5db005400580baa5d730440d78d72a5d311fc8f652e7802a002c05952e58b42157a69ac4071a694b8e18686bea5c3176463f52d582f64b5296fc3d9069e0d942af52dda2562ff496dcb7315d6337e0db8b5098fb337c0a88c7c8c8f1184323465f845a197a96cc3b71c413c8e0a58f22a5af17b492252d582fe07aa969cd97182606e469f52d18af617fa967cc11036635ca89bc57306e90a0618f913705014b360b585270a7623f27b4c6e10d4531d618691a90d7d2f8e63a8f6901f62f8a870cd3f1aea06bc60950318a1e10227ccc0ad004d191e11586469f1315ec84e4f678a823e2232fc65f1f310986379848704c212126c4c26904ce0c2c0c84d839c66394c1d58c429ac70c2c8704d4d82d605d44a44d358af240c2699c2d9059e09aa698c03904d5301e1678262980301946a944b7896612dc4f14bfd84ae3d9a5fccc01180e2ff40d881bd17f1301e60081bf036a2fe25fecbfd036e34c2600cc01180e06b40dc8bf8980f360c0d78c269803353469a81b318012ffe6b18bff036206f46034bff97fe06dc6994d639ac6) (ReplayFast.packedGroup 6 0x220488a88a49183059c42748b7887e32e23eec7dd113f151c2a785b290f3052c57947dd8fba2c041a8834f07aa3f542848acb1f46270a3eecb01159614e43659077113e23043ee89c31f461d8428288b310f222dc467c4631dae2ce23eecacb0fba05c444f486790ce233c2ec887090cf17442e9886696032b2c2aa854706a215641a783d50a721b3c36888c1117a270c7d185050a0e22dc33388b10bee19542e88de091bb23746d94afd8d4e1b5257bcdb71a76074c6354acd86523dfa565cafd072e2b345658af695fb2b341d683b307360e5c2a7854706a216dc71a4af786a20d3c57b8e1b0772385a57bc3a70742388a579c52509dd238621088e0959f4bc44154acd872e153c2a38351159a2b3c2db8e3e959f0d44566834f1c320ebc7194acd872e153c2a385b7069e2b34710839d1ca52b361d183991c552b2e2a785470b6d2b261988e969577141c8d64ab7876e47fa54ece8d08c50fde28183f71fc12a3e297852d1d7929b61828340919719544654a358966208a500c4b311d124e6409842f102d0de620c8378924713948f648dd9ba2127468742898512414a2e1c5bf0b86086a46dc5410a9617ea443c3010ba613d435a48558aee1ae47e546bb8c7607b451a46919e6602bc379464d8c9a1a4435d83b91a46055c65946bb9a42055c658469187420e8c65e464d8c9a055c65b8cb5074e32ba326cd271a3e0e9c69245858a0a14ca2bfc08906760c2436945659b8206ec6ca453d91b62154064888686f30e647fe921286bf00d41af40a58a121aea019c04900622e5c8db403196d600c43798049006602941e78f33010a021c02f821f815e041a052c0a50062402410f83790b3e06d65a881b516bd0de6052821f172202945c6821f843e00cc018858109b2139c1a1837888a70f1482f42eb96ce2e0c2498b6e843f00c42c080331ebe2dbc0188581014a1aa435386670d2a2dfa052c033006202941e88b72814b00c479980330de60ba416b808721ee16e45b940338066087c0198b6700621c44052817b0b024b942d282ea814b00c438880a504ba00cc5798b032506159457e40a58066029410fcb0516cd02962d291f2806700c480480a50b2a47cc01885810e22097457586ab069e1aa40528f8f2012167c2ca8f8300662f3c5e881e7176a2c32052c033006240240528aeb16ee2dcc0f3858f16162ed45bd40a595d6169401882eb0e2100ce0198aeb00621bcc2e482e905ae07bc3268b6700621bcc2e482e905ae07bc2c280a508362c4a052c0312012087c2cb859b0de6172417482d703de114c3888049069e1a4427082df0d4e0b940bd858500ae190429e80af014a3ccc8318e9700f64bcc33581430dae0adc14d453d85be13845a083cf0a7a0b7c17282a316de2d445c18b33092609dc54e421f80621bcc2e482e905ae07bc229857f0c76087c2c2856313bd161601880490b09087e01886f30b920ba416b81ef0c9a087c5d8464d80621bcc1e28c01015e3cca10fc5c900621bcc17482d703de087c1e28b668b0b017c07f807e843f00c43798f33015e300410f445380621bcc2e482e905ae07bc01990090d22138416f858f0b2a085c57583d108a62de22b1c41b08322c7a03ac4e109b24c52019c5c90066158c018900900ea4a0c67f40758062402434880750b1e16442d68585157219d45c1458596f610645b3407580621bcc17482d703de01d4804869109c20b7c1ee863b1e66183c229c0af0152114a2b1c03300ea172401890090ac62c1432688dd07ba161246ec58f0b222dec5b78b67170610642498ad68c9b18845b9858f16f5158e01980750b9216942b185858062160427584d909ce3ccc81e840f23e649745cc903a8ac71694019807500621c442c0817b07ba4b94175437997321222175c07505d20bac16f92dd23e500ce01890090ac6166c1bc83cd006515fe312862117a1158e0188379079a172431d86f305d20b5c0f783c100ea40242c187110d220bac16f8b6716f62dcc1a48053083216f43108563070a23748f992dd0e9649742cf93210f310de603a85c900621c442c082e909d60bac16b82df05ca05ec799903d25d211f4133837925064b9496e4379806213ac2e48f330de6136420780a9015e402434883790afe165431d8b6716f610643108aba8aff0ba427082df042e114e83089c286f30b5c018903d08fa1c4417284eb0b923ccc974826700ea402417482eb05be163c2cd92dc80630de4823803106f24a0c019ccdf16e500c6018803325062d9a019c03306f300c45b34359883a2c5a019c03316e62bac1bc8351215e1aa40bd8af70afe1a543478bd717b6114c1ac859d0bbd15fe1a886ab09d60bac27084d902f62f1c5e4857b0d1219345e5437980761a4427082df07923fac985403386a200cc85786910d561aa426c84e702f60de42c28923173a2f441f785990abe15fc5e98939178a12142348bc509c213642998529159924e627082df0792416c5a0492380760d4435586a902f62dec2cc855f0afe01945bf86951aae2dba2c2c37906a21aac354817b15fa2c042cc855f0afe2c0c2b2c68926590de65758691006642bc2b2857f0c42180c2e484d909ce2d8c31d8b7f07de2adc1e4837916dd159601d80330c42180c2e490af05be05ec972819116c618ec77883ef14da182c5644379890a11a4567421f8076)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac8bf47f98fae2072210c421016a006c00981090c7e158e1e9808488431fe40b387ce86b30d642b18bbd08422c6a1acc0b506a22ec41ac8ba68fe702d41a88b1d1236212c5dd47b186a20d3c3d88af515e22bb20b6caef1711016e02d85550a8e009400d8013004214dc292814102da17dc3f380bb10ce32140a88ce88fcf153c2ac867d060e44541a083270fcd05b641880b50aaa151c1a9834f1576102c2fc80af0f9e23040b6843f1ccd1206057840a80b715542a3805b0bf212042a7802500261564092867d0322480415b88991bc62aec433405b8fba009400d80130042445402d928b01d2049c25f80850211016e24087dd0a9e151c012801b0026049c25f8f4b0b62016c292855d138512063ee85470ab212023f5c6070c0a22023f3c8990e7f006c2a78f21004203a405a83511d0639446968cc70e7e363a3e9d2eb1a7915761a78ba283533b5c8ae4195865e058202dc05b160502d60d480b510561f4c9028acb157618cc2f7834f06a6141c20592470a9e155430d90c7060a0094009812506aa151c0ca88c70c621f742ae83510ab2130c96f80ff000621b43f3818510d221d476c883a8fcf22544208ed9111d0d562a385590cd20d523e9c813240a02d441581a90da215542a78bbf0fa51f5e41188371db21fe23e9c0b510561f5c2828b9d035215542a38013004202ec2ff87eb240a02d441586d10fba151c2ac86411e12199c5f187f30fa61f9c05185d90caa320a3f5d205016a20ac36887dd0a9e151c0858f1f0c811f5e5ce9205016a20ac0d486d10fba12ac2aa854f0a8e004c0108b490c36431c88a8089060a02ec2ff82a50c821f5c78f810a8faf006c01080e11f2e1fac3f991810fad2efe88a861a973b481405a882b03521b442aa854f06122efa0d4c80d03520f6c463c0b5105615542a787610c3522ce00d80291d7a0b5c1748891806207a23edcd6d036236623e8c3d3098506a60b887ce816b06a405a87da8acb028c97040b58aaa153c30d87d1065606a42b292050aaa151c92b80b50c664a242ff40b58042004c05a8f0117391f463e881a98aca15542a78013004205d440692f102960cac30d8bc901b61384083810901760c1c0d4486d91220614436444197a6231c22088b297a710bc21a88b0979b120413144998932108a086c30502192f1e0ba880c977f431c30d4b5b8a2e1b022b2d205159648145e6863516b62f1c5df834f081a05cc5ad85470026159469e8191015e1f3a2b2cdc10aca151c00d8559036235cc80a86671b8d2f3e00d801301092f365ad8dca978f2f1c9024bcb832234f25dfcb5b240a2efc5e3c6331b952efe1a9834f23d92d6e9028353069e2b2c5df840923da2d6c26985550a9e05d49788bc710192b2606d8ac89793036c74b4bc786563a5c06d861a96b72d6c30181730fce43643d98e8d06c21faa5e2d2a71d412efe0b987cf240a18cc97881750aaa153c012861b01b60cc40ae8109101a022486391eb176f0b4c146821491f7026408348d38aaa151c2fc85071cc2219e43388fb10ea175446947db82e605d43ed48998cee22625d9c03103d52e8e5c88c57186d06a656681a91d9d24fe7c0893e911700c417482d703d51f460b587d090fb21f42e8888a973b1f3c41b8813102e472c3fe4b9785ee3bfa3e8c1730fa12e461a8834f172238bc1ce8b95875630b25c8c351069e385c55b8e34971b105436e4b8b86f6108a5adc8e5087a1fca1aac34f06aa2d4e285848c969b0adc19f4b3d88620f8c8544b2f89fa196475d4b27824a1232565c50f15952c7e218915a962f1434589c6cd0bda4632587c6d306812c363668788821b0adc08648bb860a22ea133c30d04cd2c1e32a846c960b1b6c74a4a018cea3b545b046e986a60d3c2fa80af1e0511b617b86e882571954095446780b6119c23648bb84520adc13344678a0a143428584d909b60d4c0998466853308a415b83270531119e2aa854700260084409846702a223ac05d85ff190a1ff42ec88368fc310bc7ab44679026004c01088eb0176119c632446d80b6153c1a880250036004c2ac812708da337445d88eb0a0e1f840a08cc90cfa33bc24e88228fc3338c3f088eb06a233742aa854f0ec2205c20c861b19d51f861a78cdb0026008405a8c6507e203ec3f048eb959e20ac0ba928b101922ee23680250026049c010881d0ffa195441b850f102602ec0518c6488db23ac45d846d103922ee0a88013069e008463b80bb0a1e22ec40e48eb903a2804406817511d620aa500d28b159e23ae28488bb8caa20da233c0a30ff9016e02d8ebd029614dc567412b8cae223a02dc05b08ce0094009834f174611b40938b2e80b723ac01882d705ca0094009805b0256223c093826a80b70d3c5d18031169a15ac1a88bb305ae0b942a78025003615641aa848d1402099445d839706be19f439e8be11ee2016c59e8b95028a0a341e98b5b035e2c1a45dc54f0ab22c1433e931311752c161a88bb3069e006c0098085263528060128013024904ae0188b4d004a004c11b824502562cba475c34f17460d542428bcd08d22f343ee8a0111d52c0e1a9835517ba2f7c2774b0182e61f3a579ce8d1da11bfe7a8852a89a31bfc2684acb86a60d3c8d247dd8fba14e4368880d1046229617a8879856a4aca427c5090d4e0d4c1aa887882db1814427860702da) (ReplayFast.packedGroup 6 0x9145a28b4b04862c8a122cf7d0482091459444e78ade11e20e9c03116862c2c0e98b7686f30de45b344798c6e17e218aca0f0ba628420bcc16f12d901c60bc8071062905e60bc8b72862b00c40a3cb4303622d42038c179028e138416f8b7316d611e45a08315075e0ef40388b63206e2baa23cc4e105be416c23c8315051a4c2a0a3c17909ce00c427082df16e62dac5a18b7b028e2d9c20c81bd15d6415c5c1930b0cee0a34549414789ce138416f8147261515666a98af889cf3fd418acb7316d60e8c5b342eb80620ba427582d709b21a9c2058f1682f3004c5c381790b2a16d42dc84d909d61aa4355817d0abe15cc20486351fea2dac5bd8b67173e2ddc5b1841907de2aca0bccb870d560ba416f82eb02f2164c82d86351d3905e62c984eb09b2139c0bc90190b6a3fa4242840916de2dac5bb8b6316fe0fbc1d68469156905e6993900d0b2640642da8fe90b6e158426c84eb08120b9416f82a300621a9c5a88b6b16ee2d0c5bd8b8316c62ccc5bf81790b1216f41f78035068e09dc3218a9b0a7e195418a42eb970e15645b382eb0b7218d431b85ff0c3e1ba41bccb5116d62ddc5bd837916c51ba601882d705be0b948018ff1209e09ac15182ba8c3f00c45a145ff80622d445a181af15d50bae5c3855905d62d9a2bcc5790c16181453e457994e2181c56b42eb8b7218d45b782eb16d62dec1d084191571156635485910cf9155601886a905ae1a9c1728571179a498a2a3c013065a07141148eb1239a053c97a9259004e47f493b452f85c20b4c13144678bfa15e4205441f8026029c7cc43db9846309c1d18c2486b34aec4dc4353802615ec017435180261d3c014434f801e3f8a0b7c16b128105b61bd8e3a829319d405ac51b08ba13c4295878f1d1a1dcc360841f093d006e32a84fb0f81004e009801b02e22032009c0130f9d020606d83311e39016e19890b4804b02140854013804a004c3ee805b10222f3c04087b1151d02061a8834f02d9016e3ee801300360f6c29285370043141426140138042004c01287dd07a602d431f80b50fba0204547805b06b2205a02dc6cb0fba14b429783d3016a15542a38353069e03fc31d88b31e1e17fa010c0250042006c36a801b00b5004e012801b0026016e42783da80270d441a783d9002600863ee801b00b60f6a009c7dd0036004c0108081151e0b5c36a8637021604fc55d80ba8103006c375405b816a151c1a88559097e14944278667102e119c7408e4f083239a2012c82b178e006e02d801b1056145c012405b82de020400d80b51f5e036c56740258fce187c040816f004a006c415928b02921f2c3ac86d3146a1ba402d852a8fcf006c56747db896614aa2aec3270ab91f5e15b8f3c8f6f145c5a34745994e46ec6f5473f86523bc231cc2ad1b09187e00d84f710550096012816e8b631bfc8a44025803620ac2d8808125e220dc27a8517004a05243e587590c3e016c51a852a8c3f0d4c1a780af1e2516c6040801b0d9a23aa2b2c60506c1157615b8fce8a9f366c3a28c1688831edc3ed81ad180910861918fac85bb3bec25990fa81031ff4040816f80362c044154081803620ac97880250102006c41580b51062205c3f5843b1b890206040801b10564bc41a9834f25fe20dc180802502923a343d98fe10b9247b486d881c804b0cac05a854f01b6086c849821905a600920a4c81708c6200205bc6751cc9020600d882b01021104040854f0a8e16dc2aa8547016e05242fd40b79b860b7404080b50b9205bc21080b7179e2e42210c6cd0c7105be16e814910cd02de43188b10baa22f2040c547002602045e582dd0102370404080b51b8a10841a8834f05ba0f640b780810c3e21c40e98c6d1b6202dc4708c9e884315542a3816f0bf602046e142dd913e05be040814902de1b3431b8013004202ec40987fd0aca20da0b7c0811b95052605a85550a8e18fc31d86cd0bfd020600d805b927220aa012cf4d0675006e2aa85470fba016c36886cf0a5e14b400d85f91576219c5ba8b771d79006e0128307016a1f7402d852d0a5e1b3c368854f004205242e483f51d7a0b7c98c801b261241847a68ef08037006c00982dd010205ba16ec7dd097e1fe20b7c54f0a8e0d441a785b1127e270a0a4c8b3157646fc09f8ebc804b0c1c3ee805b0a5a14bc36786d10aaa151c45980af0bee04fc547814b05ba009419d413f85d22eca012c05b066e1b4436785550a8e1f74297852d116602bc2fb80b506a20d3c012888b1de23ebc5478c91164205bc53340258fba016c00d80210a5a0cdc36886cf0aaa151c29788b3015e17dc183854f004a004c2ac867d028220c409f8899056e21940c990df054504fe2a785590cfa006c01080b501d215542a385f71bc621f440b87f30c122f6475e405b804a006c02d830725160d04193813f0fcd016e02d85090a0a151c2ac8667016a0d44283855500260d3c01085ff017618f443388d31c9a321473e8e311cfe10641f888cb11c9016e2108899004a016c427801b0292153c2ac867d216e1cfa210c7dd00b60294184884f0a9e006c0098327067e0adc95884bf13863fa4042855c86ab0e8c1de8c2a82570c9c8c5405b80b62d243ee8421016a016c5a485550a8e009400d8013004203a488a90c70c7a02242ff8305054a04941aa83050fba12ac3eb88f311d2)) (q (ReplayFast.packedGroup 6 0xc9c5a742318462193a3e0c30f0bea43d209fc01100461ffc8638329027e1f02416c6d125151f5618787d4904f02bc8ec481f8aaa3b0a402c6a72539155e2ab854902fe05ec0f4892d25a91fee2d987ef82fa22046c081b11bb901ce039801e8fab17b496a47c1865201ca3dac30d1e451e5619682a28e4313f408f87c08cff14247d14125a5aa16d4092466d838618243da8eb2848b106c12246598a4a058214fc6590ab6154433e817d0cda0a94390829e8cdb207c17a92b28cb30ad418c8659224a225c86088d68cb30c6417a87388a7b141c7d144db8b0a141485e44799d26463a120c1c30c0e09d200fc55b003e0c9c2a8867f04820ca433b817d1afe06643ff42418482007a1bcc17d02f6352c6b28da284830904193855b0aa219fc2a4817d02f634bc6a48d4b066e110469b85b703661a4c5fd83d31a7d090e3188d4484830c9c2ad85510cfe09040d781ad048637bc33a889684870c9c2a8854902fa05ec19b8441181616cc2db83d30da236546cb8529113509062ad83270aa219fc2a4817d02f636046bf8337088235b42db81b90d26300c1e98d748303182c0649174828f11d4202401f828e007c2a885490b6e16cc353855702fa05ec5a185ff170e405c1e5863508f20de20a3c01f024b05f40bd814716e5007e0be801102fe00640c0801f024a0c2417683f500521fbc2e480bb17264bfc1209245104e1f5407f8215010a006401480ff07ea1724276814b20620f3c12184b70a7a2c42121c17d02f61e52120c1250022007c00c817f03020c241768029017605f40bd82e307ea0c2426d85c90d7e15242ad866d09da40c41b1801100320212092c5490ab6090432c88050ff620cc18283390cd204942a88549105a16dc80b83d310ba090c401482d8b921904416485d8aa215242db901707a6122a42dc1731d2920ce32c82410b9200440bf80190302007c17684db09da00a405d840910b615242ad866910662df242dc54900220064011855b030205ec0428363024e47ba092c01100460492402c5510a920cec402885f0b660c1442e887310b6217e0be817b0881216e0be817f03020224760863510de3b0c10b87b30a2e216c746832322921b148d0885e900b0cec18282ef02fa05fc0bd8441011221a47608635042e20144498185056634da402c805100521a60bd817d0882209e2a885490b652016413851702fa060441987ff0c32070c19187b321fa3a3440291a10d89196632c817d02f6482232cc24102fe060432c82ed0fab05ec0be82e28cb3004400f865901d602cc5f1465986720c142e4817d0ab605ec220926302f605f444684410aa21524008801f0b6e1f5408580bb111e21a432c488f8022008c28583630812139459348698cae21a2446cd471afa06bc60d481981b60852121c17b103206146aa424187ea3b3418282410672090c3fd8185110305ec6a54243860a200a120c2410112155c2a4817d02f6110423c8d9a848305f40bd84410112155c2a4855b08f2498c0088023024a09040bd8803047e090c6b4424182f60904401487d9a6e302c0d78d6c8483335c6738241199d21d66b981b11b811fbe0088019003e02cc014407382fe060418392d500e60bb23eac7ef0cae1f52390c17d0032008c0c081410e420512438c507221d21b62848b550bd644f2419c8030cae20ca416c82d0ba620ca32cc8930cb223ba434c6551119219e218911090cb164c8214863926e247448f85d112411136431844d08762432431c915087a277a427c527109e41bc4ea484f887611144e6484b843600bc10a4841843648d43a7413f80620ba409f81e90c661aea387c32b23150c7609882a90cf20c74387483b86f6391241bc5250fd520c61988c948853146421c837b085117860e685e090570cc406d815c90470bc47f3481d813243a23e0c6590f8105262568148882b105420c86dd0f8a1b0240bd3090ffa2e6a408c1c51021204e0e28f1d10230854765835303d1004e2928c9500260582406c28d1fa107960ef81e505d920061d1844f0e9241d23fec08d007e004a3fcc6f31f121032096c5971e1a16fc096435f8ada11ac1af47f380d60e3a3f5c5070a6d004e0098e988fcf004c97947dd802631d23e7c013225d1ec6009922c8e9f004c8b046eb8026441a002c01300091ba600991768d77004c59f468580261d3a017c013005d09fe009827e8bbf004c2ef460d802618322afc0132365156600991a8867b004c8a042df80260cf216bc0131f2904b6009812c84cb004c2af40278026009a122c3a31fe640ca0e9c1d3197e106c72141d38832107465841b58da63a52068ceaf135d01c60388245036a1ba42ac8685048a099427082df2616034403181a71fd6413c01b82e905ae00c40f485a509d61364353840b1ece074c35d93291f69156612285590dd5034635580d08dd709147fa8ba08d0b1a14374c2450b4a01c48f94685970e01c412282d705be156419d8685010e1d844e145598b4a3fd484c85588c8711742dec4fb22a1033e20d80ce80ab015414e81a28aab2a743d9426584ca091403886a920824c5a172ced716c1099603881b5048b01c4122803116be2d0c0dc8aea848b2dcc0388b8700620b5c16f82e506760914132855500e909165b982df00e2091416b833b1fba2d7a122c6a90d4e08dc9318245007241cc81a82458062) (ReplayFast.packedGroup 6 0x5a428087fd02e218741f583330fbe14043b087fb062e1fdc40a47fd863221343fbc34d06961fda3fdc34d069621fc18c87f78a3e1fea1fbc8210fee149433583f70ffa1fc23f1c2f50e711f7e3f1851f0fbd1fc618c87d88fd312ac18c88210fb30d341a48675224a146c91247858dba217a1fbc7d90fee1c3c1fb87850fe2149433587e5119212c43f447858f0a147c28d88d88f0b1f643fb870f173602fc2928ac90f0a12ac8a285390da220f41818808907b0d2c41e47858fee14943ec866b15924c24097870f0f0920f644488e311a223e430588178646204e21890e2901319ac404834d06961e0440987b3102d1e16404834d06961e14464888311aa206e231851f21991e161a6834906961e12404c50309fa23c2250c4c90eea12823fbc7d50fed1f661fb87d90faa2114292866b114e1d8443b834d069613f440488ad125a22ac454851b219a4782404c7d5108a149433588a709fa0d1c1a6865521b21ee43b7846f096222a23f6c6510d6a1724881478591ee146c3bb889e87ef1fb43c28835060620f4292881b119a14e48a286d11012146c28f88f507ee2312466c4ab1193140c1a3834d21b219547bd481b907a1494335881a907b140c3ea834d069620f442890d90f661e04450c51f109920f63ea834d069612fc33585390a22214c368884d0e5a19d442b87cb1da120e636892888fdf449442947858fda22b4451851f068e0d341a585030f021d4c3c288a1086620e23c2c5030faa211429285070a6619ac2558785114d0fde1a3834b08920fda3f6c7ed0fde228a41cc09d07f11fbe3f683490696147c3f788ab0c0a10fc21186e30f923b4433a88a88fdf1f5449688448fdb1f54387884d0fda440497f88391092177c92b883c8fdb1c3c3ea884d10ae10fc38787d510ae2e4c2e483490696147c30284230eb61e7c31547d58faa0d241a585230fde1b3c36581691156228c45486051d3e1f1c3e48f050dc612a40ab842a89530d341a4867509511f7e1a4834b0fc61f643f687df24aa1814877485f8f8a44923fec8210962206a3eac7d5106a148c1a6834b0a061e0436e87b30f8a1ff430c481790123bfc476481391920c0c40447df9026205c466843f0fbd205e21984310fd9204e46288df08921f8a404c34d069613ec401c78124411ff63458b608fbb02fc08447d58faa1f7447b47fba19a3b923eec7d502d21f74291834d069622a446c85030e5a1f2c29c8e9f0da223d23f7c7dd0a710fde2e883f68fcf0d1c1a6865509f63dec59c47b18f62131a398c6dd0e611f7625588210fab14741a683490cea127c3d8cf050f8e451a3c2c347069a0d2c32a90cb0f091cc63ba87308e9f1d3c06280c114311d3e53a80c314091d160ee883284cf08a413344c986960d3436e44c78992131c398c675093d1c5e15582a913151afe28486be8dfb149435bc29f02c118b617983348c1b13d487291488bbf070c35b45c183863d9438b87308abf23047f5455b815e47522acc0db0431155e772843f0c59154614882ba8a9315dc2e0807280230044409454780221ff2096c0110259004e0088012883f004440b43ef8022151a1bcc011083d0d7e00887e6867b00443ee42df80224b7a14fc0110f610996008874e82ff00442ef417d802218320bdc0110abd04d60088558824b004419e410f80220b7a039c01104c9009e0088026804707940c8401f8092231a00cc3e310bd00460088073053e2022008c17d02f6110401185510a9216cc31b817f00220ad41598803003e2022008c0110032239403f80eb02fa05ec22085510a9216dc1e583d1072e008c2d986350c6e34dc6cd8d951b3a36441af841907dd007e37e801e80e7008c2a8801f060e0494011833700e5008e01185510a921fea011c1350faa007c008802306f2043c15f8789024d04fe0ab8954826b156c00f830725aa04d40be8011003205ec3f7920900fe155c07f813f0c621d122adc10f0aa215240be855b02f60de415f825f0fde48246f6867d0b6e37bc1e9868b1ba50d7e0be817b1a7635c40d68d92821f33540be817b24120de43f78d811a9615442a48019004616dc80b839707a60f2c6d78dd31b7a0d7c02e858d0e7a3dc408790011a32408c6f7493786463a9a496c5251fb504d60bf817b026a007a490c67710b9247e064891d8386484248dc2b5160d23ce59c88ef8f663a348a648eba1aa451a236c2b108d923a6198880491cb05f40bd887c89171bcc022848a8f9f143c35f45bf8c7e16fc320473986321ce47724295830e1f3a149c29505260bb2470c59300de0e52325c0411f39094e129864a91af1ae458443ef87de484c3108d588b0316045cc48d389fa047c23948cb89ea195c3d58efa918f09746a848c1801e002c0a248bd8076425a459c28d0506046a458c7110819204e19681c5042a067c353830f10260cf40a6927290270c3c353832d038a4bd47a08812913f146c95a489b864645a20f2c03103c921b6365886c9133047c597489782963ae244ac3af156d224e16c92748acf0eb42b347d7864e1f5a0acc52302b11ba616d86e8847b178c79b41f985f208f20fbc1f903ed223e196916a911b0c6c7e0488185f249fa439c51b2191092e181824a90df0b0c93d4869806247ea42fc519239d1cc6180873090bb0c8c8c94763a0121d8a419c03117f91ba617486e88fff))) (q (q (ReplayFast.packedGroup 6 0x23561fa88d525e9239659a8e6c837b06f46a548e390ea34f2453c1c50342229c14448df86ce0f6246cd14913451ebe6468ca30362326a29fc3270a7d0a0e7d78acd05061eba325c1c5060e192a3d7c329038a20143d7860f0da51ebe19481c5060e1ebc17686110c66222a46ac5c9237d234e0cf8acc91a320cc0f448cd8c0a25f2464c4d31ff523161ee83d70ae63dda45fc2bb067522e60f7863b03924c3a45ac1bf182122be01e8039090d192e780864b03d522b669f8d7503623732455d2cf1b2922a66c08ddd0362352a453c6a90bc6222a451c1c5060e448478047c38a821f0a450c14d1e59186e27a84f313ad16fe31f85bf0c35030606080c5129d22761df83b31859223626a8f109113048478d436d8cca0db2442c36f01621032441c1c511d11d463a8890e90ff0f741eb857306ed21de95b8906808b07bc0f6804505ad1c5e43b8717133921de38b82b1131121ae5558a870caa2a12430c60510cd217e64b890a8be708a415145e38be6178c03944738caa11ca42cce2f112a2e5470b485786320c8c52740ed989632ec0768c8086db0db49814447888e2732429c2db23f20b5a428c677111909e61568278909b452433b82a921a521263db846313bd211e33b8fab2291211633b8ead0f8e1f24394871d1119210e41a87990d9e1fa2089c01d02264112420c9ed0c0a276a41fc4b713d520f60738dc4906b24440b889b6905f05f431e479583421e52414c363097e0f5a264c4c904292086110921c84771c4c1788317038608ec522481ba36217ea40ac677154516c628b85b0901f47a43e3480b8a8a41b23fdced71d3d0d1e1b3840c801300241a347d78cee29523ccc9ef122205c40ff453f8d523d021a3c3470a7d1c661a3879880130d1c00445c1817e04bc0af41ff8fd224444db81ff0b821c644f687d712d6026c75987b30f763a3438a878d05923b944ed47d793da1b0c0e283070652052c5cd930901be3b3c4ed8285087e2dac17645c183fe26dc3f4891113a21704194883913b6472c4b545c193a213fc48889ed0ba202747f087bb0eae3d8c4ed41ff936e1fa448881ff0b821c6639886c28b8324444c089d102ce254c195883912d617044ed41ff92221fa44db898113da1fec0ff86c382ce254a0ffc525173602fc19186071016181c19191450cd612ac4f190d90caa1ecc3dc8e8d0e321dbc5a38ead0d8607fc26689a70ce2065c46987d71329202e4e285a70aae276a3fdc981122227440b38953173602fc3fd4809a0ba05023fec329060e071480e8ece8ff7181c2e884491eaa18ac16282c11d351fde1f0840e88df0cc40a585ef061607142f48cfd20f6222c058817d239a21021abc35708dd1fc62f791bc8fd31fa44f54425884a290a3f7c51513b51fb674991188fd305cc48847e78fda1aca3f2c67714191f8605f812f212511b632b846c834746240d1806d21251f7e064885c8fb30cbc37e808d19291f568568bc28f63182c21790ec8eef436c3aeced722911cc62838b488993045c036814489170634855848a868f20841a384f709661cc225cc5af0c810d1e1a38828895f0adc91d44a98132477a250c34d1d2d10ae05f842a88e3070c49b44258dc61f2423143f78a2a1f821a6c0d701a6009a1a5c0d721e10d260cc827c868f12a42128347069a208428d84fd06961dac3ea83f7095e12841a4847108de04bc33d811d023e19449848843117620fa1fbc3f7101d12a625c880a86970d341a5851b0f010d261a683490991109625c83f7069a0d24410851b0cea109444e87df096a140c24f88ad1e0a1f1c2548845125a22ac76888a289530d2425c83f7113a12d43d844258952208421283490fca12d4398875d0f6221223aec3f7104212a43ec87770eb91f961fb882109521f6421288af0eee22fa3ecc51b069a0d2c28187310dba12d43e287e48eef12a441083f725fe1ddc3f347838b4e1a723bbc777096a203a3bbc6750a360d341a4849f1e0a1f1c4178ed10f6221323aec82107ee0d2445f8859096a1ec439844a990424c2409784a90a061c3c41a44258a021f7c3bb87830fce109428087df0fce239c28287d91f4510961fb88b90a020d341a4834b10a6148c36e88d90eba10b42128423017e03243018faf11091f9e3ef83f7069a0d2c28d873109521b7425a812f0f8a4c243f2d147108d1e0e1fb886b0f0621823efc4b907ee22744548783896a1cc23bbc5010fbe1e0c2929309025e12a42c288e689530d341a5851b0eee12a23c1c0a30a020fdc3c18731096a270a3c1c50107ee0d1c1a6834b1172214c29187830eae236421683f88fbf140425588210e630d341a4834b0a361cc23ecc4ab0a024c2409788210943146c250472d8d9e2cda33fc5090d9e14d225cc4b906321cb441044a1869a0d2425044b987ee12e445789c30a4a451425587f1117112e625c867e8e5b12d43ec467f8a020d2c1a6867f0e5a1f2c18c81690fdd19fe29188a08973149425c87e90b0912e63fb85250fd21f7c25c88ed0cfe23c427f81710fca1d8444188d5069a0d2c40d467f8a121fea25cc7f70fd219fc25c87e70fe223da25cc80907ee12e23fbc7f70ffa20261fb88b5096a239a25cc4b9101d1ff61fb84b913851fde3ef87f702d2215a3fbc7f702d221423fbc7e70fd21fda3fdc6cb0a691fde893816910b11326264906a8fbf) (ReplayFast.packedGroup 6 0xa0c29f864b0c662c840bf42cb86560c1c19d82a509fe05540a58333104a03ac581817713ba260c38583e30a3e0c8c30584630f8a1f1c3e48e930dba1ca438e8efb1fc2186432289970b92175c2e687191d0e284433989a90382066c1a487e1040909e60fd89f313a625b45dd824703b225b40fd89f313a609e44c189eb15aa19d48ae87b31d1a2d0c3608603161509e612389dd12da07ec4f989d304f226a40d490c084f33a1c4f589970cae488c5d241fb848e0764940813e83b3255412384d113a613fc165824713a613fc0ec89a922721f147498efb132e1f2438e87c70e5219dc19281fb13060ca40e28ecf1fc217245088681170107ee1568199069209e40ab81fa85972554743899705fa195c47589ea83b3274c123896d1766265c32b8ba50f721c9c18081d905960acc8b141d98bb213fc05181d889a327cc123813f169e0c9c4d4867712aa148c18992571306134442886c889a3091c09f92571f6d0df608e90dc854f14641f1842d1715091e12389f313d626e417b920b2565091e09f89d3048e26e418c82f50a0227744f58ad507c64acc3c282b113ca4b5c4cb427da17611742684247848e2eaa133c2ed11263fe2123c9d3048e09f40fa89b904ce26a48e087a5105604bc4f58ad516861a0433b87c71c2a3c1415c9157174d099e4dc896d05e60c644ee89eb15aa0f8c133427d827e091c4dc89dd0a3e0df44d491c10cee452c3e387291e0a1e94415812f13d60a9c13e9157132e065c4f292450c6615621bec9dd0a3e274c1f189b9063225b417989eb04cf449428080a30f8a1f343c286fb0dce27940a9811d066a0a941588267132d091e4e9896d130627744dc81c305e6118c3e287cd0df61c4c3738f75054a0ac49018997061a08a428080a32392054a09fc13f13e2244c4e989dd089227ac33a8eea827f0df4559830713e2274c3638329038a3b3c152850113ba0f8c218813f13e61744181910d07ea1ee43dd87270eae2c7c04c81511e0223440f489970306091c0f2413f9d9e0a944f8851f0c0a20143e387c90e521b8c21380bf159a00440cb89a9163a19dc09f827c8d8f27c44e989dd08621b1a5cfc0c921c51b1e4f8898313ba147c19186090d8e2dee3e48af98f463b12428c7c90e3a1f1c3948850956727c44e9896d0baa140405189dd163e1d4c74688058c0a0d844f5452188621484559437d973e2f345bd81c5137227c44e987a502960cc406d882b042a277403683191dca1f14749837d15f2045c4024b7b93e2260c36d8b7a979b26e44f889d312da17548aa89dc8ac7041c567810925da00342b14bcb8cea25aa5e4c67513012f1e33a89ee926329d4498863d0b1e4a3c2db49319ece24c25e1c50509112e265c4838c8f0b11743c24bbf884a259a5ddc913239627725d9ce87135206a489c4bb1884a27725d3c78913c92e8e17d90fc974313244024b9f960a244a5cec6cf216d2e5e7118e53076a3112136cf2b04da4b02575c2bf15d60af25c4c7f317112e56218844912192e464da811f13152e262cc8ff504312e1e4bb915512f92e0e1ef859307ad2dfe1598fdc96fb268c15589b296f7039c3038dea91cf239c4bb4b6f92ee05c44804b67813a2d9a5b5c19912bd2d9e05188fe96c706644d048cd8c0e23325afc3e310252d564a3811f1d0e25125a8cead13452d364a18b9b12fa02fc28f8860902f0f8c40b4a31946226c25a1cb4b16ae2d0c4d44b4b93d62d163b0898096871d844ba4b4193663a7c76b910c86ff4c144fa437d93e227cc5cb89b880130df41bf8008967f1434331924e966f10ec30286750dfd2cce1828b4c965f072c0134b2983962b3a593c30b1e45225e0e58aea91230c2c0e28891112d2c8e33a88ca84cf198c1334b2183421cfa24cc3e30c0a12647684b1d865607145884b1b8386075a588c0db245620aa585c82b00b61564169828d1ce52c2603d8104960f41ec0be4b0390562b2427080db0662052c5668f1d0ffa01b4307901a83af06140eb4b0182e6242a57ccf1d024a0c3c7748810946326cc48391cb137928b65168eab14612bd68e5894e95e3149c9484aef928245743dd87570bb2253c0518bc295db478c0804aeb865a3e4a56bc1a1057529163078a448e4b035406c8026848f088412341f98e4a1c4c0fc916c959f041c084803701752aee32b917286370c6c55d4acb9d8619dc4c7830506760a941a44abb83324aba55bc7b31d1a118c4e64ab582d6250a559c1c306420f8c30491849557277c4f0830325512aa6369928a954705cc4814a9d82d6251254dc17311fd2a4e21785b0951f05cc48b47d5a2ba176405187d4950f25644a2918312a11d764a3875d21b12a16217894e8dff145c37f86c094eb29d43204a7d86464a9253acf670b7d299e7438a4a94ab4bb40804a4f8ba217544b84a458b5a18fa521c323128518ae218862a8f630c8c3d84847863e211a011c57b00451bf619786fc946b017c94d48d19d9e071419492f5060e234220ac51f082928660fa8c08816b12b405a4a1191163dba1f7c30b07dd283e05f8936941b26c421789b2940b3a4c88644f189e613c44e7493f930e44344c2462b8c121754315493b85e63dd249cc125020d249677f8f2510cd23e6191860b0dfe1b1a47bc5df136523d695d852a91e319dc4ce48ed9276181c49248e98c0e2aa2473c2ab12e9)) (q (ReplayFast.packedGroup 6 0xc0c0978433136a19ac4d784b500330dec00c8779113d10ce22e880285e725841798a3087db0dec63d419b82fe04fc04f89b107da26f407589b7086605540bb870b09361d844bb89b70646201c89286750f8a3a4c7f086190b92175c2e686530aaa1c644ce8681057a160c0cd81a50c71126e3b0897713620c8c4b081a983524492219c9b713620fb44a4851d137a0c0c4d885011db20c944759125136a194432b87c50a0a262c37d8e9322ba3f844b085c9008a26cc1f186dd08b610ae21584bf09110116185811d0242054c04c810b12560112215c48d1e66358a1f6c92d1fb6449c80f8511136e44044b083e3125a252419284ab0d961424280867507da26d425f89af06f610b424d8977171238ec215860321ae0a9a215c63d0c7e179484a43ed81460f8c280845d07da09f436e875313161f143ba830d0d92127c786841921d105fe04f813f02fe10ac1628834885708ec179c92d1269093627f915d1df625720bfc09f027e05fc219876112f60c5c292824d139e19ac2c289d1137e12ac28d8675224a1f1c3e48f050dc627341bd860b113e127c09784cf0856057a126c92d13ae1d844bd8ab7167107de0e191a682ff04fc04f817f03ee440412682f30a4a19ac18c82c5169627144ed842d07c6182c87180bf192a057c084832f0abd1556292832f069632540b080d302760a7c09287ad02150bce292866b0ec2261c4f789cb062e44943e486e313c2182c153424d827e027c0bf81f7049a0b145a589e3119e276a162c2f710f109363b09101130e27a418b89e113de0f8c28c82ca83ef0c64880828305ee19cc2e0912482ff027c09f824d125a1d840bf895b130e17647f087b31d1a0c648928b4a82ff0934496852502fe07dc162860b08c61f143e48e930dc63f8459c89690cd625ac153932a858b15548ae41f7862e0bd44b8851f0c16118c0e189370f921f3405f871d0dce32540fe893b065e07dc4d6417f92ce05fc4f0424d858a0bcc126828322ba1efc373864586324562126d01307c61b2c7ed91270a2209341318645097e270c5c4842d1c7a0dec339c16912a5191618c816912a60b2c4a8424d86320bcc12685c18f9a1b9c8ac42c582d22502161c677134d09d64be897f232e2602123c523048d09362318d0322950766543894082ff17648ae80a3049a1eea04fc13f013e05fc0ec89b104ea275417a876112f62734363925483b304fc04f81d90586241c4dd817f13661094302851f12ee20c405f8a810dc61f241b088348587076409f809f02fe1d844bb89bb0c0e0c8c4d980e708622d7c05f8c95065e23c431541d9827e027c33981d902fe0b14161833116dd0b0e18c8b950586181432242c5972a05fc18b860704f60b0c1978905084a268a161cc95017e43b4322427b85563ab43e686e70f921c743e387290cee3dd416282c32422170413d4673827e027c0bf85250ec219cc4c285010632277c30584630f921b8c4f686bf8a3e0f8c3c282a713ce19ac4e44673813e04fc0bf87610ce61afc4be88e70fc51afe17a86bf0d8f1f3437382b51ee91afe92a8b508ce71d841978c95017e19cc18b8607114a2d7c4ed467392fa0c641fdc3e30c0a204a1fcc171121d0fb628c91a2847705c448b417f926a05fc11d83ed13622d044a443ed847610cc17b8eff0f663a3492a901e847708ec4d889bd136610c44a483250c0a0f8c87180bf019225dc00885231dca1f2437184230f8e1b8428087c50dba1db43aa8157061e23c41fd85c91d961afc04c865107f219cc1f689c28ce70e6c3c143ed91e22524291832507da26dc0a18681092234aa1f6c4ab097e26d44db845d07da0b2a313c4430b4e189a11dc283086619cc13182f5203e0f8c21892550c0a0c6487187cd017e1b9c008823b05560cd21fdc43107c623ec1fd467383ea039c303901f08623712131c169128508ee0b4894683f724544b791cb13bd027e09f809f03f507560518b1e813f027c4dd81d503b305c448a41d58ec225bc4c281c313760c5c17989d5118614044ef84630a3e182c3e287cd126e1bec38982cd0dce02fc0a981d5044224ec0b1811d0476060c15282631331027e0ec809f136209d60b8890a813f076413a8961120e175404f867311ee25da339c449106226cc05f83e30a3e18142808fb907f509d613a8831172a02fc18c90eb0c8b05c4486427584ea23fc5df895a84eb17540738b8701722d9c3038c7083b31d840ec89b112ca25ec17983170386181c32289a104ea1ccc155862c8c8b1d844bd832f13a2325428d8a0e83b307643b089770c0e0c8c4b085d5136610c48a941d98ec207642ea895b0646181c4b380e707c610c487180bf192a0cbc4af86770c571a0473241d98ec207641798b87062e181c3228fd3017e325419780a30c5519160e1871b0e26461a315c2f3170e459438987350f4218b43158b7c89a3181c5e241fb83f626c4219c169129907ee0fd817f82fe255a165c4f90f0907ee0fd89610baa26cc21886051292148c1928ede83f705a40fd428382d2256213cc3e308622e7a123c60b019224da0fdc957129225048ce894e83b325bc4b0915512cd05fe0b489ba827f274c09f824703b2052c19581fb13e613fc13c830725160cec16589131762260c0e289dd07c610cc0bf89a921821f143aa8e931df6265c468881d142105fe0e283070296) (ReplayFast.packedGroup 6 0x274282824d24ae0c2488080e501722d9c0958911121a427c48086750c16318c0968c6082ab03043408675198d0306060897d0186250a04ec093013a242c4e889cf02ce2534984882d0e1e04bc4b289d7060207ea04ec093066602740ff8155105a09f448789d9239625a213ec303261204bc0fdc51b0cea455c78390da82ab024c04e833303fe3b0415281550962055433a92c483e30c94521409d812602743cc89e9049a4c2409784f908ba146c5e391570eea1b741f189e0813b495c880870f08620554095809d122104ae0b38943129e177c4a0409d91fa2434480832507c6182c2e6409382561e6404e89d51216275c1818167129a0cac2928b9b261247e405f851b0cea27347eb86050dbe3b4474589650f8a17241838e930c9607c476190610062263c0498f231ff10276095827d122a27d427f8177060602745cd81fb13be10944c2864b0b921a0c35a427d825609f42e88799052e44343dd87a3089218ba14bc675221a1ecc579890c84fb1e6428d824d173602fc5e389e106fe3b443af886684f3195c17e88ea84eb146c33a919922ad093648b816712b10766303885082571c3c095819b9216059c4a6415592a2059c487412b8e1e05dc3678155222a039c095849a82ef3ec448a4155814a2e4c2bb870f0d9e0c2446d85fb0aa619f486385208263027c0cd813f0da20224152861d0a7212ac0758333026205541959309105a1d844968b4902ee0d0453a85050e1a0c142d284c30ed20e5c2a881d913a2116433a8e6a83b310c40ec82f3049a19d485886a283b327844f7897113d209f44cd4131813e066c09f86d101120a9429c84ab054e04c44e8894d13ae19d40b6d1470f8a1f1c74986e10d46169488c8640826304fc04f819b054e10c43688089054a14e40b68839222a0c4c1938681059613fc098894f12a60f8c33a8303086639ac4a8842d097e252a098c681028612ac0ec84bf138604c44c089db07c610b43058b9e826319d47358d2d085a04c44d141d9859610c413a82791db20a5c06489d882db04fc04f819b054e1b4429c81d9097e270c0b6894f12a610b41bd86751cd61c1c71e416d827e066c04f86d1054e076429c84bf13860c9449890c717120c140b6896b13de276c4ca80a307c610b455d416d88e627844b8899b085a0dec2d5818502da38d49618d3c83b31b4429c84c303b20c148638a7507a6158c2e0810a84f3278c87c89a683b307644cd89ef12e209e44f442a7a4ae462c193842b13a20a9c4a6442ba3160c9c18984312202495c215894f12a6250c4a089470a020bfc1f1860b0386116c4398951161a2512215d18b064e0c4c5c985db014a440436880890a7210ac58682ba82db19d40b6442b8d02050c21892570112130c15d81350b5a18fc301842b07c6155433a86c90f921c742e6896912fe0c6c4d245cd89f2116a2aac98112d6269c06481c31241116e33a90ce8857276c4d1904d232909e644c87712175075628486cf0a6d066e04f813f033609e40aa832b0a4a2e6c98487610e1e02fc09781d513aa27b44fa89df130a13fc191860b08c61d7c35f41d5886223340ea89d112f6275c1b085030f8a1f1c74987291df62b2c4c78e87134107560ea8303085510c628d851f13b510ae77f92a90f661d6c5a642cb93c227bc4ac8987030226b2153c9cd12f606044d042798b9a09e44ea89ed12ae27d44ef851b064a13fc1f183031db2449447589e70f8a194432b85050df63a4c36e89991fc2116c2e48045085509e62e6830704f20ca476781c5054e27444a689cd13ae18141818503178a23ac2e486571e0207ac4c78745095e050c3408b3b13410a9e1538959129e254c886867515e61eca153c2a7059627ba153c2a705970c0c2e884ff1dfe2f143d986051d1a1552153c3250a460dfc5e389e105963a845af83e3086214043e287c9017e1b743718faf054e108c7ac89cb092212fc72b427984f227444a689cd12f6275c0c083030a0626844758e870cae263a13cc27912b2253c4a183030a3e4aa213cc8cd0a460c9475087c51d2624fc13c8aaa8b9b2e74367918b01ce0c9c24d89ed12ae277c4c281811355126e34088cd1d060b0e33a82c2852f0a5c5ab8e8f21cd0a5e76c89a4833703ac04f8333027e066c0aa8b9b26121d843878177017e17f43848f71052e27544b289cd12f6126c4eb429781ce0a5c4f6896f13ea261419181a8852f293c0ea829712d62d2c4ed849b864619b214bc8cd0a3619d41b08de30f920a5c7a986e30f46363472588610c4e384a0eac8cd13c2205c4c3419b813e04fc0cd89d512ca25344e68e9f0f8a1f24749871d123e25ec5ce8eb313ad066e2e6819b13da255c24d89f48337293c0ea894112b2253c051819a83ab293c0ea896b13de210418084ff17890756527914709361f144f089710eaa14040ea45cd973a2e4c05286cf11b615dc2fd85530cfa1486073852113da255c46189df130a19d430580c9190e330c2e0d2ed011a03a2290c8cd1d0619d45e58bc912a614844ed4555929e451c4ed42cb93c227bc4ac89e907c6147c19282ca89370c948a381a90f8a28144b741d983b20c941798473a4d60932179c96b13c6460c4ca419ba2ba13fc59e417f88ba11ca04fc13f013e05fc0cd82f3126a14944d89101137a13fc41a851b120e26cc1f1842512ee0cc44188161017e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68c295842f13420c6c4b241a3a572457425989d0804b0c14195860b08c61f2438e855506760a9474387c70e5200944d6867706360d244b8812f015e17bc8ea8160804b182c23187cd0f8a3a4c3e4871d0aaa3a1c3e5875906460c1428a84f706061ad42e481a3004a17661cb8435097614aa0d1c3030bb2066418d81a321ee02bc0e085df9ee6041a2ecd0d91349068e86d8968804b0c14195833b054a3a1c0d18323029600942ef86810bb1177e0e1872f0442176c7cd831b133d176e275921c8bb325ac4b18bcb12be2dac7d48f9b16b220822aac32b060a149c58740259d0e0cac05785ef110a475401285548bab05d42ea45d796ae26722eac9b313b619d474389a30d02068c0cc8d7e8b9f05d42e7851509ee17642ea851509ee05cc23187cb0eb24b2c97f844d0bad175628a84f70baa17660b9885f08c61f2c3ac85d68bab145427b817308c61f143e58e930eb2245c48383030d6a0cac2e490d9121e17542ebcc8b0a55175621a8909237a0d8c46491c68b9f05cc48645cd89662a4a2e5c67510290d1e06b834d06f20d1a012c017237a00922e0c5130fdd158e0e390808aab0d3408291eb02c9154601b8fcc8a6b0c34331925b0f11148636b92488a1b3a4c3f3423f815e17bc458882683b7054c11f81da8a03140c17c80a30a0245743d987bd0e561b948b743218642448a280c5d901463f648ae421da1e6196c08f821c89ff172479f44f9865e1ada219c4fb086510ae22d842a89370b446b0445b88b622745cb445b875a0ee41dd8c308893019c79d8ae4885b31146c183a7187110ae95f8c4286ff01bc0a0425d93fa06145044235801a40420e4c07d00f6009a098c1c50296016c06d888310563ba40088234825706c46bd400980120c3c09585ed026202bc763882721ee3b2c16d81c919ea0dfc96b813504ba40f42d6847b1172180c2cd8f3d13ba260c4d4842590a2118a1bfc12b001204c441385ed19ea01246a88ec6825704ac1bf813087db09742bf437f801217d405781ed1d8e1be41a1810a8257002497c80188013002409892ff13720c64095830d0262002490c86510bd649144f284fd13d60d5e28d84b108ba44943c287c507c21db41ab903083370be40e1819a85e71434179433f8d12352217ecdf91c020e9461441d986321c8204fc4fd013e226422e80990ed61fdc3c0412b801204ac97f8018825725b44cb87a503b2480c095882b025e0dfa179c5eb0595076600487ff250e07644dc42cb86f20bc2120c32f06960bcc0ae41d985ea4acc4f54009801227c20d4c5910b69031e7ef8413020101562d482b3018d002600483090482076402a8e7310563a1c340813f154216a46ed413f9e8a401c2ac4055801209040ec832b061203ac07380a100aa04fc287833b06820a942d48dd7059606a43e7902f154237a20d4c5c905fa18a433b81a90f3d0b2e5398a570a3e3aac70387c90ca21e8c94292e2827f015405080e71dfa04fc6ef82cb0baa289c4228a2e859729ac4228a98827f236c64c405580120764120832b06121a9c1148f23056e2cfc19f813f1566143c8618055081d07661208009061207647398e87054a2acc28782ca85fb16e41cb83eb0be23d742da902d1922164c6e48de91afe36ec3028d00859716a44aa89a9064a148c33b8e070d8a19443e492e30f461724314860513b907661658955130626a40ec8ea280ab0adc1148327015a41fc90f81270532005c02a42cb80123a1c120c241059605e2120c00904820c2473982fd05750dfe93c89a885fb090441580db15660d2c179c13b06f2041a165c0091566265c287830922ce3be44ee86051e8a0552120c24112d904ae4c189a913ba070c095424180122acc287830922ce265c4c181851df2181c7de8d4484733fe456742279eee3512004c00915d2002455686750db637ac7ac8dee844b147c238412b8a3e2e8a063cd99214634da050c607251900264f8800912d902760e68ef280130024050882b025e2b24288833305ea27ac4ee83191dca1f1c3e68f050dce0cd404e8ae28013002417a82b5229e1ccc74682cb1d1a090492a8a9e814305a417a812b0e661912004c3330032143c17a87a513060cbc1a5831703862b5430380e713ba27ac2108b47126e08843e287c70f921f3405f80c71e0a1c743738e9702ba07f419a84df025e04ec0cb82a506f20a6c7a98009013b1b6c3c4919b13c900263898825132e089c112886f013a08e405085c90b96173c208800916da356a178c40d081e0dbc1f3802680f30e5c03c42d9a0560a8a165d25514e50a9e33a90d30ded0a5e16c82e1045a212a13ec0db021106a67468463153d066e305887282ab06146a2413f8d7244fa095ce8d24aa285a05cc11d260d027e85c8771113102761788713059a08e49294019827e027c098801881271fb43e2401981261b4404e8019121627444e6812b0a4a4c24416866b214202e44b289bf01360fb2095c19b0033024c04e85051692024c199801903fe1b440d4812b1072445419380e502a904ae0d48093066600640ff86d10256431c1828473064a2bd44a041a981260ccc00c81ff0da223f448681a9107244541938901030224120d4c8fd064a0ccc00c81ff035223fa00cc0930da20274282827d0a4a2e6c984870f0cd614d405f812f0f32245c4f089cb0956006213ec0930da2) (ReplayFast.packedGroup 6 0x134c73a44c9846e0114293825b0f4a036c415809709920a7c08184c509761b6c2dc8e7102ea26ec2d389ae820702b403e81028993149c12d85170db6175c29a81750bf6132429584b3136d175e340866109a705d447844c98f1e1e447468e930992175c26945fb937610ec4d944d39562221c55744c9945a28ca226c6e90b8d10760b086c70db9096e11b8045089a17ec743882b01b623047fc810923d63fac567825b09561cbc25b425b846e01142fd844d1d0e145c56484df09924a0441588c1060a39cc06d8ff902123fac5678329029604bc59884d30cea2c4415290c7083a3e6c12d86332592086432881970ca626b43c0895e8ca7203c5ab441d8cea1a0428b85270982395c66086531e0a1f1c46c841d16b5194e48c84a708362762269c96b134e27bc17f90bf0eee1f144f18e9322323e6a264c237008a113474383290bf62c440e6882b1592134c26e80db060a431c739814b0a4e194c09f86d30992198c34087350cea3742331c4b709764914246881a899313244608ff9098213143319245004609ac0908b311e721cac52a4735934e1de433b8dda889b08dc0228527089a495c91d82b7054a1fa454d86750e6a12cc3c28a8f06021e043288173120a24342d89149086a1f1448486fb1d26446410247858a2e10f458085b11eae26b239aca9b02e60bfc482890f0eee245a226ce87089a05cc645444d889a16c40b989048bf70c1411b80450f0a495c9668e73054a3a1c0b589470a2e19dc85f87c70dc2189c0a184b30bf61a8c32385ab13861cd43c4c0970e5517ee2fd89588f0b08dc02283051ce60a94743816b12ae251c3138b570cf61f1c37084b322651e0e76b90d8869319dc5ab877b06911e063d592ee8ee3195447542b786520adc3b88b328ef316a44f645db89da176a350c2ab0d411dc691d86d68ed7053c44b4769916a37023afcd7d183606dc6ec475d8966254a39ac73523ee251a3abc951095a254a3a9c32d033e17ca39ac94d12b245744a0472f88c2222204bc1cb01aa0f9c05380968e570724390c109021603641bc471ba41a021238cd1e50211184674286108e1b3e14951425ba322096a0c5cd93181e06fc6da41238246062c964448d86c60f5212dc50b049e096c01186f312461232385cf2920851c2620381068dbf0e9471f46dd82ba05847e691d48d8f475402188c88d7f28d492041bd9bba06f460f46b7807634c2341cc1f2486377233cc2e105a64932336c6810cea19822f4c331029607142f4830b160e0202330c527098212dc73a465b948a05ec25c882e888f2cbc914443d90be111c21e885e8c53018c03f413581b604d436b45e1a08e18a410c44c985c2132209ac30d0bd64864330865d02fa178410c863b0b2a04d2329c0db0662411c2ac8629842a3ba477385990dd1176606d8331029607141858081015e41ec40845cd838a0c2c43d40458c521734012816b0bb213dc289895909660c8c89283030f8a1f2c37d8e930eb2436c35986b50a56254432885c9008a192e542894c808b08144e18045129d17660b58d4d0a4e12cc33a864b161a1b3474384c10bb1192e19191250f961d6428984b309ee14ac4ab86458876253a31cc94912a223cc4ac40c18182427a317c0af0fe118a6012862782d6254a2fdc75d12a1145628a843511f117b6085810700be02122f2c107220a042a268c5d3060213422eac11d1e3517360128ab489eb0c341a241df83be077420643ed8cf20fb2012c02509ea26144be843b0b522f2477044f5804a17544b992811d0e13d44bd861b130225f42e6897489eb4a04743897d130e25d427a914906061f143e587770df63a4c3ac897f0c323f8402286510b9208144bc45d98d0239d22eac0250b9f05d44bb44918a9a499a239c7c908762be2012c02508e626444ca851709ee266421d85ce88e712440128473047e263c27b8991132a170421785cf896623e2239c5cf250200944ca851309ee0c8c4c8899b08c60c0c25987c511f21bec74984350d6a1acc86d898d0b9219444c9820508e6263a2e7c0250aab05d44c54491804a2a8a209c44108264b1a20ac5af23550fb6156913286fb182c474435786f2042a1a4c4f708ba12b405a81a3882a127a012c5cf09ee05d42ea81a300490a661f183488347145414c84630f961d641be81a306460c342938535243217ac4da865106ae26da1bec5150a4e26ec36d843b0f1223d214cc5152502118c3e587590532213c29580cd096e49142e48e0885334a0419584630f961d643e4871d0f8e3c1430583230a2a149c1be83ed087625bc18d92af038624dc4d5819708360a6406689ed025e227a1f6c52b096e4a0492285c91c1203321becec70bea0fb498040258baa173c0ba8024869346bc2488422804b145427b8025137a0c0c23187c50f961bec749875921b21ad435989b50b92194402289af040a068e4d881a3136d08162858f9b06c646f4272837d0919011628a85d8804b145427b84630f961d64012804513ae27bc0d1c42f0fb50116182832b06763a1c23187cb0eb21f1c78287c51d261bec27b814b06061ad435985c90ca2068c50881c1040a02fc907815d09ba134c0978349008a12da1a4c5150a5610bc20d889f13a1011627b84ab008a1222102c4630f921c7430583230f622d8c10241a388c61f2c3ac87c90e3a1f14749860b0a2a)) (q (ReplayFast.packedGroup 6 0x3c02054c14b065a07141838f0105da02c4054822f04ca234c0134349838a497a187ca5f0c0a296a179c47905bb118c4ed42b98576022215bc17b081d0a66030814084cf05ac4a3425b82d6256211fc785030a25020aec38f214201ac0ae4239899e108a11bc5f519e90096047809f004a08144cc84f70cc62642102c0110bb202d204fc4c9013d066e05781498bea0c3c765409f904613dc17d809f0966023c33a814913ea0fdc4f04149811e004433a814903360fdc4d182a9109a04bc328882b1d8e25f444089668337277c4d582a9109a04bc328882b1d8e26140cd896e829319d4184808f0a2600440988149119a1b043e385a905663da20a4c2b3130a1bdc15387c50ca21c4c76387cf12de172458d413181b6090204fc4f7011e1e74259867507ee26ca047c011011e027c27b8131026a2a7412d813f815e234209ac16b0f0904c6008808f013e4bfc27b8513004a2c0c06d882b016a257408482411182266c4c8830113122d5c1a487c513261bec74986190d6a19442e482051fd5027e29387a50022009406d81070aaa02bc05a408f8992023c00892ff02d6256404f898701b620ac120812f055226b204fc01125fe278425984f70a261bdc30585150f8a272c3b6889913d218bc4b8819b038626b45078240811f027c0478d4d046e004429386d7019a173c06d824107c50336191926c813f08dc0088d4d013e173c06d82410d0219d438b82b91b41027e00882371a9a08fc2e0850f0bd6144c0e184f702ea12cc37b8ba30f96027c4ce8759136a0cbc1a582f30276058429584df136610d47cd89ae802305ac008408f82ea26f2008c08f09e200444a689530eae144c0668957088a14ac3c787911d1a1d6c24c894e819b00440478953019a0adc4a88785026a25645a786cd064e19b2008c0cd011e149c0a5832b04ce1734098802501b620ac3258011016a264c4ca8149132104c629382990c960a6441580db046e0cac2938131096e13042bf8239051a031c09f88ac8533173427884b70f3e14d2133c0cd06562d3c13382990bf61f8a14cc0cd04ce1e141958b4f05ba14a43df87e0819b149c3d2808f05322b2428884f1085e03343d5852b0f2212ec37d85e9016a15540ba89b521762582066c52702ea0d62047c08f019a186c3218329129a255c22289530a2613cc293875d0afe14ac33a82a50e561e4a321c5270c86192e41580db06521b4c2bf9115218e2edc11c46439056036c0a58329002208e441583290a4e15fc0a580db00220c2456484e11652223a30dc0cd011e149c3d28ac90a22173427b850109761f6a066c08f09ee173429a80cd0c0e2dec42440cd8b9a03343cf4535930a26044be8bc90a6917060ba89608a0305d44db442f82ea26c21f1c2b90e2e19d4924408f8a02023c15bc26724ae25644a68aef24ae25644a9894d0c36149c76782a50eba253c8bf842f0cae16c44a282b7128d099e92b8b03016a099c4cd898f13221f544ae4267960620ac06d823924ae2c0c1f18b0b0c06099a1f1c96b13b627bc3ea89d084cf099c1f184b305661ec21f1c5c107c645722e0c61b13c22f1c21784b30dfd099e2e0861b12ca259c3218970811f149c3d285011592138441580db0662052c32585e9016a0c440838acf011e099a2f4c82b025e2b2428880db066207142f48081042a180c0cb806d127204ec2aa8175136e267433d822322f1192e41580db0662052c008864b016a1552325c23702960cc406d882b00221eac063817525fa2582008c1c500222e82280c7a10532140432585fa8f5b035c8498061021117ee3c287ad0fc20c8c2fd926d13ad17ee21789670bf62782325d2810c95140614c87a10f0a13dc3f1894d1282250c0f881c30a0225645a7875d064e16c44a347e3a5020b7214cc7ab05311e863c287a10a521eac58b87e10c961efe183832b06760a943df47e193b610bc4e847bf8f6210bc8c089e08f6346044eb47ad92f610bc4be47ab82ea28323d0c299162e0b763c284f70b820b743d089db103e27ba3d0c4b30f3f0c8c2e0852b0f1e3a3447c8d030d890b764c382dd13010a6627b8175136226dc28b89771366182c47c829908c51e16022802512890a663e287c90dc60a623c0c5ef104e19940578cfc8ef3445c3e246538cf6194a2f3c16b12ad0bc628582f08597142c165421d85f60872245c32d233d04c6940813082ff13ec0bf426184c2122a25cc5e709711dde28d919a88b712ac22d4665847e4ab221ec43d0031173642780188247199409140ab81561732278c4f10031186e30d8018808b08dc02245638152158a089c14d0225155e30285568eab09bc50c473596da46d48b88fdf214d1cae3709132826b047c09a4723856606145b246dda2921c8c94a46c78b3a410a331c4b3166d19866868dbf092a36c2321c42f05b917ee0e1850085530aa411188468533144c14c45d788f21bda29ac4b307ed11e623c87c489a723b43058605124d132633a84b30566232a256c2b3221110ee8af87b287ef10ec30286fe87c73e9c3d94135895a190a05ac4f704b64b2c09a85c104b605d44db89b11366258425980a307c619d4217852b07ee02d43c889bd136a1d5487492448977213c2e0878f0f223a343ad8175136e26ec4d88499136504d611b804504b6149c3d280db0992090434081350bae197c32d84c50976) (ReplayFast.packedGroup 6 0x2b6444d8a38824b1bdc3e387c91e0a1c743bb891d12d104463b0861d01ce2e6c06980d726120cac17d852502960c1c19d82a5061e14cc14284ab024a02bc08582eb039201f41e784eb0276044420682ed0576008c96486510c0e109415389da884b1a041f4c3e907f719d46f443e9884a269a092c14b06560c1c9848b9b01ae0cec14291d30a4a14cc945862d01a60fa41758125083e04ec75f82bb0062222c46b826a85d7042c0e483cf1d7e0bac445430f8a0e006217dc2fb061e18b43b0861d01ce1c3c98480190a7a12ac1fd85e714fe298c2bc860d086e169c7438e5b149a3bb432b8e628bcf19d43178ed114ca1f147498eb31d8628842f38a4887f729dc5388a610b4e0fec7598ec31446292c2f3c0af1d0e157c08543fb8cea1ecc3dc8e8d0dc22d5c34e8a510cae299a187c3fb0ec20c3c53c43fb85f60fec984812f0ec209d44c043fb85f61c3c3b08a7f061f0c3c17d870f261204bc3b085e7061e0bec3139308861f0bec387851b173602fc984876114de29ec1818605061e0c7c529813b07f6249453443fb8ec21c3c53d8b9b0a7a130c1a3809306c10c3e3b082fb0e1e29ec5378b9b017e3b941fd87c514d23a4c29e8eb31fc2130c51285c9015e10341e7810a85f71d84308897f05f618b43b08319130225f411c897885f71d843168a5914ba1874073830f14b60bec11c831302b918be30e860501ce428417d462d8a4a19aa308cb450c221d844be462b8a12130c7d146118c221494315862702c118ae19787610c3a039c28c845d003214f430292550fae12ac3e384fd1e0a068c3154627825e186e33a87770ef63b42308c76112ed18363408a630fae10dc73245e784ea29da11cc675047112be7cd84df0cd50d467c5826709dd0b8e2a0922e83d73c9c30840ef829a03bc06c802906f20062077c2d506520cec1fa85c905ce053416a832901de235497a81eb016228d41a886bb00d20b8c257818924ba0fd42e4814b0bce183432086d10a7518365b883f5029605dc3128b688bcf13a47bb817d0d02450a077c14f029603841fa85c905aa4b9c2f38b930bf603bc1fa85c9211e218a2f3c14b0a750b8e17185e700160d422fdc6d1218d17a6014835105ce0b541fa85c903d646e22f3c2e30f163f0a2ecc1571a29175e69486ae81ef03dc63f45cf8d0230a22e6c4b1096d032627980c90a25170620d84508b6302bc2f7840c8ad30f4401e83748a6b0ec429a455b93921b2c215427387661cec3be84bc8023004413940a180220282004c011001106d600881b48aab004440042458022091229ac0110ad114ae0088adc8a5300445454527802228da28bc01124051456008920a8a2700444aa4501802225b227bc011144d13ce008898288a3004422844f180222b1a25ec01109791166008845888af004422b44cf80222a0a264c011152d12ee0088a90896f00444f244b3802228fa254c011157d127e0088a1a8933004456f44818022282223cc011137111ce0088aa488b70044515444f8022265a222c011151910f600889ea886b00444d44433802227c2217c01113e510ae00889c6884700445174421802228ea1fbc011089d0f8e008891286fb00444ee4359802228721a1c011126508e6302837b096a10dc11c406f80de01841ec43159ed62dca00cc01100310bee1bd84371c710bce19286050cea08e628c86c90f8e1f2478286e30472127a16ec6e904350aa600883eb0031099e35486ab00e5097600891da84b723bc761423f80d6323a102c507090107fe2ad87ea83f312d48eb41c789560a9a0cdc31513f1060e0c188e5166a38343498e7a830719443468b351cde1a6470741759dca1f34373862c82e710ac22d8173172e0ec47154173877a4b620b7c01104b905ae64e80f51b2905563028154827f147421941358cea0c948bd413189623de40bf40b5a3ee1aca04fc0111609023e0088aa0808b182421f8ec4804b2a9c008c17502d6011405a8011026204d409f808f004a036c4ca82410c1a027a047c16f016a023c313416f82e605bc2f3816b026202d409a813f128a1ac40224173826204d402286ad15e104d605a852703061e92098c135026201141798980826304d405a804502d600942eb8942816b01140ff8173259a04c4486804509ee19d425983f7122a066c482860d0b622a8c21e846f0169066e9658173008a3a1c55182b3068504c60b98901026a01142eb81fe808b0df40088045011e04c497f89ee82630df4022808f0a0101161be801102d601140cd8205105604bc1ac82a90262027a0cdc37d04b600440cd816f0a4e1e9409f8a9d0a1e0c240b585e722ce06143228d3c808b0df40228025130227b42bc89db08e60b720c1c0250a01011609a82fb06fa00440b585270f4a096c4a185e70612143c19185170f6e1f14389804502de070c2108a7d0442251c19385db047e0acc0fc84a9242d011629387a5026a0bec0228011015e3b1c2fa81c70df219449808267054a060c36e437d951e4b2c966832b169e05cc48a84f71222322c33a83f7121904fe008813f01690d0e356879919162c8a187c37d061d071e1938309015e17d4763833b0f824c041a181c71aa240440804205840a011214ac1c50616224414a81e884cb20ac56484e1029609921acc025132909963fe8b1c8153222c054409f928e027c4d3422f815e))) (q (q (ReplayFast.packedGroup 6 0x195c132827913b60c9476187b31d1a3b9475089ed0c061b4431e863f0a7217242d284ab0bad09e632b88ea84cb195c00c850312a645fc93684ab096a0b1c26a89c30baa447212ec5090011088602d818d044208742818e87089e144c13c843c843b036c10e8b0304822ca2110ce870d5a1b4c124822084971a0c851920884931ab49484231889e10cc35885008443006422785010e6a4aaa10ec32d01b6424c1468818831b063474386ad00b604a41968019043a445428387eb068214e40bc84d709ba0b4c26181590f1222cc10b8f451dce3bdc20483cf037908763568601025214a42278ced096d063674386ad00b6180409482a5065a0ce40c685290c321ee4393844f096e087408f824b030a2cac59682211ec214020c6c05b0da23a1c3568601025206344cc865713ce047c669418d9d0e140c152818d0ec225444c98efb0ff627620c6c7610caa43643d987b91d1a1b842d486a50962254c74f89da82f306347ef803b021505be1a7808482b3196c25f86010461016e0bc8e7305a6431405f832d05a20a74097805b06120224132816f04920d640ac87050f96451c24c4249825e1b4450f81590e0a1f2c8a38ae082df099412e81791ce60b4c86280bf065a0b4414e812f00b602240b786d11d861ecc380815912ad05be0bc8e7305a6016c19682d1053a431405f825d05de3b3c743812f0cae3b0c3d987b90e021c9c0ac816f05660924163926d093d099612e81791ce60b4c86280bf065a0b4414e812f00b60c247678e8704ca0a04381815885030a0435889fa8503181430e85a90cae0acc7058ed31c210996132860505663672132ca3d00ab061402a425d82f239cc16990c5017e0cb4168829d025e016c18480891d0e0974368899904ca282c1398a8884cb3a1c044825d0da226640bc8e7305a6016c767848b034209944fb8a070c0a16a42e98dd71932377a132ce8701120974368899902f239cc16990c5017e0cb4168829d025e3b3c1328a2904e73bd474f42659d0e022412e86d1133205e473982d3218a02fc19682d11d661ecc3808e8d214909760bc8e7305a6431405f832d05a20a74097805b1d0e12040ac87050f96451c22241798112082412e832d1d0e39cc1688309060e0a6c0d082110032099406382410212000c0bc8185089d099636885070212041c01b80851dd23b9c7a281eb0cd20f3c0c1425d865a44a2104c20920d1088e19682d884030fc422a908308b1028e05182011cba0e64716420187460e7471340a39c76387c1d78e4881431804094875112523362017cdf31bea0e7c612402588d609ca008c0a100121874012801101ce1092012c0250a02028c050861d0662036c0eb814b010207147738ee9103200bc2cd888b04023ac415c82af089d08065768103815e0062051c0a108f1009605080db03ae20ac1008223004a097425d80a308e6025c081829e84bb0bac0eb422383ae3acc3d98e8d24aa0df20ebc009085d0286004842f0c3a0284073801100121b4c6f540a181420cac004861d08750286050861d09e2088c1be8eb303ae1ecc8af84ce83af174c1808eb30f661eec74687151dca0b240eb40a38a06028c2e842238656002430e866d08da13dc0508265159220ac21184210966116c288812f0c0a0974111830310e60a040e08197103113de30e80090656198c27b843b81b610ec415466d83ea0282331c0091551028630e86ad0141181e4ef860712f9192e32283a318990136026841b19f21702322c42d0c860ee41d08c3c8c870ef41dd86de885b10b46c183bf075238d22e0c3a50b810ae6219847905720df226ac4d5199909ae1358229057918be23f903e8c5b0e946fe462b879a16e22fecff11d8d0d562fe8859112a0d52313c119028118466938d23073234722e8c5d1167a4432306c4fb123517f642c85fd07620e6461e45fd98620e9470d45e7869a057a2bfc5031789135e26b909a8af3135c84245278a4a19fa1f4c3030a06195c05a4201840218741f4882b0a4e23047f5827d07d1149e41580db0656002421dc6d30afe2edc1a043e98c3a0024050c6d30c3a039c0508dea840300240fb861d0db2080405080e706fa10dc73342018c3a002436c833101b6149c7738ee907d2071410a884b1fea07dc30e843b260208046e5443b917a3d3c21d43e98012187436c852703ee0fa4004842f0c3a3b9c77b80db0482187434385010ba6023c6f145278c3a002436c85271bd50fa630e83e88a4f18141be44f186620024236c6d314d9110e6f292a11bb910ee60f8dbd07563772212c6d91bd50fa629385fd1cc2080621b844309e107de0fb83e90402229454a420188560fa413d82fa83ef0fa44e0842b065e325405f82fb0a3e07dc100896287d310ac06b89ae861f14e47e38532840310ac1a58525065e058409d8201139600642fa82cb0c550806215832f192a02fc17a82fb062e140c03889c10c1208040e08b2708da2632100c31704021c7439b915885d710ec75942b985ee1ce213dc31704f504962d486751ced035e30e80d70ec2039c17d86070c3a16e477e411194da0ae206bcb9b01a64c2430e8111024a04ec37e80191736034c0e480d70e1e141c41b834706f20d9c171840b20860f9427383d8824b1d84088862d0e1e0bec98486810c3a039c5cd80bf025e049430483e8854f010c0854125824a) (ReplayFast.packedGroup 6 0x411c803828d032e04bc15281cd01020f740e880a3200e02041ee81cd051a01b40eb814b03ee14e47d184d904162e6c1958339028a0a1475492988417149430e830e83af401c04083dd039a270a051d00701020f740e6828d032e04bc15291130146074625486530991028e14681430a4a14e42c28081200e0f740e6828d054a050c0e885270da2028a0e8c28d0579028e5608abd01462b12040d007051a01b48f591e3101a050c93092270abe1e5c040876107aa004400484330c761c247b341cda00e0a341cb855f00b5066e03f808700ca0f520c6c08f02f3307407e8dc882af19448be41558cea2442099c329162104862198121024710bc00c92ff0d790486217800907c503561708fc48177364c24a8d0681570cbc79181610276214a051c655096245f204bc0051d9e0aec08188d0807f0014194803f038a3b3c04b839700e20aec8e680ab0e4a1c6204bc03f1d9e0714183832923161d8400289c30a0a12fc33584d509c2138c1768097090e095426d409786d20dac1288253091100fe3b08097097e270c04b84bf0176417c07786d1065200fc169833b012e12fc05d85b90a5a00143b081cb05d20b9c8c580d5020e2b3c01b909704323b9c09186810146050c84e812111c6055433a81570fc9048e7c384048243238c0908cad073232ca090c3af074632aa06ac4bf0b72082c1038681039a0b843b085a301aa1c9415d865f024601ca06ac1430d02191c896847f031902ee04b84bf000a1d840a1803f05c203bc084810b171202ec1aa847f008644b439240bb8da216e204bc03f039603bc368876101aa042408580d9012e403c1b583630175035626a8505000a1d840778329007e0b4c19d81cb039a1b448c588af02860aec13086470e4a009c0e48acf0bc2018c2dc836d0bf2270c340864d0b5622b406a8d871c92391c6918277033503561d088e2812f2e242dc89c300b710b432286430c9630ea01fc019000a03bc340803f0da20ca48c5876100b6197c0a18647012e02b41bc8725241a042204bc7890a0a042c90681790596102c84482e30a91016e01f80ef0da20ca48c5805b0f121c84906817906f20b2c592908880b700143b08143007e0ca489682d1117d00fe28280ef0da20ca48c58761000a00fc04b805b00724834013814d0242045406a82e3164a0744242852d097e01c4795813307ca139c34089c3031b063405141d185c63e7c87f40d58652483401c84af0109016e01f810b01de035408484bf00e203641bc832911420ce423f870b0ec23fbc02d418d8cea269c4a9899524ca27ba0c2cde3020337a43108dc881ab00fc08480d902160de408a81210652141407786d1231600148a284e111420ce406a8fbb164a121206ac681119212bc24185b9030500fe194803f01aa0364906810081ab00fc194918b01de1b442828005020e042c385868100721c940428121022a12fc15d80d509062de40c140d5890a3b4c1ea403f8652001401f92ed017603549144179807a1c6a0aac611075e0e8c68d40ef86520014088405b86aa270a02ac5452621001619481d701de3b047678055000a462c3b0805b1d0e05e40c281550cae27d20c2c491201505561598d4f050206145238a01148103be0eb805b06520a3c077883903a103be15281d700aa001402d867102aa03bc32b917d095614e4368896e82ab075c152800500b619c417c81550cae06340eb8055000a1d84281895704f227b20c6c6d10a7212ac8be415580aa03be74381d70652462c0bc805b051e27d436880ef049614e43e888a880ab00140eb83292316016c743861d031a01541478f590e7e05e44b8815513c101560eb818d000a0ca48c58e871d9e01544b841d19eb23bc20c6c0050cae18740eb83292316016c743821d051e3d6439f81d10b221244171818c83a318740e8409d842a027410c421d8652075c19d82d31d9e18748c5805b1eb2085c0d081d1a01619f42a2880b0b6606367da8dd90c46379a002ce87000a075c3b0894481df016c14781d71d0e0ca441c86d104ca05e412585390b2e409c454400580b6063414781d70652462c3388e87000a07445b087c51d26266c00c8eb31fc243644cc85c913261b44132864104961fac2cb9017119100167438005038a2572002c1d706523a1c002883912b9001602d818d051e0ca410a80ef042e165c1438e8706523b9c7748267000a0c1c4ae418d9d0e075c760899906523b3c8c5876100b619c40c68a0b13ee3acc3d98e8d1da2281a0c6ce8703ae3b044cc8ecf0652462c02d8671133606344ae41d783ae3a1c22741d783f2144c02d867116c21f147498ec303ad07e60fc805b0652087493e82219056401440c41f983f209240eb41f983ae3a1c118418d85ca3aca0acc2b3089d016e02d8009044210ba02dce870652462c02d818d13ea00644cd89ef178e20e4368866512e214e43f589e1030a13740ac8b8913960dec6af418d8652462c02d8e87031a05e44cd8971178e06146a4418d831a3a1c00c8789015e003c451418d80b60ca48c5876112b2272c19289e1047227ba02dc05b1d0e07e40c6429d9baa18846eb4281933206144ff4265865217ec368863d05a614e431f856f042e12fc56b85b683f3006428183030ec20a941328945132a19d48a387c50f8e3a4c37086b50b9212bc0fc898c84cb140c1818761054a)) (q (ReplayFast.packedGroup 6 0xebc69d822717f60f4c69e82c11a72400c01e8ccb0006474407f815118cd089e1138d3c84871d241c14227875e34ec1748243079a34e407e802d05d2014c03c80190dda1bbc1f58f0b0ece0d741c185610832089a121c3af1a760ba41e68d3901fa187414e83b11a86161c12143b18c3a0ba414e8d430c62351420c836d0e9233da1d7c3c707222fec69e8335203234e21bac00b06e90eb682f87f302110eae05981d6875332647fb425584aa247a1d3c78322490e960979308844b182c11243a389f61dc20cdc19b02b10e861a792e710110e7e00d8950873b1bcc64481e71e1d0e6e15686a2826304c486d4399801210bc1a5850309e60df400c84630ef20b2a1cbc1030da90bce17d82f283a702cc0e942f381660ce417943878ece0d121c2c1791229074e0e98e3287070e5c2284381872e12f21bdc39708b10db61cb845686b70e5c1ad435d872e0d721b5c397070d0da61cb838486b30e5c1c04355872e0e0a1a2c39707ed00861da802086870edc01043418766008203bc07700410cf621c8020867310dc010433587620082190c3af00410bf61dd802085f712d401042f98756008217bc3a900410bbe1d3802085d30e9401042e787460082172c3a100410b661cf802085a30e7401042c787360082160c39900410ae61df802085670ef401042af87720082156c5ab0041006e258801a824304846cc40df9e52037a000c3a30001065e27d8196809b0e940264175863205d2100c3af04010a7e07985c0853b00b429a42878b2a4242077c0ef06790a068938008819f033c088427d8ae615a206bc0d7002109e617d801084ef2e740044265925a00220d1c51b0345098613386ea84bb0eb401042558e3e0c82129cd951b3618946cc4251908620d48c687988497059c50942499dea3a820e5c6db0dae18740e5423991ba12542498d16846f342c46e84971b7505fe0e2830706520bb200dc01b02fe195427d82c10ede446a110c4290041085631d891503ef3ed40fb829c83f3304460a8623183107de7da86230c4a377a0b7c06102dd050603091eb1d6a05020e8c06705ad040e0818018831b003c00b808482f3169c0104103820600246ae85fd046d05ce2d085950439022600486cf0111040e081810a82bb0024367853882b305cc1ef8020824304846ca4157983206bc6bd413387a616e2090c6231b39044600481f681df097428481f681bf411c821821481670dec010400187ee15543b2800115cd02a62f780a881431b44077402f8d0200bc045861d02421ab43cc83e3086a06347cb8b5701be1f14749807f22321afa017c08b005e17ac2f780a1016614941f186d7011e1a0473580fd01ea31742a88cc6816700bc2f7808b066204440b040a1805e17bc398808b25ce0cc405080370aa202cc00e844681431a04047808b02f20f8a017c02f0042022c198815702ba056441a80db0266149464a84af1fb61a0406e8a35016611bc050867502f1056604583311d9e0562099c61d02421ab4099415d81160cc415d846f02b3044420e415781160cc405888c1083904ce28a813282233fe446080b2805f00bc088850716920af2088c11101160f8c03b808f072e1a0426287f518a104460458b8e810705c4478402f805e036c398923b02b100be1cb8b89011600bc08880df072e020c01e8d931b2a0e646c8402f8222037c1cb861d02ba07440178f2f02ad074609086ad03a23b3c099415d8a4a141c0ae853683a3022c1f1921517c5057608880df072e187404581571e5e00bc0ae83e302422f8c35686d71d9e48520aec11102ae0e5c06f8f2f0d96022c3cc86810cea0bf20abc397066205740ab41cb8d5a04820abc3db0c5a07446fa4133811e1482088c397011604445cd92ff0f322e24047868106fa0e5c262883a8223022c1988111192a0f8a088c331192a1af206dc2b5055a2672017c02f1c5230841d28df0819f0c34365834480b70f7402d802081171d84008843301b60cc4415812f01162c0c0fc8121019e04cc13e84c11ff223042af8acf00da04442ac860f0c6a10540c888ad107e0c0c0fd84b68267036c08480cf054a1d84008808b03f2048406d8433011e2c0c1988e9709ba20ac5988ff90abe2b3c78d83630956055c5a940cf8ec2022c0fc833106760b4c099408b81b620ac06788c10115033e06d82410031022e084882b00c21d840088433001202141cb86d70a2a29141ca808b053e0af40479248811720ac06d80eb066207d40458ff903960854110828d1c0638546548dfb0b16033a118c69119e208761ec8355004107de1f181f70d5a048421a831f0b52155c1be420b8a463a920fbce871755075e25384cd094904d628e813483a30ef41d28df681a311d44464021804203444d741978caa02d2010c42b1386065c0fb80210da22722010c9c30a4a14dc0108538832f270c38787990a4a00644e58731228a272425581d10f521ecc76186191fc23acc4c686510b92258c0cb88bb07da267a0e8c9c11d1a270c38780190e6227242b28798839b1ee43dd87270e2a1c8a08fc5ef0c8103460e689c30666034400c81f7106e156c08f41cd839a002408f41cd82e20d0a0cbc50726120cac20f862f1e022b44208411f914a2b0c17b84a9066620d418c82b513861d8453183350e663a342318ab88147113c08f84b681032eac00887a480db) (ReplayFast.packedGroup 6 0x3fe419580d70a4a418202bc01300aa032430280b5025e015c05880d70a4a19ac0a2843f01ba0b0c3408dc881bb2e6c06e80190d9e1bf46e28ee7047e3d1477b86bf11bd02c602b8055019202d40978143069e001438683a1000a00643678013016210341b18f97028902c619485e1000a202c2e182e309ce3c9c16f86290431015e04b80b102861c344498faf159a015c0cf85e902fd02c60e283070192025c19480130c0a02d400c812f029614943c38ecf0cd60914142814503ca0bb421f81e9177a02c43ec8f5905862f02064c013019203b6009867507c610fc77540c9825e006400881430a26001422484f304aa087c28040558026006402a814301da216c1f180050892032465340ed8032004c02a814301da001407388cd1bd503b605a801900260154097870d04960e8400c853909ae12fc78783cf028a10fc07641458c36243a02ac0d7106e015205ac0b32142004c19c8db080ab216c1f14013830224547b68181086605dc00989ab13da149438789f503f6279c33582fb0cea4c240978b9b122a277c3f9833d0166075c3ba8e930c3238ec14880551dde37d434b8e34802709bc219818102ee1c3c4fa850306060cac29291f926122e6c0a58915003227b44608ff9028a07ec05a80130232279c328866b00e2474494b8be2830310cc0fe81d50a4a277c4f68957064a097c4d58181130a00fc13b89e703f627d212fc433064e3a1c8c5899924da27d20eac1fd086600648a284ab04e2266474389ab0cee07544f3866b007e097c4f689850f8e3c1414e89570302277a14ec433261204bc1d589de83ab07f4219801904e2266474389ab0cee0c148a284ab03aa27d486c86550f6645f474682a522720cec195895684e310cc0fe81d513ea3b0c3d98e8d04be279c0fd89ec84bf07f4219803f13da1bdc4c241fd803207f44b780af04bd07f64dd816912ae022c4c284330a4a0bd418c81c313be118c30582250f8a1f243e680bf059a1c743738e9703fa3dd419782711355097e4dd816912ae022c4c28433003220dc08380bf13be08941cb896e83f710cc1818ed903f60e944ab424b8496445449a424b81ce03940608177119a3312122cecf11160a140bf41f3859e40a20d4c147226d05c6203863702b105760b8824a822730d41608c408197389c71d82d91891016602c82fd05ee36c202ccc0f05ca3042028c0fb1a7e00945fd804f05fa34f2027c0cb004a2fec07d8d3f009e01440298cf31a5e34ec0898d37200e35043478058822700945fd80511a5e014c69d85a1009e33cc07d8d3f0d321a4c6a38f491a91032e0898d411a96091401280cb1a76164c42190430211032e07d8d3f02ba35243458d471a96044c6a082451a7a032c6a2841913b505766a5815d1a7600641f581131a8209140d48573205a34f430e863503e635143a68419070d06a601280fb07ad05760898d41048a00945fd80fb1a7e0f0c69c815d1a8e2ea423487430efe0e020aec113211a3502089c02501f634fc2d282a880b33d4c6a44025853a00941e88d4101f6016469f402581f634fc14e81a90796350434a8d471a961a3c6a4869b1a6e091469c80251996097c42a80650c3e1e9c810848f02ba0cdc15d8fcb000a150c93480192602044a0d4cd39048a34f414e80fb1a7e34ec1ea833f0542351420c83590e963c2c1aa8d470d16159c6a48d4b0352350a1aacd3b01f60a741ea833f048a34f41508d4508320d643a687671a7215c41aa861d0c423d1c6a58d430a961ae42fb83eb070603ac3cc43559a7a0a741a2836d07e20ebc3cd42a19a7603ec14e83d5067e34e41228d3d1a7e3d746a182a11a8e1a6434585671a6e352439e90571ee234bc02e836a854303ec14e82a107a90cfe07d8d3f0b16161c2c68d491a8a34bc82b8d370d32351c150c0cb1a950a7607d8d3f053a34ec1728d3c853b0a8407d8d3f0b2616746a0868f1a91091607d8d3f048a350419f80598d1e1a5434d8d491a8e34dc7988d2f072600641f58d3d00061b1c69d805d00b1091607d8d3f05f612c41aa824507960f4469d8493092a35246798591096e006428583b31a6e1a646a3839305390d5607d8d3f06aa03ec69f82fb003234f41f584b1071233cc24a8d3b07960f0c5fd8d39009e00b41ad87470de201e4079886519190e2607d8d3f0032141c8468d470d3234dc1488fa30285091619f80fb1a7e0bec25884b700320d8c28583890b22091467983b31a6e1a648468d46848b03ec69f801907d60bec25884b706c634e45fd802d06b61d1c378804f048a01e21d9cf430522117c242438981f634fc1aacd490712124c67988e11a750cfe07d8d3f1a820aa634786950d3635246a38d371e6244aa14ec0fb1a7e1254679829d1a8203ec69f86950d36351c7a18d36853b00646a280fb07a234f420c837d0a7215e40d48c8883e70dac1aa85870b1a106c6a28d2f191a18d40f9424581fa34f207dc29d1a8216a407d8bfb1a7a0a746a082a9191a03cc122833f1a750aa615483b31a750aa614e8d4101f644ac09c8bfb1a7a014c1548058876703ec19fc29d0403411c89540fb853a350419f8003079e34e469e8a3518ce03ec2d4820081f728d407d8c6680b301646a283b1883215521d7ca3518cd0cfe19f829d1a822fec1598d3c867f0a746a08d3d06420b9c69c8d3b1fe2416419f8d46853b)))) (q (q (q (ReplayFast.packedGroup 6 0x30e13582be816b0d8c25f90868163313c1748e40815733ec5fb81af1a0902a672c833518a5028e1908343188d027e5c8812910d6336204bc0970a4a4514197834b02c2130c09d82ca81372f2c4b5896909fa11740d140978a4a0cbc64a816102760d1a049c59304d9023e0e58da281130f9c2f24057813e0f8a02ac601014604a46724045896e0c5c30640058032001497f80090e6200bc1268019000a4bfc01787990cea002436880890032001497f802f0f3201545008167120500be02a80450032001400480a1005e015c4c0896b0386091a02bc019005e028497f867500ae261c4b881c30fbd015e33a86d10a7212ac76082a502d901560228019000a4bfc00486d10e62254c4ac867500aa23f4050853900ae07c44a8926d097e251405983ad021a1a0472840558032001497f80090e6225644a986750da201544a28089821a1a046f740558a060c0c33a80190cae49b476182c90f661ee43dd87bd1d1a1b8438a86e506c2180c31e863f261a17242d289410d3e026c0ed40458032001497f80090da21cc44ed894f13c23b0429c82a5095619d476c914713b21f1c25f86e1073500be2f786d103fd001600480190a0e004c02a9309005e253c00289670e5a2784181850302ce243404b80af119a17940548bc4800b002402a802f13b60114984894f002602244f08eb30f663a345ab81671346001448640898012015401789db008a4c244a7827702ce2432022d309129e1474009897d119a039c2ec8470805f004c004802f008a015498480890ba60c0c302808f087e3b6a047c57f11f902260098009008a02ac02a93090c0a19d41b087c70f921b843d1824d014a1b3c5c986510b923cd4044808f0aba12b4481408f8612002436780a50032141c096908d1cf1022634084771a5901160178009002618140228ea10f8a1f1c3e48e931e0a1c7448f8089011e001401f8eb313de26b425189e8811f3acc4c340898012029436782770112194429c8981054a12ac09a4045801200bc02a93090026254c0228959014a1b3c13b80890ca214e40478942808b0bac75989470f6600147468463128500be00480552612004c00c8507005e01144a0872d012e02bc4ac81f10bca3b940499054808b004c0048019005e181402a93090a0e3a843e28e93008a25ac3968097015e27bc2f28fe10153172482a4045801200640178045014a1b3c39682770112194429c895b011f0a940e340458012006401780130c0a0c9402a93090a0e01140588097015e039c08385e5021608d404a9055040a44ec1e88efc808b002400c802f0026181475087c51d260154984803f01ce01144b88fe10b9212bc1794045815e041c2f2810b012a08147ad845301660ce471c402f80120154984801300321814017872d0f32011447e89171d423b64179850306061f1448784bf0a190116004805526120064396879900261814218843f02ce256433a83610f8a1f2474986e31d8643647f0894512a2172402280bf01823ebc194923b038a3d645c08a10808b109c11083e11f3500be47f8167128100260478435001210bc022850106fa00bc1758012805f023c21a80450a0200242178301087a0df45ab81970f9212dc38e802f09e6182c18d402f886a10f45ab87cb0e0a1f1c7828729003200bc28981430a560c74873844f0186191c1f1878901660bec44f408f9d0e113c0228009085e14041be86571daa118c279800507c6026c0e6861880130df421e801900124bfc076404586fa10f40478019085e143c58980130c0a0d843e487a300120f8c0888349008a13ca047c37d087a023c0548435000a13cc1918e8724da113a054c019015e0c1c18f8b570f8a1f24749871d1fc2172411781ef09e6070430581990bbd023e356830706fa00641f1853b02960cac054833b1d0e11b404785ef08de284427981c1018a2172054c43d07c61ab422781b50a7602a41f484348153006405480cd09e502c64b883a712d1015e181819716aa04c202ac055087a03241be40558026006402a80570e5a1e6406b809701b9015e05580d702860c9c002918b00ad02ae3cc89110e1e1b0a02bc79912d627bc4c080d70a0613444a94055816a01540978013121a031c0a5832b0a4a1c3c8fc813d12ce02ac3d98e8d01623b3c142817f00e219ac02b40b18dee25f2055c70f13c20c1c281832b0a4a47e45cd814b1df643647f0899113b21724335824500e202c48f880aa827b1c3c4f080131d66026c009870f13c21ecc3dd8e8d0e2a1e341649124818f015405a890d02ce253a05ac0550026035c0a18327000a3a1c8c581f113c249b44c8405793c209d44ec40558026006405a80c900ae039c02a80c701ae03760578449020d031e18380b1064e181400c8507025e031c0a58525173604ec09e8ad10cd647c416b81450a7e10fc7c58bbd09dd031e302812f089203041398cb9087e23f202ac0570032004c05a80c900aa1b3c058832701ba1124073812f018e137c296818107423d6c0bb41818212041c0c08c8907a207da0c0c2e3080e0ea2063c0570032004c05a80c900aa1b3c058832701ba112407386050a0e04bc299866b02ee04240838e87018e0a641e9814d023207dc1718401238613bc471932917a105de30280c1116e051206ec5070296035c292866b15a2471c207846710160b8c1a840b18286) (ReplayFast.packedGroup 6 0x82e8a2800883ff21c400441fd90da00220fdc837001107c6418800883df4c2400440a5814a00220f5cb9b001107a67ea800882bf057c004416382c600220f2cfa30011076e787800883b314b400441d7897e00220eac5050011071636580088383149400441b58da200220bcc539001105b629b8008826f14cc00441338a620022096c509001104ae2838008808b0114009410f91b6040c3e140c78b920fd445486830076447c114802281732dfc15f8120816f08640578f1d16120cb480d40ad9bd636f46398dcb176a307a03cc4190b0e04c2022c61d008a039c03c4045818e02b400c80b9016e001408580af021202fc022861d01161e2480f80d7021e084410981c7079a19847ac812c821f01140458005203e18146e240c7808a031a05bc0b9021208fc00280450d8e01e4045901f01ae181405b4079808a01e205cc009015a029c02280190c3a02e406b810f0a7236fc3028dc5036a039c6d886610926050c6e4832d026e401404e80ff10e1043e1e980c78b52370205cc0a7008a187404582790c1220f2056c179008a18742dc8dc08137001406b80b3203d01e64668dc4808b002400c804500f2042c05681090136087411f86c70172022c0e040b9800a407c06b860507f5026e00c804500f2042c20381f70c3a026c04580e68137006403c810b080e026c084804503ee08fc30e80d71eb2031c3128b731b6a2dc46ed8405093a02e468840c7880e0fd46db8b771bc6101424e8d130173019c313409b801200640228079013614b4221409b8216042402d815900d6101c64781f680f3002403c801901360f3c29e80d7078a029c022861d0b5237346da80c709263d646ed409b801201e4053801900f6011404d857907aa08141ce8c8f208e014430280b91bad026e004807900fa029c1e484bf013616a406b80450c3a36d4063841b1eb2328c6ed80ff093a34440878cd0818f36d420c8dd68173188c095409b801212ac00c8837011609e430480050c3a1b54073851f168e040c6dc87c708363c14112809a814f001404cc9db114a26ca03cc00900f204f419c81d700e2011430e80052216407c292808b01323d7c89d8fbf03ed026600c847508fe10140bc8cd080f30ce4002861d20be407c04580e70c0e031a022c0190c3a01140e285b8808b002400c861d014e04cc08480790a7a075c19c88650c0a0f5c1b280d7008a324404c40458c3a039c57280448133002400c80790a7a451406b8133021221940eb8339035a1814002851109aa02fc05780ad01321c940ea81d9129225844da84fd02da3a7c13982ff133a1f1409780b92115076619c8019035a181492a87c502d2254427e845d171a36e20eac0d710ca02fc30e82131eb20324096c005025e050c08b8273053625244a082a502e9035e002812c80f30064099861d01ae0ce41e681c700f107366078c03038701742c6819c80f304cc06b8339003218141e383cd07d603ac6dc8c191b5a014c01680790dda3c2c5d78181044d07063ec861d01ce0b0c34081c081af002400c8109017e02bc05681cd12fa070c06b87d9136609ec4d141c392ce25f44a781c30415073604581d4826703fc0e6861d0266075e00480190a7a0756002901e839b006430e833907220f4430281c7194a106c6dc41cb84c625da0e3c0090a0e163c0f541c58012042c1e983d1210d07064668de8836b019464741ad905200220d1c6231bd506662c4841900ba04c20cbc05110fa06b40dc8c028303042c0578cf08023110410192c680130024008417f8de644aa0bbcdcb183e0acc1748ddd25f636f20b6c7dd22e9059e20c841b1b3a04e464e415d98b639841748e4c80231e940048010811f35bc0d78c0c8023004415e8517011d04d6859813482a744dc09ec03d054d04d678a8fd100b504c61218368825302540468f0e82470ae41578c10810330546e082fd1b99015e0ae891480ab0bf4172825d18550046002808108662eac132842f0a060c0c045801106fa0e6400c84f308c60074007846102761f1427c908b0df63a4c26f811d02a613fc7f040459b72345424a8dce8023001402284330022015a022c04502461ab402a404582463a1c5d5808b08f20114279412382460f8c132842e82231b2c0888280821b12fc2558005025204340988135136a0b144f44135826a18e40b48ed9137904d600c808b01a6215c89287c50f8e1f347498f050dce43643bb89bd130e26b409782ab0cb224ec16782db21ee25c2098c019000a278c4db89ef02d2195486c89530f72034c37089a705861a82086c129000a0434132812d8ce626da069c32f0696090432c80d3027607241ab4129897e001441a8129021b006436584f5021904a60948005126a001441a86750a36149409689bd21b21ecc74687730d8a1ddc18991dc825b001441a88f3047504a600283f91369043600c84bf0956043436581118bd6135c64483cd0c810436002810d136a27a412d8992821b001422e810d131626f45c885bc821b23cc0ec899a81e30e7c4ac40558a52130402a85cd107d03b66348d9501e23272064c239046d031606280c881bb05546d040cd819a369a010c0211c4230b417b8e168043037401082d91c65037661c82c7188503260648e24819b304416c8db0819338dc16c8c46818f36b41608db8818b031416082e91865031670e8335187d)) (q (ReplayFast.packedGroup 6 0x5362bd840d025202bc0c482bf012207ac58c861503ee0992094c12b0251051e0958593078615d4039812987ca3a140f381da824708dc123411f8102047c1e49047258d047e11b9047258e091c03283c5040a48c2055c073047a0642048c1b5023d0206089809118024bec040803f02b1024697d80811fea417c38390a1000a00fc02c883501222ffc055849706820ae461a4081a0320202089c03f00b102062298113207a003c04041139fea114c89540e18c7607dc009408181c20202014c14d00520de42f440ff8daa06f207ec31501f503de07b8051037206ec60a40f780a249bc605402187ae0082070c12318260acc6df40d18256099c1ca8073002e0f9456d40cd9b96068c6ee40ab97fe02ac24b8c551b1606bc6b340cba08e016a062c545247902ce1e9820a813f2dfc06282bf003202cc8ea85eb016a180406b809f02d218e2062c1c101670064086820a816305ec131409197fe024415c80aa815306d431f409b8382065204bc32b028502465fa8bf306822fda03bc06901c100fe261800f800a003c41a807703ae12ac1568091054a2dfc06d8229126a070419781611d6e00fc0eb800f010e087481280ca8123146c35187a91d1a1dcc362914722960c4c4a481c102c226cc09783aa810701dc00781d7095624440028907056a453415690d080ef003c038c675000a20d201fc1d7001e021c23a803f03b2210c0388091036a00641b7814f00ee24d410882bd01b6020c2e7407780ee229448340918032003c0eb8097012201dc1c24091812e00fc0ec800f03ae01c41b785b901520244702809a8153052c051c0051269026e23f800f03ae16e463e824d1219025e01f81d908fe003c0eb807106de16e4043809715f62fb4048815117cd025e0eb82ac812311d40ea84ef028e024201fc1d7001e021c0bb400f83ae003c0838109006e06340a0823f0162026c06b8675055a36d48128dba801f02c400c81d7001e0b5427683f51406172408591ed25d202bc118847d007e0014061400f808a003c00c81d7016209b405180ff00be17b4178813d0c6e025c0aa40a383ae01c400c81130216051c05881d70127028c066400f816209b40eb80710032044c007818d0bda09dc10e85b9036a409406580cd016602a404940b38cea26da058c1d70759025e12e82c1064236d201fc113007e0dbc23f847508fa075c03885ed0d2210141348b7f16b900fe1b7811308ea075c5c2803f00e210140a785e502161eb404240938b72130c049826d0c6e02c40598da5012e05bc684849d01ad02ce04980a2812f025c00c40b186660af415a8d908147028c054c2c1066a303a051cc0d05d23692023c10d0089010e13a80a3018a02cc1b8812b226e010c8ea80a9008e05b2054c0a9014602c471b82f71ca902c605480a305fa02c2023c275014603140598371025644dc021840f09d6011c81e80a916ea054c06882e918f203e40d440d198fe054467040b3815209d405180c516ea03f417482f717723954059812903b2034407b412981460572059c0fd03aa04a412880b3121903f609481d50152028c71b82fd04a203f40028907121a093428c8675229605743e287c7038a3a4c7828917098e2b4a0d4c1ed15ee23fa094c0a3018a09d45ba812904f62eb40d4427b84ea04a405180c501522dd41748bb90353054c13640d180860dcc89b80d10809054e0ec8153021604f423a840506e502a605180c504ea30fc62382e50162400c57f8b750032316c0ec80a9008606a213ac0a304ea30fc62382e718a509d613a82b305d2391a13ace5905f238da054cbe902a22fba051d2fb04ea028c054427584ea4bec6ea427584ea30cc13d8c4f055e311a13dc27b08fa0a6462c427584ea0acc15c8e55056609ec23e8e5f05331c1c991427b871e0e342a0837484eb0acc712411383b209b2065c0cb02260cd41748e1e82ab05546e0405980320164112827480b30164112905f013636ca04ec32d0139074e15f85f3057904a6094827b1db904a6094805916f2089406b82fb00b204a401e909716f216e414c8219072232840e9897c853303fc0bc863703fd0a160da817884f718d40bc427986224a4a13bc14d08c2101202cc3ad00b2304c6d982e91b7d01661d6805884eb0bec06b4129825216e4094823702f209ce31b8271848a0062136c17903ae09ae13583ad013636f2135c1c102f205b40ea84c2827705041a682988073324c5988039065e04ec250425d9b4e36a41738da482ab36c41688da682530eb409441338c6e16e2094c25d02510156095840d081618dc26f81328043008402a802104d630bc1608c3a8107020c0aa426b80420ba419a8e1884cb1d3c48a426380e605f4226425d84ba0abc131425d84ca0b9412e8e1a84cb388c1638e3484c704a417783411c2d097e6bc81af182d096e1bd8255a1062eba126c339067a24520a7c12b029e3b22094c1291c4238641738e2a825304a471982d11ca504a616083211c7d00260948008812f025c00440b5816a0022069c0d3001104360868008822304440044247873a0022050c0a1001105060a08008848b322400442439786002201fc03f001109062578008847f179c004423ba10e002211cc4d5001108de2bc8008846b0c3c004422f8cb20022112c53d00110816102800884431cc4004421f8fb20022108c6fd0011) (ReplayFast.packedGroup 6 0x79403e8025022e070401c83cf07a611040118a35015e058c91f84128047052c083840d02b6008a020c1fb03de057c36a82bd146a040c3fc8440804b04ec11f40118256000c0f28001007e088409581e501a60f4c1e78fd1057a16c42208129213a3e242a08fc8801b075c24640038166010403d8011004a0004018812b0222000c51a844901d2003405a9055079e17bc7c4828501ae00f445691e711b9000e05980110082044401280010062041c00180af021a0f542468123080e18ec49e88ad01ae00f601e86388083004400080b3004a412c49a80038c3a0fac05481b5127a05e404884b9079e427400188e3028603d43d7402581020022008c0450145003604481da801316b42d780c0800300040028009004a00341e78010801b00940008009001a1e04379808b000a00c40328059091a0d9432d817d057a0afc0e2863b065a199c0bd81a1115a085c96480d7023a03c401ec4b1006f05a44da40258002002400687810de600f4032844100c602141e7836306ca196c0be81c50c76199c0bd859f0305004601e818d00b2021484b8725001e3ffc0f9921b207a030a006c04500130014000803d0062021c314807f142a0f3c1b2821900c205f441a80c9013a3b8a003c0a10089000600280bb016600c403283eb000e103401b8a3523ea18a410c806f000241441114001857a036c6cc8d911b2632746ca825308360002003c0bb016600c403281f5001a004403b805f008248c41988441057a09bc00382d304b2085c00486330cb500261f58025024a2ebc39e8617001206c46be8f590d1235fa004c0e31b69001e018806501660f5400680bb00ee017c9188441057a09bc4718a3503b613ac004801100820a542478007001e07d41f580c315d615dc2a486670b8a160c35c80d1004a03345d7873d0e82185c3b38345013e06c40ce805d1b69027e6b884191af501de018806501660f5400680110176003c0f98077057a0cb4114809f00fe1adc2bb86670d72031a04fc0b300ca003403b82bd0432004403790510ea501de006821903e602ec03284411f12079c0a485ef10221b54198824a80230afc008400d800e02cc018806507aa02ec007806323ea076c26f800d00ee0afc5bf80b9013e0b4c10d884b04fe17c46cf80ed1251027e05980650176018c05c82bf23ea076c27584df126a059404f929f200a082414940b9866224d203bc063091e48c403b82690a5e15dc4258297180d01de15e832d051a059449a400d8176018c8fa81db09be18a4006848f2462001c059803100ca0f5400780770272081c106809f01720af40d081aa817313ac13485770a923ecc333859f01b6033c09085cb1b41027e05c809f0025045618182f51379038e0e18d76817702cc0188065008e0f52059c113010d0196032808187a209f4043800f00b1019603280550102086491b8595065a0b72040c12b146a10340ed84df016604cc0b64065825615bc464840d146a0194031821901023fb40b640818b5e071a032c0370166021202ac17d038d01060048e908077014496980bb0372303c24a8bf080630204018845300820154032803a80630204020805500ca00c4823823b079244aa068cda9023e0092032c5930786326420640558082020403283c3078e0152032c041010201941b280e10b420342070c12b00e60f9415b40d181020194229803103c20d8c1b2804101c2475467f80d081c30204070806508a600c45fc82bf25b607841b1836500820f040fe866706ce05ec2ce838b01c60074232840303820dfc0e98f911a65038e5fc92db03c2009c07184030382042c49a40e3857a046408a849b01850196040804100ca04340ac406583b60f2411b4041806202041f5804101c6187408d8065078a47d451a80eb0006411c43a814384b604966d4811f836235ba08dc0410075038e0208031010208041e283c9006e01140cd40e1815206d42cc865b0b7d030609580c0808302041e1859302560104060c0731d0a17742d94041878e0f0c2b788c9041500ee100803180761bcc02081dd015e101c0408147023e007c763871106ce0d941e08453006600c407080ab20862c6407182bd03d22c9c0be80c081c7024456680e681c31664070404180761bcc040836501c60e2c02040e3825601cc2f18d6a808300ec0408147023e0d9c1e0845300660e54647892f0081025e36a8682808307fc379801f0b021c44127836706c600c41fe88690bde010400e856308ca053c0e0810b01ca1cfc49a40419d8e009c020832703d1010609580410232050c0e084ee808308e408d403b8102051c08f814d0a820e2c5cc80410b92079c1fa81db09ca0f9c04b8159007601fc84e81c904060894115811b10d20a2c0a140978a820e2c02081e7173216842ce859902520f2404b91b501c60294054923281c70434085883517c624542d486751bb5025e0f381db07ce13942e483f508f617d404b82bf057a061c434828b2116009a04bd1350e7e1e640718b1903d6317c13284d3024901065cc840d048a2234020868507ce064c0c88027049e1d1408d828b012e0af20a6c0810252051c08f8031025601cc2bd840d119209140f184ed026e0f241ca9043029a411c0a881df159a2baa0a8c57b02a210320a6c0810256051c08f812900e615ec20688c9026e410c1ca83c9162a05340a8c10925cd))) (q (q (ReplayFast.packedGroup 6 0x44c0108019008e003400580d7002e04541d18036805332642a68001021d0096084810b00ce044c80784070031008600c80110449007e0228019044a002c089828501ae005c0e58789022a1cbc09f8036803b0a44145806d0ae61f4c38880492072007c379802109d2046400e883303a20412010c243228600041bb401d8e8a33c200bc283137900560bc804704d5002e140828512922564005895111e6035a005c00b00b200641b1872f04760de40bc824100f605c2005c319128a49b406b400981ee065c2ca81a70dea0cb401d822f01ad000e00080c50d5215340018009001600cc1b386f30e22005430981a5034e3e840128069020a085426985f50daa37aa00ac001045a0c2c35485530a9a151400a83f300820fbc130806901b61a04107816b016e037200ac2bd118e412445384e90c9d002e823821c8013000c00080c501ee0afc15e828f001203fc0cf86a90cba0c3411990470ed6237c01340098012000406280f70d52154c2a68b15034e005407f81cf01de0c3401582888013000406280ff0cba3b1a001c001018a15342a292c7057e025c32e8ec702fe08741ca800b032244aa000c009000a00040958fa48003000400e80448003005c0008009006200841b3805b0ae600740028915121a18144628c91000635ec60c8deb035e1b5402786f3118e3b1a00bc017003b002409581370012001400e80590047070449a401d80020024018805b0b5a00842b980e107fe02c4039817b06ce06b400281790cfa18d40e285c7015615f417082db05a600740618023017a074a011c05b24a2419200ec197238a04d200bc5b900020024018805a801300040188009043a001400b80111269005e0e08001001200c401f88df001e04ac0b6801700062bf415e832f042205847c5814e802f07040a5803f06ca0004004803111be003c00b85ef0de603dc07e82bd08060cbc7c58160802f0024000812b0c7605f400b92c7057a087c82a8210802f04e42cd91c302bd0046023803e8013002402285b90c56001400182bd002200040388f450026005c14781731932061200bc00100620fac3e980170b92008a00bc0fb04be188400b401180120a1c00885c90aea002431585b31eee004c206859119e20404095840d015e19d41284009807e0f340044011802600741fa800100620fac30e8029006a00446db8d7900863754029862b0aea3ddc6e1840d1b56377c92e802d00f237842b5844a806b000496385b9000a000a008c1e70af600042ff8031006a063c37991b504ae08742dc8c9903b60b8c0528011057a430c7918181014500d60078001006217d401a8f5d000a079c36a80ac806b178c2c181e7000200c41f5821d1f1a36d4637903d0e22370443480f900f201346eb8b190426039a014c61d003a0fd400080310b4a06dc963821d1af2007c37987111d8e00d4434401d801e000401883eb181e300c60b805d0af6079c00e903d0de60f342fa85e3182a199c3af80290b2e1a2460e40358d060cdc04b4029982a304460c81f9076100760188001181e087400e800901250076601805d07d616e400e8c1918222f8c03c40238c3a008410e801d0b7203ec00b808f0ada2ebc01a873d1ee2097c64c85830046303c601844b0331008e0d78d71013e33da00ecf5d1eee305c6bc8575035e089a008c00100060afc15e832d0bfe08a47448031043a00442068cf10fa607d4010826f07d603ec0478baf0e7a185c0e68013035e35e431081c71af5004600182bf057a0cb400085ff04523a24152801102162f8c48a88ff120e05d4486401782ae03ea008c001006206b40108003057a0afc114832d043a15bc81682a31f1617fc744812b19e2100427781d92411000e00e8003000200c400b8011004606840cf8029008200e40094011800200c41f580110b36067c0148041002204e44628287079a01445f581b91b2a364c6c88255053d010610e876301ed00e61438c990a9e01440dc924b1b29008e19692c7032e122c10b85750b221ba200bc01d0006000401883eb01ce005c96388ab032e15d42d9859100823cf4197802301d603cc00980e5119a3292011c001002e22ac073801d00620fac01c80230366027a020c197258e2dfc9388be50073364c0298054802f039c0008031035a0fac01c8c9120ca4bdc00b800b009601045bf816b00ab364c6ca80791b39010609392388073039c00e8003000200c41f5821d23e603dc012818b00a6004c090866f037e1da407c80791bad00963798711080e077405781f7164e015a00ec00100620074011802501ce0004018801d004600940088139021207c449a40259832304420c8c0e80470ad44d9401d8002302a008d2c720f2065a001c0db0006000401883eb1816364c6ca80530022367420c858702622f940b580130242188483e8d9b03ce065a008cd950062364c0008c0b07d6231400883cd00aa36442b085750b7600b41ae81971b421cf40b3858b1ee233da008cc0b00a6365407b92c71b320d4c0b382530aa9000e06d80010062302c6c98d95000636747df91311eee4b1a001c05307d610642c3813101e6268c3aa897c8003000c00892610002412c0a0815e8023000c0e08001006204ac0f28011007e01f41e983cf004a007427c8fd10082045c01182bd20ce07ac195868101ce28d42d1840d03b6178c2ed40238256) (ReplayFast.packedGroup 4 0x42c0468021000603a40358fe50226011400c8047035a04440c080d7007a4382001c113008e000c00a8007001a042406c810b02f2004400e801b005601d41f78cf1003e00b4004401f800e0034084801d003608dc00885c7002a0cb410b81a101de000c0bc802b00ea0fbc08a810b19e2008400b81f50a8e0114134800b0ca2035c00f84cb11d500760018015065a003408482e1040e035414d8f53003200a402d401b802208dc00a832d000e003408480d90226085c0d08045003218ec2d7828101620d5c3c08278802305e40018015065a0034084802501aa085c06585950b69000e00382bf002208e40bc801d002a001c006810901b2042c0468021022600c40158033027a0f0c1af802701ae21fc8458003023a002c1408017003600da019c00d02120364008900f022500c6089803102b22e0c2da403186be34d2016c32d072a3c6406f82e10f2900760898047001a042400a812f000e07d405f8021046e009401580450032407c0058281048a092415f801d082e007a015c63b0089005600a8007001a042483e82bd003200a60c08196802b00340858113008a18ec31f8019008e05c2006c015001a00a4089800d07a608dc1e88270802b044c00683d3046e0f441398014801b0034089807b072a15340008018801b001400a8045038a)) (q (ReplayFast.packedGroup 3 0xc41a401b887e006a00fc00d02d9006e00d8018803b002c7ac401b801a082c00d801f0106000c19988350016000c48a890d028a04bc00e401f8006006c1998934803b000c17a8333013621dc959401b800600144834017801a082a00ac00b0da9004635387b4801f002c062400d800a000c011400b800e0704005820b0031002e086803e801308a40e0832f1d2e003c0a580bd09f2025427786491f1615146c44007800a24d4001c1130042000c30180450032011c017811102f208dc00586331d423e6c3e28e93002e045486d803680070084089800d0212042c046800301d201ac003804700b5001e017800d0212) (q (ReplayFast.packedGroup 2 0x5c0008681065e0074095800303ae002c04c801f045e006c3028015025e0a4430d80091bfe26d415889928003004400580a7003616a4000800f1cb900460028010801b001401f800c802319d400140098452004404d8017061a1a9c096800906ce496433c86b90819002e0058012801b002c00682348007) (ReplayFast.packedGroup 0 0x640038005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28590 : (runProg 6 (evenMask 217) (s28590,get4 s28590 0) p28590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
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
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h24 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s28590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4068 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1172 u24 24),Z5225,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1960,Z6800,Z1960,Z1960⟩,⟨Z2786,(R Z7710 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z189 u76 76),(R Z4392 u103 103),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1386,Z5577,Z1386,Z1386⟩,⟨Z2178,(R (R Z7015 u64 64) u104 104),Z2178,Z2178⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7850 u64 64),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4737 u12 12) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7317,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4973 u12 12) u76 76) u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1786,(R (R Z6486 u24 24) u88 88),Z1786,Z1786⟩,⟨(R u113 Z2558 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4099 u12 12) u76 76) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,Z5421,Z1254,Z1254⟩,⟨Z1996,Z6829,Z1996,Z1996⟩,⟨Z2843,(R Z7741 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u14 Z264 14),Z4519,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1411,(R Z5693 u107 107),Z1411,Z1411⟩,⟨Z2211,(R (R Z7111 u24 24) u88 88),Z2211,Z2211⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z495,Z4811,Z495,Z495⟩,⟨(R u29 Z1567 29),Z6170,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),Z7363,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3543⟩,⟨⟨Z980,(R (R Z4993 u12 12) u76 76),Z980,Z980⟩,⟨Z1823,Z6564,Z1823,Z1823⟩,⟨(R u113 Z2617 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4204,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,(R Z5495 u107 107),Z1322,Z1322⟩,⟨Z2041,Z6854,Z2041,Z2041⟩,⟨(R (R Z2892 u88 88) u104 104),Z7777,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z308,Z4584,Z308,Z308⟩,⟨(R u29 Z1468 29),(R Z5775 u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z7156,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R Z4922 u12 12) u76 76),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6354 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3635⟩,⟨⟨Z1042,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1042,Z1042⟩,⟨Z1846,(R Z6624 u104 104),Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4331,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1353,(R Z5543 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z6897,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,(R (R Z7811 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z348 u103 103),(R Z4636 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1493 93),(R Z5858 u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z7267 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3333⟩,⟨⟨(R Z773 u80 80),(R (R Z4955 u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1737,(R (R Z6454 u24 24) u88 88),Z1737,Z1737⟩,⟨Z2522,(R Z7538 u64 64),Z2522,Z2522⟩,Z3688⟩,⟨⟨Z1131,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1131,Z1131⟩,⟨Z1871,(R Z6712 u64 64),Z1871,Z1871⟩,⟨Z2768,(R (R Z7679 u24 24) u88 88),Z2768,Z2768⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4078 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1187,Z5242,Z1187,Z1187⟩,⟨(R Z1971 u104 104),Z6812,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2797,Z7716,Z2797,Z2797⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4415,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1391,(R Z5630 u103 103),Z1391,Z1391⟩,⟨Z2185,Z7054,Z2185,Z2185⟩,(R u60 Z3054 60)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4741 u12 12) u76 76),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1530 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R (R Z7333 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3469⟩,⟨⟨Z927,(R (R Z4979 u12 12) u76 76),Z927,Z927⟩,⟨Z1791,Z6496,Z1791,Z1791⟩,⟨(R u49 Z2588 49),Z7612,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3739⟩⟩,⟨⟨⟨Z35,(R (R Z4103 u12 12) u76 76),Z35,Z35⟩,⟨(R u93 Z1281 93),(R Z5435 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2002,Z6837,Z2002,Z2002⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7747 u64 64) u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z283,(R Z4531 u107 107),Z283,Z283⟩,⟨(R u60 Z1417 60),(R Z5728 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2215,(R Z7127 u64 64),Z2215,Z2215⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4831,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1581 93),Z6192,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2453 16),Z7377,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3575⟩,⟨⟨(R Z986 u84 84),(R (R Z4997 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,Z6578,Z1827,Z1827⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z7646 u24 24) u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4219,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1329,Z5511,Z1329,Z1329⟩,⟨Z2046,(R Z6861 u104 104),Z2046,Z2046⟩,⟨(R u113 Z2927 113),Z7785,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z320,Z4595,Z320,Z320⟩,⟨(R u29 Z1474 29),(R Z5792 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),(R Z7187 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z564 u107 107),(R (R Z4926 u12 12) u76 76),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6378,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩,⟨⟨(R u93 Z1077 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z6644,Z1853,Z1853⟩,⟨Z2734,(R (R (R Z7665 u24 24) u88 88) u104 104),Z2734,Z2734⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4344,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1357,Z5552,Z1357,Z1357⟩,⟨Z2150,(R (R Z6971 u24 24) u88 88),Z2150,Z2150⟩,⟨(R Z2994 u124 124),(R (R Z7816 u64 64) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4652 u107 107),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1497 93),(R (R Z5982 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z7286 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3341⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R Z4959 u12 12) u76 76),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1752,(R (R (R Z6462 u24 24) u88 88) u104 104),Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z7558,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3692⟩,⟨⟨(R Z1142 u88 88),(R (R Z5040 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1920 u103 103),Z6726,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2773,(R (R Z7683 u24 24) u88 88),Z2773,Z2773⟩,(R Z4027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4084 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z5256,Z1193,Z1193⟩,⟨Z1975,(R (R (R Z6821 u24 24) u88 88) u104 104),Z1975,Z1975⟩,⟨(R (R Z2834 u103 103) u127 127),Z7727,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4448 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1396,Z5658,Z1396,Z1396⟩,⟨Z2191,Z7086,Z2191,Z2191⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4745 u12 12) u76 76) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1552 u78 78),(R (R Z6122 u24 24) u88 88),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2382,(R (R Z7337 u24 24) u88 88),Z2382,Z2382⟩,Z3506⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4983 u12 12) u76 76) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1814 u103 103),Z6528,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4108 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),(R Z5456 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2033,Z6842,Z2033,Z2033⟩,⟨Z2867,(R Z7762 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z292,Z4556,Z292,Z292⟩,⟨(R u60 Z1426 60),(R Z5741 u107 107),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2245 60),Z7138,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z531,(R Z4860 u103 103),Z531,Z531⟩,⟨(R u93 Z1593 93),(R (R Z6246 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u104 104),Z7490,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3613⟩,⟨⟨(R u20 Z993 20),(R (R Z5003 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1831,Z6588,Z1831,Z1831⟩,⟨(R Z2675 u124 124),(R (R (R Z7652 u24 24) u88 88) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4227,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1336,(R Z5524 u103 103),Z1336,Z1336⟩,⟨Z2052,Z6867,Z2052,Z2052⟩,⟨Z2946,(R Z7796 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z325,Z4615,Z325,Z325⟩,⟨(R u93 Z1485 93),Z5807,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7232 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3310⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4930 u12 12) u76 76),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6404 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z7520,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3651⟩,⟨⟨Z1095,(R (R (R Z5023 u12 12) u76 76) u107 107),Z1095,Z1095⟩,⟨Z1860,Z6660,Z1860,Z1860⟩,⟨Z2748,(R (R Z7671 u24 24) u88 88),Z2748,Z2748⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4356,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1362,(R (R Z5560 u103 103) u107 107),Z1362,Z1362⟩,⟨Z2158,(R (R Z6978 u24 24) u88 88),Z2158,Z2158⟩,⟨Z2999,(R Z7822 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z357,Z4667,Z357,Z357⟩,⟨(R u29 Z1501 29),Z5994,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z7307,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3359⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R Z4964 u12 12) u76 76),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1759,(R (R Z6470 u24 24) u88 88),Z1759,Z1759⟩,⟨(R u113 Z2550 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3715⟩,⟨⟨Z1146,(R (R Z5047 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1937,(R (R Z6767 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2777,Z7688,Z2777,Z2777⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4094 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1197 u88 88),(R Z5288 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,(R (R Z6825 u24 24) u88 88),Z1983,Z1983⟩,⟨(R (R Z2838 u103 103) u127 127),Z7734,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z247,(R Z4492 u107 107),Z247,Z247⟩,⟨Z1407,Z5675,Z1407,Z1407⟩,⟨Z2203,Z7093,Z2203,Z2203⟩,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6138 u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2393 45),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3536⟩,⟨⟨(R u20 Z941 20),(R (R Z4987 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1819,(R Z6540 u104 104),Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4195,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1309,(R (R Z5482 u103 103) u107 107),Z1309,Z1309⟩,⟨Z2037,(R Z6848 u104 104),Z2037,Z2037⟩,⟨(R Z2887 u104 104),(R Z7772 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4567 u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5762 u103 103) u107 107),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2256 60),(R Z7148 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3195⟩,⟨⟨(R Z537 u12 12),Z4874,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1645,Z6266,Z1645,Z1645⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7502 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3619⟩,⟨⟨(R u20 Z1003 20),(R (R Z5007 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1835,(R Z6612 u104 104),Z1835,Z1835⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7656 u24 24) u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4247,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1346,Z5532,Z1346,Z1346⟩,⟨Z2056,Z6875,Z2056,Z2056⟩,⟨(R u60 Z2962 60),(R Z7803 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z332,(R (R Z4627 u103 103) u107 107),Z332,Z332⟩,⟨(R u93 Z1489 93),(R (R Z5826 u103 103) u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z7245,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3314 u127 127)⟩,⟨⟨(R Z750 u13 13),(R (R Z4935 u12 12) u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1733,Z6444,Z1733,Z1733⟩,⟨(R u113 Z2518 113),Z7533,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3677⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z5029 u12 12) u76 76) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1867 u104 104),Z6696,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2754,(R (R Z7675 u24 24) u88 88),Z2754,Z2754⟩,Z4007⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4384,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1382,(R Z5566 u107 107),Z1382,Z1382⟩,⟨Z2166,Z7004,Z2166,Z2166⟩,⟨(R u60 Z3009 60),(R Z7839 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z366,Z4715,Z366,Z366⟩,⟨(R u29 Z1505 29),Z6004,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z7311,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4969 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R (R Z6478 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3721⟩,⟨⟨Z1167,Z5210,Z1167,Z1167⟩,⟨Z1946,Z6793,Z1946,Z1946⟩,⟨Z2782,Z7703,Z2782,Z2782⟩,(R (R Z4056 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4070 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1173 u24 24),(R Z5227 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1967,(R (R Z6806 u24 24) u88 88),Z1967,Z1967⟩,⟨Z2787,(R (R Z7711 u64 64) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z190 u84 84),Z4395,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1388,Z5593,Z1388,Z1388⟩,⟨Z2182,Z7028,Z2182,Z2182⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7851 u64 64),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4738 u12 12) u76 76),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6020,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7318,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3462⟩,⟨⟨Z883,(R (R Z4974 u12 12) u76 76),Z883,Z883⟩,⟨Z1787,(R (R Z6488 u24 24) u88 88),Z1787,Z1787⟩,⟨Z2575,Z7582,Z2575,Z2575⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4100 u12 12) u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),(R Z5423 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,Z6830,Z1998,Z1998⟩,⟨Z2846,(R Z7742 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u14 Z267 14),(R Z4523 u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1412,(R Z5694 u107 107),Z1412,Z1412⟩,⟨Z2212,(R (R Z7112 u24 24) u88 88),Z2212,Z2212⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z505,Z4816,Z505,Z505⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6180,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7364,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3563⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4994 u12 12) u76 76) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,(R Z6568 u64 64),Z1824,Z1824⟩,⟨Z2626,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2626,Z2626⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4207,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,Z5499,Z1323,Z1323⟩,⟨Z2042,(R Z6856 u104 104),Z2042,Z2042⟩,⟨(R u49 Z2895 49),Z7778,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z309,(R Z4590 u103 103),Z309,Z309⟩,⟨(R u29 Z1469 29),(R Z5777 u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z7168,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R Z4923 u12 12) u76 76),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6356 u24 24) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3637⟩,⟨⟨(R u29 Z1044 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z6630,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4332,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1354,(R Z5545 u107 107),Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z6899,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2991,(R Z7812 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R Z349 u103 103),(R Z4643 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1494 93),Z5864,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R (R Z7271 u64 64) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3335⟩,⟨⟨(R Z774 u80 80),(R (R Z4956 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1749,(R (R Z6456 u24 24) u88 88),Z1749,Z1749⟩,⟨(R u49 Z2523 49),Z7546,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3689⟩,⟨⟨Z1138,(R (R (R Z5036 u12 12) u76 76) u107 107),Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R (R Z6719 u24 24) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2770,(R (R Z7680 u24 24) u88 88),Z2770,Z2770⟩,(R Z4019 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4079 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1190,Z5245,Z1190,Z1190⟩,⟨(R Z1972 u104 104),(R (R Z6818 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2807 63),Z7719,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z194,Z4416,Z194,Z194⟩,⟨Z1392,Z5633,Z1392,Z1392⟩,⟨Z2186,Z7082,Z2186,Z2186⟩,(R u60 Z3055 60)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4742 u12 12) u76 76),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1531 93),(R (R Z6056 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3470⟩,⟨⟨Z929,(R (R Z4980 u12 12) u76 76),Z929,Z929⟩,⟨Z1801,(R Z6504 u104 104),Z1801,Z1801⟩,⟨(R u49 Z2589 49),Z7621,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4104 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),Z5438,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2003,Z6839,Z2003,Z2003⟩,⟨(R (R Z2864 u24 24) u64 64),Z7748,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z285,Z4539,Z285,Z285⟩,⟨(R u60 Z1420 60),Z5736,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z7128,Z2242,Z2242⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z509 u76 76),Z4836,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1582 93),Z6222,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u64 64),Z7381,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3589⟩,⟨⟨Z988,(R (R Z4998 u12 12) u76 76),Z988,Z988⟩,⟨Z1828,Z6580,Z1828,Z1828⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z7647 u24 24) u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3860⟩⟩,⟨⟨⟨Z88,Z4220,Z88,Z88⟩,⟨Z1330,(R Z5513 u103 103),Z1330,Z1330⟩,⟨Z2049,(R (R Z6862 u64 64) u104 104),Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z7787,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z321,Z4596,Z321,Z321⟩,⟨(R u29 Z1477 29),(R Z5794 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3304⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4927 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6392,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩,⟨⟨(R u93 Z1082 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z6648,Z1854,Z1854⟩,⟨Z2738,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z2738,Z2738⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4347 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1358,Z5554,Z1358,Z1358⟩,⟨Z2151,(R (R Z6973 u24 24) u88 88),Z2151,Z2151⟩,⟨(R Z2995 u124 124),(R (R Z7817 u64 64) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z353,Z4656,Z353,Z353⟩,⟨(R u93 Z1498 93),(R (R Z5984 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R Z7289 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R (R Z4960 u12 12) u76 76) u107 107),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1753,(R (R (R Z6464 u24 24) u88 88) u104 104),Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R Z7565 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3707⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z5042 u12 12) u76 76) u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1924,(R (R Z6736 u24 24) u88 88),Z1924,Z1924⟩,⟨Z2774,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2774,Z2774⟩,(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4088 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1194,Z5264,Z1194,Z1194⟩,⟨(R Z1976 u104 104),(R (R Z6822 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2835 u127 127),Z7730,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4462,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1400,(R Z5664 u103 103),Z1400,Z1400⟩,⟨Z2197,Z7089,Z2197,Z2197⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z4746 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,(R (R Z6124 u24 24) u88 88),Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R (R Z7338 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3528⟩,⟨⟨(R Z933 u84 84),(R (R Z4984 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1815 u107 107),Z6534,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2604 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4114 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1299 93),Z5460,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2034,Z6843,Z2034,Z2034⟩,⟨Z2868,(R Z7769 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z294 u78 78),(R Z4560 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5753 u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2248 60),Z7139,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z533 u12 12),Z4863,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1606,(R (R Z6248 u24 24) u88 88),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u104 104),Z7494,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3614⟩,⟨⟨(R u20 Z997 20),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1832,(R Z6600 u64 64),Z1832,Z1832⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7653 u24 24) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4231 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1337,Z5525,Z1337,Z1337⟩,⟨Z2053,Z6869,Z2053,Z2053⟩,⟨(R u60 Z2947 60),(R Z7797 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z328,Z4616,Z328,Z328⟩,⟨(R u93 Z1486 93),Z5809,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z7235 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R Z4931 u12 12) u76 76) u107 107),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6416,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z7525,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3671⟩,⟨⟨Z1114,(R (R Z5024 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1864,Z6664,Z1864,Z1864⟩,⟨Z2749,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2749,Z2749⟩,Z3992⟩⟩,⟨⟨⟨Z139,Z4362,Z139,Z139⟩,⟨Z1369,(R Z5561 u103 103),Z1369,Z1369⟩,⟨Z2159,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2159,Z2159⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7830,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z360,Z4668,Z360,Z360⟩,⟨(R u29 Z1502 29),Z5996,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R (R Z7308 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3384⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R Z4966 u12 12) u76 76),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1761,(R (R Z6472 u24 24) u88 88),Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩,⟨⟨(R Z1147 u88 88),(R (R Z5049 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,Z6769,Z1940,Z1940⟩,⟨Z2779,(R Z7689 u104 104),Z2779,Z2779⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4095 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1198 u88 88),(R Z5298 u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,(R (R Z6826 u24 24) u88 88),Z1984,Z1984⟩,⟨(R (R Z2839 u103 103) u127 127),Z7735,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z261 14),Z4494,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1408,Z5678,Z1408,Z1408⟩,⟨Z2205,(R (R Z7095 u24 24) u88 88),Z2205,Z2205⟩,(R u60 Z3072 60)⟩,⟨⟨Z455,Z4779,Z455,Z455⟩,⟨(R u29 Z1564 29),(R Z6140 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7353,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3538⟩,⟨⟨Z954,(R (R Z4989 u12 12) u76 76),Z954,Z954⟩,⟨Z1820,Z6546,Z1820,Z1820⟩,⟨(R u113 Z2614 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,(R Z5483 u103 103),Z1315,Z1315⟩,⟨Z2038,Z6849,Z2038,Z2038⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7774 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4568 u107 107),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5764 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2259 60),(R (R Z7151 u64 64) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3207⟩,⟨⟨Z550,(R Z4879 u103 103),Z550,Z550⟩,⟨(R (R Z1653 u80 80) u88 88),Z6286,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7503 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3620⟩,⟨⟨(R u20 Z1004 20),(R (R Z5008 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1836,(R Z6614 u104 104),Z1836,Z1836⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7658 u24 24) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4314,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1347,(R Z5534 u103 103),Z1347,Z1347⟩,⟨Z2083,(R Z6877 u64 64),Z2083,Z2083⟩,⟨Z2965,(R Z7804 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z334,(R Z4630 u103 103),Z334,Z334⟩,⟨(R u93 Z1490 93),(R Z5828 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z7256 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z767,(R (R Z4952 u12 12) u76 76),Z767,Z767⟩,⟨Z1734,(R Z6448 u64 64),Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z7535,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3680⟩,⟨⟨Z1120,(R (R (R (R Z5030 u12 12) u76 76) u103 103) u107 107),Z1120,Z1120⟩,⟨Z1868,Z6704,Z1868,Z1868⟩,⟨Z2762,(R (R Z7676 u24 24) u88 88),Z2762,Z2762⟩,Z4008⟩⟩,⟨⟨⟨Z174,Z4386,Z174,Z174⟩,⟨Z1383,Z5570,Z1383,Z1383⟩,⟨Z2175,(R Z7008 u64 64),Z2175,Z2175⟩,⟨(R u63 Z3018 63),Z7840,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 Z368 16),Z4716,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6006,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2335 45),Z7314,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4970 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R (R Z6480 u24 24) u88 88),Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3722⟩,⟨⟨(R Z1169 u24 24),(R Z5214 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,(R (R Z6794 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2783,(R Z7704 u64 64),Z2783,Z2783⟩,(R (R Z4062 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4074 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1174,Z5231,Z1174,Z1174⟩,⟨Z1968,Z6807,Z1968,Z1968⟩,⟨(R u63 Z2795 63),Z7712,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4399 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,Z5601,Z1389,Z1389⟩,⟨Z2183,(R Z7030 u64 64),Z2183,Z2183⟩,(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4739 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1527 93),Z6024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z7326,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩,⟨⟨(R u20 Z894 20),(R (R Z4975 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1788,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1788,Z1788⟩,⟨(R u49 Z2578 49),Z7586,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4101 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1260 29),Z5424,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1999,(R Z6831 u104 104),Z1999,Z1999⟩,⟨Z2852,(R Z7743 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z276,(R Z4524 u103 103),Z276,Z276⟩,⟨Z1413,Z5720,Z1413,Z1413⟩,⟨Z2213,(R (R Z7114 u24 24) u88 88),Z2213,Z2213⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4818 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6186 u24 24) u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2412 109),(R Z7370 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3564⟩,⟨⟨(R Z984 u84 84),(R (R Z4995 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,(R Z6570 u104 104),Z1825,Z1825⟩,⟨Z2628,(R (R Z7643 u24 24) u88 88),Z2628,Z2628⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4211,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,Z5501,Z1327,Z1327⟩,⟨Z2044,(R Z6857 u104 104),Z2044,Z2044⟩,⟨(R u49 Z2901 49),Z7780,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z310,(R Z4591 u103 103),Z310,Z310⟩,⟨(R u29 Z1470 29),Z5784,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z7169 u64 64),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4924 u12 12) u76 76),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6360,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5015 u12 12) u76 76) u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z6632,Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4334,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,Z5549,Z1355,Z1355⟩,⟨(R Z2133 u107 107),(R Z6916 u64 64),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2992,(R Z7813 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z350 u103 103),(R Z4644 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1495 93),Z5974,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z7275,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3337⟩,⟨⟨Z776,(R (R Z4957 u12 12) u76 76),Z776,Z776⟩,⟨Z1750,(R (R Z6458 u24 24) u88 88),Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R Z7551 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3690⟩,⟨⟨Z1139,(R (R Z5037 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z6720,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2771,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2771,Z2771⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4080 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1191,(R Z5252 u107 107),Z1191,Z1191⟩,⟨(R Z1973 u104 104),(R (R Z6819 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2817,Z7720,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z221 65),Z4442,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1394,(R Z5638 u107 107),Z1394,Z1394⟩,⟨Z2187,(R (R Z7083 u24 24) u88 88),Z2187,Z2187⟩,(R u60 Z3056 60)⟩,⟨⟨Z406,(R (R (R Z4743 u12 12) u76 76) u103 103),Z406,Z406⟩,⟨(R u93 Z1533 93),Z6080,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3472⟩,⟨⟨(R Z930 u84 84),(R (R Z4981 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1812 u103 103) u107 107),Z6508,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2591 49),Z7623,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4106 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),Z5443,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2031,(R Z6840 u104 104),Z2031,Z2031⟩,⟨(R (R Z2865 u24 24) u64 64),Z7757,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z286,Z4547,Z286,Z286⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5738 u107 107),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2243,Z7131,Z2243,Z2243⟩,Z3158⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4854,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1590 93),Z6224,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2467,(R Z7397 u64 64),Z2467,Z2467⟩,Z3591⟩,⟨⟨(R u20 Z991 20),(R (R Z5000 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1829,Z6584,Z1829,Z1829⟩,⟨Z2660,(R (R Z7648 u24 24) u88 88),Z2660,Z2660⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4223 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1333,(R Z5515 u107 107),Z1333,Z1333⟩,⟨Z2050,Z6863,Z2050,Z2050⟩,⟨(R u113 Z2933 113),(R Z7790 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z322,Z4607,Z322,Z322⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5797,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2302 45),Z7209,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3305⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4928 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6400 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z7516,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,(R Z6652 u64 64),Z1858,Z1858⟩,⟨Z2742,(R (R Z7667 u24 24) u88 88),Z2742,Z2742⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4348 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1359,Z5555,Z1359,Z1359⟩,⟨Z2156,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z7820,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z354,Z4659,Z354,Z354⟩,⟨(R u93 Z1499 93),Z5990,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R Z7291 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩,⟨⟨(R u16 Z785 16),(R (R Z4961 u12 12) u76 76),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1755,(R (R Z6466 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z5043 u12 12) u76 76) u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1930,Z6758,Z1930,Z1930⟩,⟨Z2775,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2775,Z2775⟩,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1195 u88 88),(R (R Z5286 u103 103) u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1978,(R (R Z6823 u24 24) u88 88),Z1978,Z1978⟩,⟨(R Z2836 u103 103),(R Z7732 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4464,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1403,(R Z5666 u107 107),Z1403,Z1403⟩,⟨Z2198,Z7091,Z2198,Z2198⟩,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z441 65),(R (R Z4747 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),Z6134,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),(R (R Z7339 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3531⟩,⟨⟨Z934,(R (R (R Z4985 u12 12) u76 76) u107 107),Z934,Z934⟩,⟨(R (R Z1817 u103 103) u107 107),Z6536,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2605 113),(R (R (R Z7635 u24 24) u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4115 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,Z5469,Z1304,Z1304⟩,⟨Z2035,Z6846,Z2035,Z2035⟩,⟨Z2871,(R Z7770 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z295 u78 78),Z4563,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5754,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2250 60),(R Z7145 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z534 u12 12),(R Z4868 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6254,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2484 u80 80),Z7495,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3615⟩,⟨⟨(R u20 Z998 20),(R (R Z5005 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1833,(R Z6606 u104 104),Z1833,Z1833⟩,⟨(R Z2677 u84 84),(R (R Z7654 u24 24) u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4234,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1343,(R Z5526 u107 107),Z1343,Z1343⟩,⟨Z2054,Z6872,Z2054,Z2054⟩,⟨(R u60 Z2958 60),(R Z7798 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z329,(R Z4623 u103 103),Z329,Z329⟩,⟨(R u93 Z1487 93),(R (R Z5823 u103 103) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z724,(R (R Z4932 u12 12) u76 76),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6422,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7530 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3672⟩,⟨⟨(R Z1116 u24 24),(R (R Z5025 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1865 u104 104),(R Z6672 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2750,(R (R Z7673 u24 24) u88 88),Z2750,Z2750⟩,Z3998⟩⟩,⟨⟨⟨Z141,Z4364,Z141,Z141⟩,⟨Z1375,(R Z5562 u103 103),Z1375,Z1375⟩,⟨Z2164,(R Z6984 u104 104),Z2164,Z2164⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7832 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4679 u107 107),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5998 u104 104),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2332 45),Z7309,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3385⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (R Z4967 u12 12) u76 76),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1762,(R (R Z6474 u24 24) u88 88),Z1762,Z1762⟩,⟨(R u113 Z2552 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3718⟩,⟨⟨Z1148,(R (R Z5052 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1943,Z6772,Z1943,Z1943⟩,⟨Z2780,(R Z7697 u104 104),Z2780,Z2780⟩,(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4096 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1199 u88 88),Z5305,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,(R (R Z6827 u24 24) u88 88),Z1987,Z1987⟩,⟨Z2840,Z7736,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z262 14),Z4515,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1409,(R (R Z5681 u103 103) u107 107),Z1409,Z1409⟩,⟨Z2209,(R (R Z7107 u24 24) u88 88),Z2209,Z2209⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z459,Z4804,Z459,Z459⟩,⟨(R u29 Z1565 29),Z6154,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z7356,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3540⟩,⟨⟨Z962,(R (R Z4991 u12 12) u76 76),Z962,Z962⟩,⟨Z1821,Z6548,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4199,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R Z5486 u103 103),Z1316,Z1316⟩,⟨Z2039,Z6850,Z2039,Z2039⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7775 u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z299 u78 78),Z4576,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5770,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R Z2264 u12 12),Z7152,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3208⟩,⟨⟨Z555,Z4887,Z555,Z555⟩,⟨(R Z1654 u88 88),(R Z6292 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2490 49),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩,⟨⟨(R u20 Z1005 20),(R (R Z5010 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1837,(R Z6616 u104 104),Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4318,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1348,(R Z5536 u107 107),Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R Z6883 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R Z7806 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z340,(R Z4633 u103 103),Z340,Z340⟩,⟨(R u93 Z1491 93),Z5845,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R Z7264 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3325⟩,⟨⟨(R Z771 u80 80),(R (R Z4953 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1735,(R (R Z6450 u24 24) u88 88),Z1735,Z1735⟩,⟨(R u113 Z2520 113),Z7536,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3682⟩,⟨⟨Z1127,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1127,Z1127⟩,⟨(R Z1869 u104 104),(R Z6706 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2763,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2763,Z2763⟩,Z4012⟩⟩,⟨⟨⟨Z180,Z4388,Z180,Z180⟩,⟨Z1384,(R Z5573 u107 107),Z1384,Z1384⟩,⟨Z2176,(R Z7010 u104 104),Z2176,Z2176⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R Z7845 u64 64),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4734 u12 12) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1507 29),Z6008,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7315,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R (R Z6482 u24 24) u88 88),Z1782,Z1782⟩,⟨(R u113 Z2556 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3726⟩,⟨⟨(R Z1170 u24 24),Z5217,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,Z6795,Z1956,Z1956⟩,⟨Z2784,(R Z7706 u104 104),Z2784,Z2784⟩,(R (R Z4064 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4077 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1186,(R Z5239 u103 103),Z1186,Z1186⟩,⟨Z1969,Z6811,Z1969,Z1969⟩,⟨(R u63 Z2796 63),Z7715,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4402,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨Z2184,Z7032,Z2184,Z2184⟩,(R (R Z3051 u107 107) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4740 u12 12) u76 76),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1528 93),(R Z6028 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R (R Z7332 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩,⟨⟨Z926,(R (R Z4977 u12 12) u76 76),Z926,Z926⟩,⟨Z1789,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z7599,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4102 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1261 29),Z5426,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2001,Z6833,Z2001,Z2001⟩,⟨(R Z2861 u64 64),(R Z7746 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z277,Z4527,Z277,Z277⟩,⟨Z1414,(R Z5727 u103 103),Z1414,Z1414⟩,⟨Z2214,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2214,Z2214⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4822,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1580 93),(R (R Z6188 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R Z7371 u104 104),Z2435,Z2435⟩,Z3566⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4996 u12 12) u76 76) u107 107),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1826,(R Z6572 u104 104),Z1826,Z1826⟩,⟨(R u60 Z2645 60),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4215,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1328,Z5504,Z1328,Z1328⟩,⟨Z2045,(R Z6858 u104 104),Z2045,Z2045⟩,⟨(R u113 Z2921 113),Z7782,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z316,(R Z4592 u103 103),Z316,Z316⟩,⟨(R u29 Z1473 29),(R Z5791 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),(R Z7172 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R Z4925 u12 12) u76 76),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6374,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩,⟨⟨(R u93 Z1076 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,Z6636,Z1852,Z1852⟩,⟨Z2731,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2731,Z2731⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4336,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1356,(R Z5551 u103 103),Z1356,Z1356⟩,⟨Z2136,(R (R Z6947 u24 24) u88 88),Z2136,Z2136⟩,⟨(R Z2993 u124 124),(R (R Z7814 u64 64) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4651 u107 107),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1496 93),Z5978,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z7284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1751,(R (R Z6460 u24 24) u88 88),Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z7555,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3691⟩,⟨⟨Z1140,(R (R Z5038 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z6725,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2772,(R (R Z7682 u24 24) u88 88),Z2772,Z2772⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4083 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1192,Z5254,Z1192,Z1192⟩,⟨(R Z1974 u104 104),(R (R Z6820 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,Z7721,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z226 65),Z4444,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,Z5645,Z1395,Z1395⟩,⟨Z2188,Z7085,Z2188,Z2188⟩,(R u60 Z3060 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z4744 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),(R Z6100 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨(R Z931 u84 84),(R (R Z4982 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6524,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2602 113),(R Z7632 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4107 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1292 93),Z5449,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2032,Z6841,Z2032,Z2032⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7758 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z289,Z4555,Z289,Z289⟩,⟨(R u20 Z1424 20),(R Z5739 u107 107),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2244,(R Z7137 u104 104),Z2244,Z2244⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z512,Z4859,Z512,Z512⟩,⟨(R u93 Z1591 93),(R Z6232 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2473,(R (R Z7489 u24 24) u88 88),Z2473,Z2473⟩,Z3596⟩,⟨⟨(R u20 Z992 20),(R (R Z5002 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1830,Z6586,Z1830,Z1830⟩,⟨Z2666,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2666,Z2666⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4224 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,Z5521,Z1335,Z1335⟩,⟨Z2051,Z6864,Z2051,Z2051⟩,⟨Z2942,(R Z7795 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z323,Z4608,Z323,Z323⟩,⟨(R u93 Z1484 93),Z5798,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z7210,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3306⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6402 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z7519,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3647⟩,⟨⟨Z1091,(R (R Z5022 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1859,Z6656,Z1859,Z1859⟩,⟨Z2747,(R (R Z7669 u24 24) u88 88),Z2747,Z2747⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4350,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1360,(R Z5559 u103 103),Z1360,Z1360⟩,⟨Z2157,(R (R Z6976 u24 24) u88 88),Z2157,Z2157⟩,⟨(R Z2998 u124 124),Z7821,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z355 16),Z4666,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1500,Z5992,Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R Z7292 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3353⟩,⟨⟨(R u16 Z787 16),(R (R Z4962 u12 12) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1756,(R (R Z6468 u24 24) u88 88),Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z5045 u12 12) u76 76) u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,Z6759,Z1936,Z1936⟩,⟨Z2776,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2776,Z2776⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1196 u88 88),(R Z5287 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1980,(R (R Z6824 u24 24) u88 88),Z1980,Z1980⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7733 u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z244,(R Z4490 u107 107),Z244,Z244⟩,⟨Z1406,Z5667,Z1406,Z1406⟩,⟨Z2199,Z7092,Z2199,Z2199⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z4749 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1555 29),Z6136,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7341 u24 24) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3533⟩,⟨⟨Z936,(R (R Z4986 u12 12) u76 76),Z936,Z936⟩,⟨Z1818,(R Z6538 u104 104),Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4116 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,Z5476,Z1307,Z1307⟩,⟨Z2036,(R Z6847 u64 64),Z2036,Z2036⟩,⟨Z2877,(R Z7771 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z296,Z4564,Z296,Z296⟩,⟨Z1440,Z5757,Z1440,Z1440⟩,⟨(R u60 Z2254 60),(R Z7146 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z536 u12 12),Z4872,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1639,(R Z6262 u104 104),Z1639,Z1639⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7501 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3617⟩,⟨⟨(R u20 Z999 20),(R (R (R Z5006 u12 12) u76 76) u107 107),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1834,(R Z6608 u104 104),Z1834,Z1834⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7655 u24 24) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4239,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1344,Z5527,Z1344,Z1344⟩,⟨Z2055,(R Z6873 u64 64),Z2055,Z2055⟩,⟨(R u60 Z2959 60),(R Z7801 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z331,(R (R Z4626 u103 103) u107 107),Z331,Z331⟩,⟨(R u93 Z1488 93),(R (R Z5824 u103 103) u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z7243,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u16 Z729 16),(R (R Z4933 u12 12) u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1712,Z6426,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z7532,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩,⟨⟨(R Z1117 u24 24),(R (R Z5027 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1866 u104 104),Z6680,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2751,(R (R Z7674 u24 24) u88 88),Z2751,Z2751⟩,Z4000⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4379,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1380,(R Z5564 u103 103),Z1380,Z1380⟩,⟨Z2165,(R Z7000 u64 64),Z2165,Z2165⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7838,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4687 u107 107),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1504 29),(R Z6000 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7310,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3386⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R Z4968 u12 12) u76 76),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1763,(R (R Z6476 u24 24) u88 88),Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3719⟩,⟨⟨Z1160,Z5209,Z1160,Z1160⟩,⟨Z1945,Z6773,Z1945,Z1945⟩,⟨Z2781,Z7699,Z2781,Z2781⟩,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4098 u12 12) u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1200,Z5308,Z1200,Z1200⟩,⟨Z1989,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1989,Z1989⟩,⟨Z2841,Z7739,Z2841,Z2841⟩⟩,⟨⟨Z263,Z4516,Z263,Z263⟩,⟨Z1410,(R Z5682 u103 103),Z1410,Z1410⟩,⟨Z2210,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2210,Z2210⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u14 Z478 14),Z4809,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6156,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7362 u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3542⟩,⟨⟨Z979,(R (R Z4992 u12 12) u76 76),Z979,Z979⟩,⟨Z1822,Z6560,Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R (R Z7640 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4203,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,(R Z5494 u107 107),Z1321,Z1321⟩,⟨Z2040,Z6851,Z2040,Z2040⟩,⟨(R (R Z2891 u88 88) u104 104),Z7776,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z4583,Z300,Z300⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5774 u107 107),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2279,Z7154,Z2279,Z2279⟩,Z3209⟩,⟨⟨(R Z559 u76 76),Z4899,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1655 u80 80),Z6350,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3633⟩,⟨⟨(R u20 Z1009 20),(R (R Z5012 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1838,(R Z6620 u104 104),Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R (R (R Z7660 u24 24) u88 88) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4322,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1349,Z5538,Z1349,Z1349⟩,⟨(R u109 Z2115 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,(R Z7809 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z343,(R Z4635 u103 103),Z343,Z343⟩,⟨(R u93 Z1492 93),(R Z5855 u107 107),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R Z7266 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3331⟩,⟨⟨(R Z772 u80 80),(R (R Z4954 u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1736,(R (R Z6452 u24 24) u88 88),Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z7537,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3684⟩,⟨⟨Z1128,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1128,Z1128⟩,⟨(R Z1870 u104 104),(R Z6708 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2764,(R (R Z7678 u24 24) u88 88),Z2764,Z2764⟩,Z4015⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4391 u103 103),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1385,(R Z5575 u107 107),Z1385,Z1385⟩,⟨Z2177,(R Z7011 u104 104),Z2177,Z2177⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7847 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z380,(R (R Z4736 u12 12) u76 76),Z380,Z380⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6012,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2337 45),Z7316,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4972 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1783,(R (R Z6484 u24 24) u88 88),Z1783,Z1783⟩,⟨(R u113 Z2557 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3729⟩,⟨⟨(R Z1171 u24 24),Z5218,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1957,Z6799,Z1957,Z1957⟩,⟨Z2785,(R Z7708 u104 104),Z2785,Z2785⟩,(R (R Z4066 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28590 ok28590)
