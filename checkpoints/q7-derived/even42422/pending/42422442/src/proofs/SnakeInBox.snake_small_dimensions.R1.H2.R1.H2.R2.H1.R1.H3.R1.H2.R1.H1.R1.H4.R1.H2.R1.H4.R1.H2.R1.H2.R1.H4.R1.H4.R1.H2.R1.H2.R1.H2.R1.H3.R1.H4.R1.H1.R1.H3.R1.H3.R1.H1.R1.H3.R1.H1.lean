import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 221195) (lf 7526983236581629083676) (lf 221195) (lf 221195)) (node (lf 1153027620231119024) (lf 1130533258909286422) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621353597059760200) (lf 82473304375316) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13356032135) (lf 10469269532) (lf 13356032135) (lf 13356032135)) (node (lf 11879620745) (lf 7527091332868290822190) (lf 11879620745) (lf 11879620745)) (node (lf 972888033719779464) (lf 91269867634726) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577880247) (lf 11140726822) (lf 16577880247) (lf 16577880247))) (node (node (lf 96216999387275) (lf 918844280247222339) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953460881) (lf 138003205521435) (lf 12953460881) (lf 12953460881)) (node (lf 119311441748167) (lf 108862053875782) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326231) (lf 7969741127546529169444) (lf 3326231) (lf 3326231))) (node (node (lf 810733705035423890) (lf 7896026197850478526480) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653868811560468630) (lf 10403037198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095064) (lf 74773770665992) (lf 123709958095064) (lf 123709958095064)) (lf 3244363))) (node (node (node (lf 1597575) (lf 783715955024183312) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 7896026204447548293148) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 13153894427) (lf 112713432342661) (lf 112713432342661)) (node (lf 893005) (lf 6493992585651732906004) (lf 893005) (lf 893005))) (node (node (lf 84122371432581) (lf 918821190502998046) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288686605) (lf 7379517383576880857140) (lf 3288686605) (lf 3288686605)) (node (lf 12248998395249496195084) (lf 1130511270421233712) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140753999134936) (lf 17181311024) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1187857) (lf 15033172003) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 1130500272620437512) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348809) (lf 138005219033168) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309861) (lf 9076626836764408348708) (lf 3309861) (lf 3309861))) (node (node (lf 100615985504407) (lf 6641530511643681980440) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 137998239596558) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 108861046964236) (lf 1876131) (lf 1876131)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 734173610880778264) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 7084333437505344225310) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 16846274670) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960177) (lf 7969732112650693017622) (lf 16040960177) (lf 16040960177))) (node (node (lf 7453250302387237781643) (lf 1008901980485435427) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 8265105214304626065460) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845511) (lf 882806692436803640) (lf 16040845511) (lf 16040845511)) (node (lf 2105569) (lf 17181474884) (lf 2105569) (lf 2105569))) (node (node (lf 97316511015049) (lf 6641530507245635469328) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702859460757) (lf 1130538755527983112) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810635) (lf 76974940848136) (lf 1810635) (lf 1810635)) (node (lf 3326259) (lf 7231952435987167510576) (lf 3326259) (lf 3326259))) (node (node (lf 7896026205551489900678) (lf 6715398552731947221016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 1130511268542185492) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 9002749775282748817420) (lf 7852630117) (lf 7852630117)) (lf 3178857))) (node (node (node (lf 4764803079) (lf 734173611149213724) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 7896071241543333707806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 891802896575283236) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224480056519836713138) (lf 96768029491236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7526974222789667537028) (lf 1008913531129298998) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 7896107289032050409536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1513262256791027728) (lf 972885282054144068) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 3178761) (lf 130856380121176) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 6641611572038928285712) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 1130512367516958732) (lf 65424633258007) (lf 65424633258007)) (node (lf 123160135041180) (lf 129751499767816) (lf 123160135041180) (lf 123160135041180)) (node (lf 3473729) (lf 118754235842640) (lf 3473729) (lf 3473729))) (node (node (lf 101715094462613) (lf 100065759117336) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 1130493676490096662) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 135249460641806) (lf 7047274535) (lf 7047274535)) (lf 3309941)))) (node (node (node (node (lf 286727) (lf 3473791) (lf 286727) (lf 286727)) (node (lf 1269899) (lf 7084333436405832597532) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 1130538756467507222) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 96766955749396) (lf 7449976939) (lf 7449976939))) (node (node (lf 40133852274697) (lf 1008892084880695324) (lf 40133852274697) (lf 40133852274697)) (node (lf 101166882275492) (lf 7527136368864564609070) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175328511995280900106) (lf 91266444738587) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 135805995245751) (lf 134151559610406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9731956871) (lf 13423370312) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 1130480481410842632) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1098987171132375110) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 1153012775078117412) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 1130494775464869902) (lf 35737953558553) (lf 35737953558553)) (node (lf 140752589652184) (lf 1107960283043528712) (lf 140752589652184) (lf 140752589652184)) (lf 3178833))) (node (node (node (lf 1335443) (lf 819734301515366416) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 105563585773596) (lf 105014031999119) (lf 105014031999119)) (node (lf 918844288368394372) (lf 13288824902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1957999) (lf 6789194534027151147028) (lf 1957999) (lf 1957999))) (node (node (lf 110511187370117) (lf 963857187447529502) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315218445) (lf 7527136372163099492404) (lf 7315218445) (lf 7315218445)) (node (lf 130306960629957) (lf 138000521101360) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753864687800) (lf 118759604551736) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 26939175854089) (lf 5756068777307456864272) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 1130511267736879112) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549287205854838808) (lf 1130534362850115672) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227943) (lf 7969885242734605287460) (lf 3227943) (lf 3227943))) (node (node (lf 118209782161559) (lf 7526974227183351070744) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515701) (lf 1098963530759962638) (lf 1515701) (lf 1515701)) (node (lf 1892515) (lf 134149814779916) (lf 1892515) (lf 1892515)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 819738698689306648) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 7084360459103108497438) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 16510050422) (lf 1646665) (lf 1646665)) (node (lf 140753462198448) (lf 7305658333195195957270) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1946296333) (lf 864790088797028387) (lf 1946296333) (lf 1946296333)) (node (lf 61026049777679) (lf 8265006136212335362102) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528134) (lf 138001057972280) (lf 130856783528134) (lf 130856783528134)) (node (lf 3162371) (lf 134153707094086) (lf 3162371) (lf 3162371))) (node (node (lf 792713258540826760) (lf 7526974222785304559632) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857885867424759956) (lf 698140415009931276) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 7231799291609604079624) (lf 1827019) (lf 1827019)) (node (lf 3211577) (lf 8781623053369664536624) (lf 3211577) (lf 3211577))) (node (node (lf 31337759301653) (lf 95667712540696) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 137998642053140) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 90169483231246) (lf 6778560549) (lf 6778560549)) (lf 3309929))) (node (node (node (lf 2617434119) (lf 783712101566103580) (lf 2617434119) (lf 2617434119)) (node (lf 12282290311) (lf 112160789856286) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 137999715991588) (lf 57729259970569) (lf 57729259970569)) (node (lf 1675403390463279156) (lf 11006509092) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 918820095555379332) (lf 918839888039215168) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8781505959233624260750) (lf 117660629778496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1130533261996294212) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 16509747304) (lf 3326217) (lf 3326217))) (node (node (lf 29139004497941) (lf 95667175669776) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 1130522263121756172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827031) (lf 7305658325498614562824) (lf 1827031) (lf 1827031)) (lf 3178821)) (node (node (lf 119307280490633) (lf 105563317338136) (lf 119307280490633) (lf 119307280490633)) (node (lf 864796144030826654) (lf 1130500273559961622) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798663) (lf 7231862345302922264590) (lf 7986798663) (lf 7986798663)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 684626310546522128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 156132597514252) (lf 7084360458003596869660) (lf 156132597514252) (lf 156132597514252)) (node (lf 1663171) (lf 11141341222) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 9932767252) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205143287027277830) (lf 810737553727979550) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166882259080) (lf 7527172397661583638574) (lf 101166882259080) (lf 101166882259080)) (node (lf 1925323) (lf 1071947981182058534) (lf 1925323) (lf 1925323)) (node (lf 16577896633) (lf 107763951239216) (lf 16577896633) (lf 16577896633))) (node (node (lf 96217938911371) (lf 13690830915) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 1130485978969063432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 118757658394704) (lf 135804116066455) (lf 135804116066455)) (node (lf 3359007) (lf 792723701350400036) (lf 3359007) (lf 3359007))) (node (node (lf 47832447000599) (lf 7896107262643771342864) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 882790748645785614) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 82472767504396) (lf 942183) (lf 942183)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 900827137522073616) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 109961632350236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 14496235547) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 10066984982) (lf 1958123) (lf 1958123))) (node (node (lf 13490069641) (lf 810743601377476654) (lf 13490069641) (lf 13490069641)) (node (lf 7315169293) (lf 7527172400960118521908) (lf 7315169293) (lf 7315169293)) (node (lf 1062970472097464516) (lf 138000521297968) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 25502318700) (lf 134152767569976) (lf 25502318700) (lf 25502318700))) (node (node (lf 44531361882121) (lf 6715299469142098378768) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 137997836746760) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 138004682096744) (lf 14564384921) (lf 14564384921)) (node (lf 3375405) (lf 9076770951952484466724) (lf 3375405) (lf 3375405))) (node (node (lf 100615985488007) (lf 6420178589958019465240) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 9932333076) (lf 12953526425) (lf 12953526425)) (node (lf 1990851) (lf 6493992581253686394892) (lf 1990851) (lf 1990851)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 7896017198347805163550) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 747687708499165220) (lf 40136939708425) (lf 40136939708425)) (node (lf 17181802672) (lf 891795194960723990) (lf 17181802672) (lf 17181802672))) (node (node (lf 86321394720907) (lf 12080930868) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318524477583) (lf 112162400469046) (lf 97318524477583) (lf 97318524477583)) (node (lf 130856783495310) (lf 1130534360702631992) (lf 130856783495310) (lf 130856783495310)) (node (lf 3227907) (lf 852048) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 6420178585559972954128) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1130493675819008012) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 90169080578056) (lf 2056403) (lf 2056403)) (node (lf 3440955) (lf 972885277557784644) (lf 3440955) (lf 3440955))) (node (node (lf 48932092846103) (lf 7084360455804573614104) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056363) (lf 1130533258775068692) (lf 2056363) (lf 2056363)) (node (lf 16443547845) (lf 107761669537806) (lf 16443547845) (lf 16443547845)) (lf 3260783))) (node (node (node (lf 10134560903) (lf 819740898585133084) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 123155906297886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 1130538757407031332) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023543) (lf 130852890460196) (lf 2023543) (lf 2023543))) (node (node (lf 17043571204103) (lf 12886237248) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416622097) (lf 7896125307828606435400) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254355) (lf 1130537660042870852) (lf 65426915254355) (lf 65426915254355)) (node (lf 3375377) (lf 17181802604) (lf 3375377) (lf 3375377))) (node (node (lf 99516071190675) (lf 7084360451406527102992) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 1071941932861472780) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556769360) (lf 882780299124572168) (lf 193520556769360) (lf 193520556769360)) (lf 3342661)) (node (node (lf 972861642219094152) (lf 109961363914776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 21475369016) (lf 891797948437413910) (lf 21475369016) (lf 21475369016)) (node (lf 16040911047) (lf 9002749776382260445198) (lf 16040911047) (lf 16040911047)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 734172510832263184) (lf 1335429) (lf 1335429)) (node (lf 990878240020267148) (lf 8264952078723155656732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 16845766704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742797) (lf 134150351650836) (lf 7315742797) (lf 7315742797))) (node (node (lf 110510650499207) (lf 900809546275553310) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452171) (lf 8265060175009817395246) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1107976778201088038) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248985305) (lf 11812012080) (lf 17248985305) (lf 17248985305))) (node (node (lf 10671480967) (lf 1008918479804039244) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 738675560167014408) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 138004547862608) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490079) (lf 7305739405685070168100) (lf 3490079) (lf 3490079))) (node (node (lf 87421443301523) (lf 117657408552976) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719513) (lf 85221681266702) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 91268860657676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 9664225296) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 14430052551) (lf 2056296) (lf 14430052551) (lf 14430052551)) (node (lf 1958063) (lf 6493992586751244533782) (lf 1958063) (lf 1958063))) (node (node (lf 5033287691) (lf 918829986595848227) (lf 5033287691) (lf 5033287691)) (node (lf 1351139264657915916) (lf 7896125296833490157620) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1062970472097415308) (lf 1098975076504469552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 25636552814) (lf 13153992772) (lf 25636552814) (lf 25636552814))) (node (node (lf 10035389073414974177288) (lf 83572547584016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025317) (lf 1130533257969762312) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 1130537662727225452) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3457327) (lf 140748495061028) (lf 3457327) (lf 3457327))) (node (node (lf 6715326495144419672198) (lf 7526983234382605828120) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 1130494775867523092) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 7969732107153134878732) (lf 7315726437) (lf 7315726437)) (lf 3228003))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 100066161770526) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745223) (lf 828752501791981604) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986896947) (lf 140747555340310) (lf 7986896947) (lf 7986896947))) (node (node (lf 112709673787525) (lf 918834390481076278) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384971407) (lf 123157516910646) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 1130512371275055172) (lf 53331750395921) (lf 53331750395921)) (node (lf 3350935) (lf 16509747280) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 7379409277394614468624) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1130500272888872972) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 108860778528776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 1107993268392362052) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846089) (lf 7896017195049270280216) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559197) (lf 10066550806) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 9530310670) (lf 1892455) (lf 1892455)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 900805692213452828) (lf 11208351879) (lf 11208351879)) (node (lf 12416589991) (lf 7527082325669036064814) (lf 12416589991) (lf 12416589991)) (node (lf 119310502125705) (lf 882796796832153638) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798647) (lf 96768163708966) (lf 7986798647) (lf 7986798647))) (node (node (lf 9961376916589078724614) (lf 1008911880586788928) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450159) (lf 123158993305676) (lf 1450159) (lf 1450159)) (node (lf 65426781003799) (lf 108862053679174) (lf 65426781003799) (lf 65426781003799)) (node (lf 3277077) (lf 6494001601647080685604) (lf 3277077) (lf 3277077))) (node (node (lf 99516071190661) (lf 8264952072126085890064) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 1107970729880502284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556769360) (lf 891787498379329544) (lf 193520556769360) (lf 193520556769360)) (lf 3293511)) (node (node (lf 972878684850651272) (lf 123155503644696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 869299194305118384) (lf 972862741730230294) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 7969741115451901263886) (lf 15503777959) (lf 15503777959)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 1286299) (lf 86871887822876) (lf 1286299) (lf 1286299)) (node (lf 1153027620096901296) (lf 1130534358420930582) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1621353597059760200) (lf 6051207677487115059220) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 100067235512366) (lf 12416491657) (lf 12416491657)) (node (lf 118760746303624) (lf 137999850012710) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781975) (lf 118758396592166) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 918844288233209928) (lf 9731956875) (lf 9731956875)) (node (lf 1581233) (lf 138004682096667) (lf 1581233) (lf 1581233)) (node (lf 119311441748119) (lf 138001997692998) (lf 119311441748119) (lf 119311441748119)) (node (lf 3408153) (lf 747687705076613156) (lf 3408153) (lf 3408153))) (node (node (lf 810731505810817156) (lf 8264961079325340647440) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 16845488142) (lf 1515577) (lf 1515577)) (node (lf 1153045214564942040) (lf 1107960283043332104) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293515))) (node (node (node (lf 1204363) (lf 810727101253836816) (lf 1204363) (lf 1204363)) (node (lf 1288046537603203086) (lf 8264961085922410414108) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 125907571875973) (lf 13154607172) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726093) (lf 6789140490831622602772) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731907717) (lf 10603487262) (lf 9731907717) (lf 9731907717)) (node (lf 7315267627) (lf 7527091336166825705524) (lf 7315267627) (lf 7315267627)) (node (lf 12249124496039062568972) (lf 891809493645049904) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140753999134904) (lf 107764488110136) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 9346855575561) (lf 15033720928) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 828747552714588168) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348761) (lf 118757658525784) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326245) (lf 7305793448880598712356) (lf 3326245) (lf 3326245))) (node (node (lf 118208171548823) (lf 6715317487938654404632) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 1130533258372415502) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925351) (lf 9395896332) (lf 1925351) (lf 1925351)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 878288798956634136) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 7527055295275178770462) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 16375832692) (lf 15503909063) (lf 15503909063)) (node (lf 17248936113) (lf 738672809240461334) (lf 17248936113) (lf 17248936113))) (node (node (lf 1155085) (lf 1008901984982138926) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 7527136373262611120182) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966907023) (lf 1130511270958104632) (lf 14966907023) (lf 14966907023)) (node (lf 2105537) (lf 13288210502) (lf 2105537) (lf 2105537))) (node (node (lf 97316510998665) (lf 6715317483540607893520) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 698136016963354636) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 78074452492296) (lf 2056413) (lf 2056413)) (node (lf 3408183) (lf 7969822198936891752496) (lf 3408183) (lf 3408183))) (node (node (lf 7896026205551422750854) (lf 7084333434206809341976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 891797948303196180) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 9076536751577721241612) (lf 7315693605) (lf 7315693605)) (lf 3211625))) (node (node (node (lf 1543626759) (lf 711654507528044572) (lf 1543626759) (lf 1543626759)) (node (lf 12282355879) (lf 8265006123018195828766) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1130512369127571492) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007157) (lf 101166076067876) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 900825489529700416) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 112163071557696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1130522266879852612) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 135254426697816) (lf 3211529) (lf 3211529))) (node (node (lf 15944596496403) (lf 6715398548333900709904) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633159703) (lf 85221547048972) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321431) (lf 134149546344456) (lf 15101321431) (lf 15101321431)) (node (lf 3506497) (lf 135247849914448) (lf 3506497) (lf 3506497))) (node (node (lf 119307280507029) (lf 7896026202248525037592) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 747682760361295894) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 17181032462) (lf 7986864231) (lf 7986864231)) (lf 3162487)))) (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 1286173) (lf 7527055294175667142684) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 11006148635) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 101165002326036) (lf 7449960523) (lf 7449960523))) (node (node (lf 9739988966106397196292) (lf 1008895937198424092) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 105564793733166) (lf 96768164659336) (lf 96768164659336)) (node (lf 1679563) (lf 91269867831334) (lf 1679563) (lf 1679563)) (node (lf 1112522164304265398) (lf 135251071254566) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 96217938927759) (lf 963880284506996808) (lf 96217938927759) (lf 96217938927759)) (node (lf 3691421747) (lf 1130481580922486792) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1130537660177088582) (lf 135804250415255) (lf 135804250415255)) (node (lf 3473693) (lf 7231916400593078714404) (lf 3473693) (lf 3473693))) (node (node (lf 17044108140563) (lf 8265006115321614434320) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953542169) (lf 792718756098211854) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 78074720927756) (lf 843877) (lf 843877)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 7896071240443822080028) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 16845946950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960495) (lf 90170020102166) (lf 7449960495) (lf 7449960495))) (node (node (lf 13490004101) (lf 963859941058854942) (lf 13490004101) (lf 13490004101)) (node (lf 3288637453) (lf 105565196386356) (lf 3288637453) (lf 3288637453)) (node (lf 121509793800333) (lf 972874286937866288) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056435) (lf 12348883000) (lf 2056435) (lf 2056435))) (node (node (lf 44531361898505) (lf 5829855753602429288464) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 891797947497889800) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346862616) (lf 1130537661385048152) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3260711) (lf 891802893152731172) (lf 3260711) (lf 3260711))) (node (node (lf 100615985488019) (lf 85772107743256) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 1130537656418992142) (lf 12416622745) (lf 12416622745)) (node (lf 1990891) (lf 135249326424076) (lf 1990891) (lf 1990891)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 864780748853870616) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 7379508364282998194206) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 16846340214) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973843120) (lf 882787995705966614) (lf 15973843120) (lf 15973843120))) (node (node (lf 42333143965709) (lf 864790095440904244) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142049619144025096206) (lf 7527172402059630149686) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 122059348295822) (lf 1130522266074546232) (lf 122059348295822) (lf 122059348295822)) (node (lf 3187075) (lf 135253218738246) (lf 3187075) (lf 3187075))) (node (node (lf 96766755192972) (lf 85771570872336) (lf 96766755192972) (lf 96766755192972)) (node (lf 9002839869819446395028) (lf 10403020812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 7305586267904576503816) (lf 2056415) (lf 2056415)) (node (lf 3277113) (lf 882806687403638840) (lf 3277113) (lf 3277113))) (node (node (lf 48929945346069) (lf 7895990173451506008088) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 1130522263658627092) (lf 1466523) (lf 1466523)) (node (lf 16443613413) (lf 91268994875406) (lf 16443613413) (lf 16443613413)) (lf 3342697))) (node (node (node (lf 4764917767) (lf 810733698323603484) (lf 4764917767) (lf 4764917767)) (node (lf 15503646887) (lf 7896125284738862252062) (lf 15503646887) (lf 15503646887)) (node (lf 57730333810761) (lf 1130533259848810532) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443662517) (lf 118758262374436) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171471) (lf 918839882200670272) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 16309182611) (lf 1071964473856475204) (lf 16309182611) (lf 16309182611)) (node (lf 3162383) (lf 2097256) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465157) (lf 7895990169053459496976) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107859607) (lf 85221547245580) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038111) (lf 7231952413996934955016) (lf 14967038111) (lf 14967038111)) (lf 3195205)) (node (node (lf 119309428007061) (lf 7896071238244798824472) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 1130504671606538262) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 7305649321597894688782) (lf 7986798631) (lf 7986798631)) (lf 3277175)))) (node (node (node (node (lf 1106053) (lf 734170311808974864) (lf 1106053) (lf 1106053)) (node (lf 103914386137229) (lf 7379508363183486566428) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 16845684774) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 118757188632596) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740205143287027277828) (lf 810734798842003486) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1400875) (lf 109962840309806) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1130534359494672422) (lf 1663115) (lf 1663115)) (node (lf 17249001689) (lf 108863462883376) (lf 17249001689) (lf 17249001689))) (node (node (lf 10671480971) (lf 13691805772) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 9127026696) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 138003205521488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408159) (lf 9076590807967389319204) (lf 3408159) (lf 3408159))) (node (node (lf 30238650327059) (lf 112159850332176) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 1130511268139532302) (lf 101717107974297) (lf 101717107974297)) (node (lf 843843) (lf 6051207673089068548108) (lf 843843) (lf 843843)) (lf 3195219))) (node (node (node (lf 2483101701) (lf 918813493921603600) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 112160655638556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504451858498) (lf 16846094424) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943791) (lf 118757322850326) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490135177) (lf 864786796906020910) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279309082636) (lf 109963242962996) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 990904631520952460) (lf 1130533260654116912) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3113076) (lf 135252279214136) (lf 3113076) (lf 3113076))) (node (node (lf 44533509398541) (lf 7084234350616960499728) (lf 44533509398541) (lf 44533509398541)) (node (lf 99517816152213) (lf 1130522262853320712) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 138005084799080) (lf 15101272265) (lf 15101272265)) (node (lf 3391789) (lf 1071946878650482724) (lf 3391789) (lf 3391789))) (node (node (lf 118208171532423) (lf 6715326495137909162008) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515673) (lf 16845537300) (lf 1515673) (lf 1515673)) (node (lf 1990819) (lf 6789140486433576091660) (lf 1990819) (lf 1990819)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 918817891967852568) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 8264952079822667284510) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 1130494776941264932) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986913395) (lf 891795196571336726) (lf 7986913395) (lf 7986913395))) (node (node (lf 112709673787531) (lf 12080144436) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221927) (lf 7896125297933001785398) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978770662473870) (lf 1130537659237564472) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 3260675) (lf 15838576720) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 6641539514444890226704) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 747682759690207244) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728667) (lf 96766150443016) (lf 1728667) (lf 1728667)) (node (lf 3473723) (lf 107759119499332) (lf 3473723) (lf 3473723))) (node (node (lf 31337759285257) (lf 7379508360984463310872) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056347) (lf 1130534358286712852) (lf 2056347) (lf 2056347)) (node (lf 16443547813) (lf 108861181181966) (lf 16443547813) (lf 16443547813)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 864780749122306076) (lf 11208302727) (lf 11208302727)) (node (lf 11879637157) (lf 8265105202209998159902) (lf 11879637157) (lf 11879637157)) (node (lf 99135164195684672269221896) (lf 792724804284579878) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986896983) (lf 134151425392676) (lf 7986896983) (lf 7986896983))) (node (node (lf 25840603766799) (lf 12885450816) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477585) (lf 117661166649416) (lf 4362477585) (lf 4362477585)) (node (lf 65426915254343) (lf 1107993270875504708) (lf 65426915254343) (lf 65426915254343)) (node (lf 3408145) (lf 135255903092846) (lf 3408145) (lf 3408145))) (node (node (lf 99516339626131) (lf 7379508356586416799760) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 1130534357749841932) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556769360) (lf 7969876220142187741192) (lf 193520556769360) (lf 193520556769360)) (lf 3162439)) (node (node (lf 972878684850667668) (lf 112160387203096) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 21475369008) (lf 1130512368188047382) (lf 21475369008) (lf 21475369008)) (node (lf 16040911015) (lf 9076536752677232869390) (lf 16040911015) (lf 16040911015)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 702640711203520528) (lf 1138823) (lf 1138823)) (node (lf 990895282651873428) (lf 7084369465202851627036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940559313576148996) (lf 12348489755) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893035) (lf 135249863294996) (lf 893035) (lf 893035))) (node (node (lf 10268778631) (lf 900806791725080606) (lf 10268778631) (lf 10268778631)) (node (lf 15772016811) (lf 117659421818926) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1130538757541249062) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248985273) (lf 130853695766576) (lf 17248985273) (lf 17248985273))) (node (node (lf 11745222791) (lf 14362632278) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 1130493675550572552) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 130852286480464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522847) (lf 7969822192339821985828) (lf 3522847) (lf 3522847))) (node (node (lf 100615582834835) (lf 123154966773776) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 137998239399950) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 96766418878476) (lf 1892581) (lf 1892581)) (lf 3178841))) (node (node (node (lf 4630618117) (lf 963849490866397200) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 123155772080156) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 15838961772) (lf 15503794375) (lf 15503794375)) (node (lf 16040943791) (lf 6789140491931134230550) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 11677319203) (lf 9597722763) (lf 9597722763)) (node (lf 1351139265060569100) (lf 8265060178308352278580) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 16040681671) (lf 1130537658700693552) (lf 16040681671) (lf 16040681671)) (node (lf 3129462) (lf 118760409858116) (lf 3129462) (lf 3129462))) (node (node (lf 10035389090457605750792) (lf 7895891089861657165840) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025301) (lf 1130534357481406472) (lf 134702591025301) (lf 134702591025301)) (node (lf 190221015138330) (lf 1130537662861443182) (lf 190221015138330) (lf 190221015138330)) (node (lf 3162419) (lf 6789194543922755797030) (lf 3162419) (lf 3162419))) (node (node (lf 7895918115861830975622) (lf 86871619387416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1130500273425743892) (lf 1548467) (lf 1548467)) (node (lf 7852597349) (lf 738667311682322444) (lf 7852597349) (lf 7852597349)) (lf 3260771))) (node (node (node (lf 1006706695) (lf 10201096216) (lf 1006706695) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 8264961087021922041886) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 1130504672546062372) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577896691) (lf 972859989864153110) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479126669) (lf 12215148598) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015105872015) (lf 8265105215404137693238) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750363153) (lf 107757508788251) (lf 53331750363153) (lf 53331750363153)) (node (lf 3449251) (lf 2097232) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 7526983229984559317008) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 1130504670935449612) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305037) (lf 9127460872) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 972886377069412422) (lf 3375425) (lf 3375425))) (node (node (lf 10330428896601853558792) (lf 8264952076524132401176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 10403102742) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 129751902421006) (lf 7449944167) (lf 7449944167)) (lf 3178869))) (node (node (node (lf 13355835527) (lf 900827138327379996) (lf 13355835527) (lf 13355835527)) (node (lf 11879637129) (lf 98967723868206) (lf 11879637129) (lf 11879637129)) (node (lf 119310502109321) (lf 1130511269750145062) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986667575) (lf 101166210285606) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961448974183116652550) (lf 1008911876090257472) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751783057) (lf 8265105227498765598796) (lf 106114751783057) (lf 106114751783057)) (node (lf 65426780905495) (lf 138001997496390) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293461) (lf 6789149506826970382372) (lf 3293461) (lf 3293461))) (node (node (lf 99516339626117) (lf 7084369458605781860368) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 1130538755796418572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345490649) (lf 7969885227341442498568) (lf 141302345490649) (lf 141302345490649)) (lf 3342663)) (node (node (lf 237595) (lf 8265105198911463276568) (lf 237595) (lf 237595)) (node (lf 9445602264933595545776) (lf 1130522263792844822) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720617126) (lf 6789194530728616263694) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 1302683) (lf 8264852999531353325596) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 1098963531296833558) (lf 565315) (lf 565315)) (node (lf 197919140266056) (lf 90169885884436) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 40133315338247) (lf 10469531676) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416589961) (lf 7896026214343152943150) (lf 12416589961) (lf 12416589961)) (node (lf 118760746287240) (lf 972868789379727398) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577781943) (lf 11140923430) (lf 16577781943) (lf 16577781943))) (node (node (lf 87420906365063) (lf 13423108168) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450129) (lf 138005219033115) (lf 1450129) (lf 1450129)) (node (lf 122610110881991) (lf 1130533262130511942) (lf 122610110881991) (lf 122610110881991)) (node (lf 3424537) (lf 9002758795676143108132) (lf 3424537) (lf 3424537))) (node (node (lf 810733704834072708) (lf 7379562399781945344016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 1130493675953225742) (lf 35737953558581) (lf 35737953558581)) (node (lf 140752589668572) (lf 140746615816200) (lf 140752589668572) (lf 140752589668572)) (lf 3457357))) (node (node (node (lf 1335435) (lf 810737552788455440) (lf 1335435) (lf 1335435)) (node (lf 157232243359766) (lf 7379562406379015110684) (lf 157232243359766) (lf 157232243359766)) (node (lf 125907840311429) (lf 16845930564) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 7305649324896429572116) (lf 15906676941) (lf 15906676941))) (node (node (lf 110510650499205) (lf 10940039198) (lf 110510650499205) (lf 110510650499205)) (node (lf 2885984269) (lf 8264961099116549947444) (lf 2885984269) (lf 2885984269)) (node (lf 130305886871749) (lf 1130512369932877872) (lf 130305886871749) (lf 130305886871749)) (node (lf 135256306548920) (lf 108863999754296) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 26939175854093) (lf 15033172035) (lf 26939175854093) (lf 26939175854093)) (node (lf 29140480991253) (lf 1130504670667014152) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106505241) (lf 138003205652568) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162407) (lf 7969876235535350530084) (lf 3162407) (lf 3162407))) (node (node (lf 100615582834823) (lf 7084252369413516525592) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526453) (lf 1071941932995690510) (lf 12953526453) (lf 12953526453)) (node (lf 1990887) (lf 118756651761676) (lf 1990887) (lf 1990887)) (lf 3539291))) (node (node (node (lf 10000343173) (lf 783709901133471768) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 95668115193886) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 16846323828) (lf 14430036103) (lf 14430036103)) (node (lf 17248919729) (lf 8781388851895389683734) (lf 17248919729) (lf 17248919729))) (node (node (lf 1946263563) (lf 1008913530592428078) (lf 1946263563) (lf 1946263563)) (node (lf 61026184060943) (lf 105565330604086) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 891813891691561016) (lf 16040648847) (lf 16040648847)) (node (lf 17248821441) (lf 118760544075846) (lf 17248821441) (lf 17248821441))) (node (node (lf 792713258540826760) (lf 7084252365015470014480) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 6936804533563976614036) (lf 698139315498287116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 81372987424776) (lf 1810587) (lf 1810587)) (node (lf 3424567) (lf 828759095439196208) (lf 3424567) (lf 3424567))) (node (node (lf 1253401) (lf 7379481339386699038744) (lf 1253401) (lf 1253401)) (node (lf 1564827) (lf 1130512368053829652) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 6051198666989325418510) (lf 7852564549) (lf 7852564549)) (lf 3228009))) (node (node (node (lf 2617368583) (lf 878288799225069596) (lf 2617368583) (lf 2617368583)) (node (lf 11745419399) (lf 7527172388865490616350) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745221) (lf 972867689868099620) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852679221) (lf 107763145932836) (lf 7852679221) (lf 7852679221))) (node (node (lf 918820095555379338) (lf 900825483422752832) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8781505959783715651726) (lf 7896125303430559924288) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12470512451469747699730) (lf 107762542248004) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 3227913) (lf 17181638744) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 7379481334988652527632) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437233557518980268054) (lf 137998105182220) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1843423) (lf 135249057988616) (lf 1843423) (lf 1843423)) (lf 3522881)) (node (node (lf 101715094462601) (lf 8264961083723387158552) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 1130494776001740822) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 6125057700878335901710) (lf 7449927751) (lf 7449927751)) (lf 3211639)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 1279038238836817932) (lf 95667980976156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 11007123492) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205138888510980100) (lf 1008892084880957468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 7896071250339426730030) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772262603) (lf 137999850209318) (lf 15772262603) (lf 15772262603)) (node (lf 17249001717) (lf 17181229094) (lf 17249001717) (lf 17249001717))) (node (node (lf 10671497359) (lf 13690830883) (lf 10671497359) (lf 10671497359)) (node (lf 3691405331) (lf 698139315229851656) (lf 3691405331) (lf 3691405331)) (node (lf 135804116164807) (lf 1130538759688732742) (lf 135804116164807) (lf 135804116164807)) (node (lf 3490077) (lf 7305703376888051138596) (lf 3490077) (lf 3490077))) (node (node (lf 30238650343447) (lf 7527172381168909221904) (lf 30238650343447) (lf 30238650343447)) (node (lf 1405154423445291032) (lf 1130500273023090702) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 876645) (lf 81373255860236) (lf 876645) (lf 876645)) (lf 3244369))) (node (node (node (lf 1089541) (lf 864770297789153296) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 8265006121918684200988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026930679425286276) (lf 1269840) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927727) (lf 101165136543766) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268844169) (lf 963857187447791646) (lf 10268844169) (lf 10268844169)) (node (lf 7315267621) (lf 7896071253637961613364) (lf 7315267621) (lf 7315267621)) (node (lf 130305886822541) (lf 1130522265537675312) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056427) (lf 129754720993336) (lf 2056427) (lf 2056427))) (node (node (lf 44533509398543) (lf 6420151563962208682000) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864357) (lf 1130512367248523272) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272279) (lf 1130538760896692312) (lf 15101272279) (lf 15101272279)) (node (lf 3309863) (lf 972867686445547556) (lf 3309863) (lf 3309863))) (node (node (lf 118208171532435) (lf 7895909108658213191704) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526425) (lf 1107970730014720014) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 17181016076) (lf 1925315) (lf 1925315)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 864774695835664408) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 7527082316872943042590) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964805) (lf 2097179) (lf 48933166964805) (lf 48933166964805)) (node (lf 140753462198448) (lf 7969876227838769135638) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 5167521805) (lf 918833290969448500) (lf 5167521805) (lf 5167521805)) (node (lf 11142328842871013457958) (lf 109963377180726) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 130855441318030) (lf 138001058168888) (lf 130855441318030) (lf 130855441318030)) (node (lf 3195139) (lf 17181491270) (lf 3195139) (lf 3195139))) (node (node (lf 96766755192968) (lf 7895909104260166680592) (lf 96766755192968) (lf 96766755192968)) (node (lf 9002857884217955877012) (lf 16845471756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 675614716265152520) (lf 1826971) (lf 1826971)) (node (lf 3359035) (lf 882806689014251576) (lf 3359035) (lf 3359035))) (node (node (lf 31337759301641) (lf 8264925054926368129048) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056371) (lf 85222084116500) (lf 2056371) (lf 2056371)) (node (lf 15906676933) (lf 96766553096206) (lf 15906676933) (lf 15906676933)) (lf 3211631))) (node (node (node (lf 4765048839) (lf 810737553593761820) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 8265060166213724373022) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 1130534359360454692) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547829) (lf 11006705700) (lf 16443547829) (lf 16443547829))) (node (node (lf 17043571204107) (lf 918841539252813888) (lf 17043571204107) (lf 17043571204107)) (node (lf 4362477615) (lf 8265105220901695832128) (lf 4362477615) (lf 4362477615)) (node (lf 1089988771729391762) (lf 1130534361507938372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3211535) (lf 134156257230956) (lf 3211535) (lf 3211535))) (node (node (lf 10182836929063844724740) (lf 8264925050528321617936) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 137998105378828) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826975) (lf 828737103596027912) (lf 1826975) (lf 1826975)) (lf 3227973)) (node (node (lf 119309428007049) (lf 8265006119719660945432) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926222979120) (lf 882790749182656534) (lf 175926222979120) (lf 175926222979120)) (node (lf 6912794663) (lf 7969732108252646506510) (lf 6912794663) (lf 6912794663)) (lf 3342711)))) (node (node (node (node (lf 1138821) (lf 684626312694005776) (lf 1138821) (lf 1138821)) (node (lf 121506572181645) (lf 98966515908636) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 11811553307) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 9932963860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84122371432583) (lf 819741998096760862) (lf 84122371432583) (lf 84122371432583)) (node (lf 385067) (lf 112161863598126) (lf 385067) (lf 385067)) (node (lf 1679437) (lf 1098969578946330662) (lf 1679437) (lf 1679437)) (node (lf 17249001657) (lf 11811815472) (lf 17249001657) (lf 17249001657))) (node (node (lf 11745222795) (lf 963882476215304227) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 10402988040) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 10402725968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440927) (lf 1153018272636338212) (lf 3440927) (lf 3440927))) (node (node (lf 47832447049751) (lf 7896125277042280857616) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 891797947900542990) (lf 12416639157) (lf 12416639157)) (node (lf 843811) (lf 7969669056758351577100) (lf 843811) (lf 843811)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 918841536031588368) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 7896125283639350624284) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 851995) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958119) (lf 135249997512726) (lf 1958119) (lf 1958119))) (node (node (lf 7379382255801213173892) (lf 900815587817930787) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351139265060618276) (lf 7896107282434980642868) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 1062962225558880396) (lf 1071953478740197424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3113068) (lf 17181376568) (lf 3113068) (lf 3113068))) (node (node (lf 44533509398537) (lf 7379382255796850196496) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573477) (lf 74773770231816) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272217) (lf 138005219033192) (lf 15101272217) (lf 15101272217)) (node (lf 3457325) (lf 1098968476817358884) (lf 3457325) (lf 3457325))) (node (node (lf 118209782210711) (lf 7084261376612771282968) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 1130493676355878932) (lf 417835) (lf 417835)) (node (lf 8929278100447367282850) (lf 7231862344203410636812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 918823944382414872) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7084369466302363254814) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 792723704772952100) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852679219) (lf 972859988790345750) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093899) (lf 864791188510081078) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 8265060179407863906358) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 1130538758749208632) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293443) (lf 15972810832) (lf 3293443) (lf 3293443))) (node (node (lf 3422724115) (lf 6715326490739862650896) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 1130494775330652172) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (node (lf 3506491) (lf 1107993268392165444) (lf 3506491) (lf 3506491))) (node (node (lf 48929945329673) (lf 7527082313574408159256) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 1130537656821645332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15369543845) (lf 9530114062) (lf 15369543845) (lf 15369543845)) (lf 3309935))) (node (node (node (lf 13355786375) (lf 864776894858919964) (lf 13355786375) (lf 13355786375)) (node (lf 12416508069) (lf 6715425586424339398702) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125765) (lf 1130500274633703462) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986896951) (lf 135250937036836) (lf 7986896951) (lf 7986896951))) (node (node (lf 25840603750407) (lf 963875879145439267) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953460911) (lf 123158724870216) (lf 12953460911) (lf 12953460911)) (node (lf 48934106488855) (lf 1130538759554515012) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457297) (lf 135256305746036) (lf 3457297) (lf 3457297))) (node (node (lf 86321931657349) (lf 7527082309176361648144) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 1098963530625744908) (lf 135801968320663) (lf 135801968320663)) (node (lf 23623114840) (lf 882780300735184904) (lf 23623114840) (lf 23623114840)) (lf 3211591)) (node (node (lf 7969822186296669536392) (lf 7896125281440327368728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926222979120) (lf 85222218137622) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577781959) (lf 1153011674090078222) (lf 16577781959) (lf 16577781959)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 878287698908119056) (lf 1204359) (lf 1204359)) (node (lf 990895282651873420) (lf 7527091322972686172188) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940561512599404548) (lf 12349300792) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693645) (lf 17181081620) (lf 7315693645) (lf 7315693645))) (node (node (lf 110511187370119) (lf 900827138461597726) (lf 110511187370119) (lf 110511187370119)) (node (lf 15771984011) (lf 123156980039726) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 1130504673351368752) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443449529) (lf 134152230699056) (lf 16443449529) (lf 16443449529))) (node (node (lf 11745353871) (lf 14362001475) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 747682759421771784) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 138004682096720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178789) (lf 828752498369429540) (lf 3178789) (lf 3178789))) (node (node (lf 118207768879251) (lf 5829873772398985314328) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 1130522263255973902) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885)) (lf 3211609))) (node (node (node (lf 2483200005) (lf 734172511369134104) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 8265105201110486532124) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 16846258284) (lf 13490512007) (lf 13490512007)) (node (lf 16040911023) (lf 7231862349700968775702) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 1107982275759226928) (lf 13624729743) (lf 13624729743)) (node (lf 3129454) (lf 13154189380) (lf 3129454) (lf 3129454))) (node (node (lf 79724190736521) (lf 5829873768000938803216) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 1098963530357309448) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827037) (lf 1130538762373087342) (lf 1827037) (lf 1827037)) (node (lf 3195187) (lf 7969786164642314584102) (lf 3195187) (lf 3195187))) (node (node (lf 7896026205551489900690) (lf 8264852997332330070040) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 1130504671472320532) (lf 1548459) (lf 1548459)) (node (lf 7047258181) (lf 8707601870102859120652) (lf 7047258181) (lf 7047258181)) (lf 3309923))) (node (node (node (lf 1543577607) (lf 963853888912646168) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 7527136360068471586846) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 882795697320525860) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662547) (lf 140747555536918) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093893) (lf 12214362166) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 7527172407557188288576) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513254010118275088) (lf 107762542051396) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3514795) (lf 14496366680) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 86871082516496) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 882790748511567884) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101304989) (lf 118756383326216) (lf 15101304989) (lf 15101304989)) (node (lf 3408193) (lf 108858631127110) (lf 3408193) (lf 3408193))) (node (node (lf 10330573028832560988168) (lf 7084369463003828371480) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575607) (lf 16845553686) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 130851414065166) (lf 7986815079) (lf 7986815079)) (lf 3228021))) (node (node (node (lf 11208417415) (lf 918823944650850332) (lf 11208417415) (lf 11208417415)) (node (lf 12416508041) (lf 8264952088618760306734) (lf 12416508041) (lf 12416508041)) (node (lf 118760746303684) (lf 891803996086911014) (lf 118760746303684) (lf 118760746303684)) (node (lf 13798700558169410289718) (lf 107763280150566) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9961448981879765196806) (lf 1008913531800387648) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12953460911) (lf 123159664394326) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419557713788998) (lf 972886381565771846) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162391) (lf 7231871364596804927524) (lf 3162391) (lf 3162391))) (node (node (lf 6641530511650192507012) (lf 7527091316375616405520) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 698140415144149006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345474265) (lf 891787499989942280) (lf 141302345474265) (lf 141302345474265)) (lf 3457353)) (node (node (lf 253979) (lf 6641539521041959993372) (lf 253979) (lf 253979)) (node (lf 1153027620231151800) (lf 85222218334230) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760200) (lf 7969786151448175050766) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (node (lf 1269907) (lf 6641611578635998052380) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 1130537656955863062) (lf 581699) (lf 581699)) (node (lf 197919140249672) (lf 91269397528596) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 13745036271621) (lf 963856087936163868) (lf 13745036271621) (lf 13745036271621)) (node (lf 828759099600830600) (lf 8264961095818015064110) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 1130522264866586662) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 130853024677926) (lf 16577650871) (lf 16577650871))) (node (node (lf 96216999387271) (lf 13422362691) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953460881) (lf 698134917183275016) (lf 12953460881) (lf 12953460881)) (node (lf 135804250415303) (lf 1130534361642156102) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375389) (lf 9076545771971115532324) (lf 3375389) (lf 3375389))) (node (node (lf 810733705035423876) (lf 7527136352371890192400) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772813337) (lf 747682759824424974) (lf 31339772813337) (lf 31339772813337)) (node (lf 140752589668568) (lf 972852293282758664) (lf 140752589668568) (lf 140752589668568)) (lf 3490125))) (node (node (node (lf 1597579) (lf 810727102260609040) (lf 1597579) (lf 1597579)) (node (lf 157232243359758) (lf 7527136358968959959068) (lf 157232243359758) (lf 157232243359758)) (node (lf 1026932878649893058) (lf 13288128539) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307833233612) (lf 7969732111551181389844) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268778629) (lf 10603749406) (lf 10268778629) (lf 10268778629)) (node (lf 7315218469) (lf 7379562419573154644020) (lf 7315218469) (lf 7315218469)) (node (lf 112713566560397) (lf 96767425773616) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753998905528) (lf 12348686392) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 44531361898509) (lf 15033983072) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 882790748243132424) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287234073) (lf 1130533263338471512) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 882795693897973796) (lf 3211559) (lf 3211559))) (node (node (lf 118207768879239) (lf 7379400274593406222360) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 1130534357884059662) (lf 12416622745) (lf 12416622745)) (node (lf 1892547) (lf 9396092940) (lf 1892547) (lf 1892547)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 810737553325326360) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 8264925058224903012382) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 16509747227) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17181819116) (lf 9076536757075279380502) (lf 17181819116) (lf 17181819116))) (node (node (lf 1140957189) (lf 819754099167117364) (lf 1140957189) (lf 1140957189)) (node (lf 61026049810471) (lf 7896071254737473241142) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845455) (lf 1130512370469748792) (lf 16040845455) (lf 16040845455)) (node (lf 17248821441) (lf 13288407110) (lf 17248821441) (lf 17248821441))) (node (node (lf 79724123619464) (lf 7379400270195359711248) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 1130484879725854732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 6124994647185017716744) (lf 1827027) (lf 1827027)) (node (lf 3178809) (lf 882802289357127728) (lf 3178809) (lf 3178809))) (node (node (lf 13745439023113) (lf 7527055291976643887128) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 85222083919892) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 6051207674188580175886) (lf 7852564517) (lf 7852564517)) (lf 3260777))) (node (node (node (lf 4764852231) (lf 783715955829489692) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 109961766567966) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 1130522264732368932) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564533) (lf 108862657576996) (lf 7852564533) (lf 7852564533))) (node (node (lf 918820095354028164) (lf 918839882200645667) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959783715618958) (lf 8265060184905422045248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 138001863475268) (lf 16309215443) (lf 16309215443)) (node (lf 3293449) (lf 16375513192) (lf 3293449) (lf 3293449))) (node (node (lf 15944596496389) (lf 7527055287578597376016) (lf 15944596496389) (lf 15944596496389)) (node (lf 11437512781245968695318) (lf 972862741059141644) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101321375) (lf 17180983304) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 119307280507017) (lf 7527136356769936703512) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819226783) (lf 792718756635082774) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 6789140487533087719438) (lf 7449927719) (lf 7449927719)) (lf 3228023)))) (node (node (node (node (lf 548883) (lf 112161125400643) (lf 548883) (lf 548883)) (node (lf 156132597514260) (lf 8264925057125391384604) (lf 156132597514260) (lf 156132597514260)) (node (lf 1630403) (lf 16845668388) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 108861583835156) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205143286557491204) (lf 1008913529384468508) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166882275464) (lf 8265006131814288850990) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758980235) (lf 1130533259983028262) (lf 13758980235) (lf 13758980235)) (node (lf 16577896665) (lf 101166881374256) (lf 16577896665) (lf 16577896665))) (node (node (lf 11745239183) (lf 13691543628) (lf 11745239183) (lf 11745239183)) (node (lf 7717969971) (lf 1130484879457419272) (lf 7717969971) (lf 7717969971)) (node (lf 118211661586583) (lf 140754334302278) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522845) (lf 7969786163542802956324) (lf 3522845) (lf 3522845))) (node (node (lf 47830836387863) (lf 109960827043856) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 1130504671069667342) (lf 106115288719541) (lf 106115288719541)) (node (lf 827459) (lf 6051198665889813790732) (lf 827459) (lf 827459)) (lf 3293521))) (node (node (node (lf 872488965) (lf 900799095143686160) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 7527172387765978988572) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878448541828) (lf 2056272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1648378493627318318) (lf 107762206408726) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 110511187435657) (lf 1008895937332641822) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315267597) (lf 8265006135112823734324) (lf 7315267597) (lf 7315267597)) (node (lf 130306960629901) (lf 96767425970224) (lf 130306960629901) (lf 130306960629901)) (node (lf 25502318700) (lf 130854232637496) (lf 25502318700) (lf 25502318700))) (node (node (lf 26939175837705) (lf 6641512492847125954576) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 85221278613512) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384969) (lf 138004547862632) (lf 14564384969) (lf 14564384969)) (node (lf 3326247) (lf 8781623046772594769956) (lf 3326247) (lf 3326247))) (node (node (lf 118209782145171) (lf 8264843990133075312664) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581241) (lf 1130538755930636302) (lf 1581241) (lf 1581241)) (node (lf 1925283) (lf 6125057699778824273932) (lf 1925283) (lf 1925283)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 900809545872900120) (lf 13221601413) (lf 13221601413)) (node (lf 15369281669) (lf 98966650126366) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 2097403) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181819056) (lf 882787997316579350) (lf 17181819056) (lf 17181819056))) (node (node (lf 5167620109) (lf 12080021539) (lf 5167620109) (lf 5167620109)) (node (lf 11142328842871013457934) (lf 7896107283534492270646) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 130856783528078) (lf 1130533261190987832) (lf 130856783528078) (lf 130856783528078)) (node (lf 3219847) (lf 14496235600) (lf 3219847) (lf 3219847))) (node (node (lf 96766755176584) (lf 8264843985735028801552) (lf 96766755176584) (lf 96766755176584)) (node (lf 9002857885867424645268) (lf 738675560435449868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 675614717875765256) (lf 1728715) (lf 1728715)) (node (lf 3391803) (lf 101162049732664) (lf 3391803) (lf 3391803))) (node (node (lf 48929945346057) (lf 6715425574329711493144) (lf 48929945346057) (lf 48929945346057)) (node (lf 1400987) (lf 137998642249748) (lf 1400987) (lf 1400987)) (node (lf 15906676901) (lf 101164599672846) (lf 15906676901) (lf 15906676901)) (lf 3244399))) (node (node (node (lf 9597689991) (lf 810733699330375708) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 117658348077086) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 1130537657895387172) (lf 57729796874249) (lf 57729796874249)) (node (lf 134706416615604) (lf 129753378816036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 25839664226315) (lf 12885426211) (lf 25839664226315) (lf 25839664226315)) (node (lf 3288719377) (lf 112163608428616) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 1098986071620747332) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 135255768875116) (lf 3244303) (lf 3244303))) (node (node (lf 86321931657363) (lf 6715425569931664982032) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 1130533258238197772) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 828737105206640648) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 828746454143238280) (lf 7527172385566955733016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926222979120) (lf 1130511268676403222) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577847527) (lf 738668411193950222) (lf 16577847527) (lf 16577847527)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 878285499884830736) (lf 1204357) (lf 1204357)) (node (lf 846763051944411276) (lf 7896017197248293535772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940561512800755778) (lf 11812429872) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613))) (node (node (lf 9731907719) (lf 864777994370547742) (lf 9731907719) (lf 9731907719)) (node (lf 7181033515) (lf 7896125293534955274286) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 1130537658029604902) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577667257) (lf 118759067680816) (lf 16577667257) (lf 16577667257))) (node (node (lf 96217938911367) (lf 1008918477656555596) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 16845438984) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 16845176912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3473695) (lf 7231952429390097743908) (lf 3473695) (lf 3473695))) (node (node (lf 84023517546404981246148614) (lf 8265060158517142978576) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526455) (lf 1130512367651176462) (lf 12953526455) (lf 12953526455)) (node (lf 942147) (lf 90169349013516) (lf 942147) (lf 942147)) (lf 3408215))) (node (node (node (lf 1409392645) (lf 10939924496) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 8265060165114212745244) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1269864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911023) (lf 6125057705276382412822) (lf 16040911023) (lf 16040911023))) (node (node (lf 1006739467) (lf 900815593925050414) (lf 1006739467) (lf 1006739467)) (node (lf 1351139265060618252) (lf 112162266251316) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1062970472097464460) (lf 1130534360165761072) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 25502318700) (lf 108864805060676) (lf 25502318700) (lf 25502318700))) (node (node (lf 10035244958226898321416) (lf 7526956208386795044880) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101716973625493) (lf 137997836943368) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564270233) (lf 1130534364192292972) (lf 14564270233) (lf 14564270233)) (node (lf 3359023) (lf 1107975676206317604) (lf 3359023) (lf 3359023))) (node (node (lf 118209782145159) (lf 7379409281792660979736) (lf 118209782145159) (lf 118209782145159)) (node (lf 172626681348122) (lf 747682760227078164) (lf 172626681348122) (lf 172626681348122)) (node (lf 1876069) (lf 7305649320498383061004) (lf 1876069) (lf 1876069)) (lf 3195235))) (node (node (node (lf 7231862348606289805445) (lf 10200834072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 7527091324072197799966) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453641) (lf 1130500274499485732) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986896979) (lf 82470352060438) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321394720901) (lf 900819991971561526) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 117659958689846) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388905489) (lf 891820488761327684) (lf 44535388905489) (lf 44535388905489)) (node (lf 3318163) (lf 16375513168) (lf 3318163) (lf 3318163))) (node (node (lf 3422740499) (lf 7084261372214724771856) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508531) (lf 792718755963994124) (lf 65424767508531) (lf 65424767508531)) (node (lf 1663131) (lf 107761266884616) (lf 1663131) (lf 1663131)) (node (lf 3522875) (lf 972885278631592004) (lf 3522875) (lf 3522875))) (node (node (lf 48932092846101) (lf 98966247473176) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559221) (lf 1130538756333289492) (lf 12953559221) (lf 12953559221)) (node (lf 1099008066820014244) (lf 118756785979406) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342703))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 10134610055) (lf 10134610055)) (node (lf 11208532105) (lf 7379508373079091216430) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 1130504672680280102) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798679) (lf 17181212708) (lf 7986798679) (lf 7986798679))) (node (node (lf 81604190059559036492267526) (lf 963875879145463872) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702673) (lf 117661435084876) (lf 11879702673) (lf 11879702673)) (node (lf 65426915254295) (lf 108857020432411) (lf 65426915254295) (lf 65426915254295)) (node (lf 3522833) (lf 17181868148) (lf 3522833) (lf 3522833))) (node (node (lf 99516339658901) (lf 98965710602256) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 1130537656284774412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623114832) (lf 9076680864566774104072) (lf 23623114832) (lf 23623114832)) (lf 3227975)) (node (node (lf 972878684850667656) (lf 117657945423896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691389105) (lf 137998776270870) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781927) (lf 747675608838094862) (lf 16577781927) (lf 16577781927)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 711647910458277904) (lf 1335431) (lf 1335431)) (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840344261) (lf 16845832248) (lf 125907840344261) (lf 125907840344261)) (node (lf 893029) (lf 6125057704176870785044) (lf 893029) (lf 893029))) (node (node (lf 13490004103) (lf 918823944785068062) (lf 13490004103) (lf 13490004103)) (node (lf 1053937981793255562) (lf 8265105211006091182126) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124497688531386436) (lf 882802294390292528) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248755897) (lf 135251742343216) (lf 17248755897) (lf 17248755897))) (node (node (lf 6420178585566483398790) (lf 14362894422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579237) (lf 1130494775062216712) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 138005084799056) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 8781478931584518651940) (lf 3195173) (lf 3195173))) (node (node (lf 87421443301511) (lf 6420169582758764707864) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515703) (lf 85221681463310) (lf 1515703) (lf 1515703)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 702645109250031640) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 6715398556030482104350) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 15973179502) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248936173) (lf 7305649325995941199894) (lf 17248936173) (lf 17248936173))) (node (node (lf 11476787339) (lf 963865983540641827) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060971) (lf 123157382692916) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040681615) (lf 1130538758212337712) (lf 16040681615) (lf 16040681615)) (node (lf 25636552814) (lf 135253084520516) (lf 25636552814) (lf 25636552814))) (node (node (lf 97316511015053) (lf 6420169578360718196752) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460773) (lf 1130537656016338952) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810643) (lf 1130538762775740532) (lf 1810643) (lf 1810643)) (node (lf 3277107) (lf 8781623047872106397734) (lf 3277107) (lf 3277107))) (node (node (lf 7896026202252887867526) (lf 6641611576436974796824) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 882790749048438804) (lf 2056381) (lf 2056381)) (node (lf 7047258149) (lf 8781388846397831544844) (lf 7047258149) (lf 7047258149)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 963853888912908312) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 105563719991326) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 1130511269615927332) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577880275) (lf 91270471270436) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 1008906383028650038) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010555477762724118670) (lf 109964048269376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513262256791060496) (lf 138001863278660) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 3547567) (lf 129756868477016) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 8264852992934283558928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 891797947766325260) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832738461) (lf 9127657480) (lf 14832738461) (lf 14832738461)) (node (lf 3440961) (lf 972886378143219782) (lf 3440961) (lf 3440961))) (node (node (lf 84122774184073) (lf 7527091320773662916632) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 738675561106538518) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 134149948997646) (lf 7047274567) (lf 7047274567)) (lf 3277173))) (node (node (node (lf 13355901063) (lf 918820090991370268) (lf 13355901063) (lf 13355901063)) (node (lf 12416589989) (lf 7379517380278345973806) (lf 12416589989) (lf 12416589989)) (node (lf 110514207752328) (lf 1130512369261789222) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880279) (lf 108862791794726) (lf 16577880279) (lf 16577880279))) (node (node (lf 87420906365067) (lf 918844286085726280) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 138000520839195) (lf 11879702673) (lf 11879702673)) (node (lf 12617969311018801217558) (lf 1130522267014070342) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079))) (node (node (lf 702645114753925252) (lf 100065222246416) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 1130485979371716622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564942040) (lf 972852292208951304) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195211)) (node (node (lf 221203) (lf 7084261378811794538524) (lf 221203) (lf 221203)) (node (lf 1153027620231151792) (lf 137998776467478) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 197919140266084) (lf 8781623034677966864398) (lf 197919140266084) (lf 197919140266084)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p32039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133a049c239012514ae3b587f30f3a14aa85bc33b030108be117903e8b4f169c2d4802aa127424c3bc50b5895a10aa859c4ab094e1562858c5e508690dbe1b7837307a942be3ac87ec9faf1fcc3db85988edf3f5c3b750ad8cfa1f6c3f1c7f10fc540a611c805f012717ac81440918122000404950ab880a00d420d4fdf83c23f7a854c5ed2021429e3848712a14b0a6c1ea501ba0361daa851c035210d428611c85ed04c1427e160825ea13b1de4849825ea1371d643bd90228bd3101c2f484f3086d42663e486028f971f2c39746ff86b20cbc3a386fea12f17841ac86ff202a423a84acfb70ee9401e803872ea1271e9c39646cb8d961da2848c4ad01c5423e2dc8602a11b180c845cfff0f814226161825ea10f10142e2841aa00f1d643bd84348a37103c23b90068a3314642a3851aa10b196c2e885b4a10717448044f85881a3e12002c05d032e0014047508186c61bfa3e5c7590f9617fa83fd05b00c241f63e4808f0dcf1e9c373437f8bea01d4223437d86fa0f041bf507b808604f481d4ff5846e3fd237fc2390dfd41e60df81bd002e043405a507784720d6c13090150c0941d639490738fd21bba2d8c5b10b4a14242235071802e004c0dc46ff8bc201a4130434f8fa61bfa1a5c34f07760d2a112c1fd0d763dc4112506f8ad210e4289506d834615ac28b506b8aca16120e0c1c11c16075475441c183a6076470941bd838200740de4ef79dee39dc1988e1ca0d335146b183311aa138ce24584ca9c0338047098ea9039238ca700d0691c160744700506983ae072c716506782b205f2832c53320c71b042c35061804603547c5505f819a3fbc31082b720bb1fec39ac7d90e69416e2ef8602a0b3175412950578176037a82ac113005509c61f283e704e1414e20685d504a605cc01580d5085d41461f18376a09f05640dd480990120b3a826c20501d208ba825c7590f95412603690478c06411636587c0a08705640c150418d86194281fc0bb023d40f62b48558a07702ec0714f95840a3e542ac5039848240de2fb8270a06b14f42a084c8a06710342ad842e8b130ebc200422f8ada08ba2c3c5890a7a161a818c80d0eaf0edc3b38756a05f0d9c3f7c8070e8b1fbc3a2502d881a17442174fbf87ce3efa10ec203043940ae1d783f8a0230184808502986b60982813c6e10d971b2c3b98434a04b007c2da50238bda10d62038434a043101c03684368fbf1f4c3ef501f848217cc2da501d9f061b82281c15d0a0613b238fc71f20371fcc37150198c02405e12f90159f061f023c7c7a70f1d404e7ff8788a023101c21a808d201f1dcc3f886e0a01b334c1958bd4a01701bc2655009881a11ec803c049085940162da86ab0cbe1562801c3b70eb6200c3a650018f5615d220cc40508313ffe3f887729ffb01c405a4ffb927624c40ca892a8cbb1aac32e4ff9880a16f423084189fef15942c0465d8cba15627fac32b0b7e00f41244ff38b7a11943014747871a1c943f8874681d305640bf40e581ca00540744f8787ca3e1a718ce310ae93fc60fe818d04493fbe31086b49f8315dc718c3f30e471ebc3d887628c93081411744038db61c52118c5450a7a08c20c3c2fd0c9106060c08017030d100620183b908011b3e02984288d9b004436786cc8e0b15dc37dc6bd05a320043d440858fde1c12004c06102623b0c098805d1c6204c4030805b001237547e08ed4801304bc098808500be016c02c800900023a546ea8e8105a23ef4768836b06ea09cc2ed8ea71cd216fc39186031d721f0c367871f04920c7419582b11c223b4c0ac8053030619140f186a68daf1b5c37d4fed8bb618127f5c0bf05aa047a7f4c31306f13f8e7f1811e9fcf014c0c14fe59fa21d227f1c02303753f863f887c09fbf05640df474b8fa61d2a7eec40d047e015401544a98b9a12a42134fdb8b9a12a42174fd99faa180a7ebc6d70fc12e965d38ba50ab13f567e887c29fa7175402a842a9fa31fcc38f4fcf82b23ee6028834303051c8e0668fb88db31b6439140c1841203027e6c55b1f8b122c25946df8e3615dc36f87b28e233f143884fcb8c520b927e4c24104e13f1e0ac81b89f8b200c3d44fc382ea00aa7e0c4c51d853efe2b68205023a08c27d8c2031f613ef612085f904e13eee1ec83fe9f73176c7d646f98fa61be27dbc7f30ed51e5640187949f6b1c243d547338ff21cca7d9c7f70f551e663ca88030fe91b6e36d87989f63157c1ec821c9f5f1dbc3d387209f5b002c00085bd08323eae3018fa98ed61fcc3e14fa385ea3e8a7d3c6dd0ff93e9640087f49f470eb41fc4fa187463dba7cfc0dd04393e76121824507a93e6e7c883f09f331d74384c7f90e113e5e7c883ee9f2b05741174f938822104c2ac4f918fee1d727c7c3db1f1b05dc10d4f8b843a08641ed81829f130e740fb4f87840a06841174f858ba210b27c1c7f10e493e0617883f29eff03cc6e64f7d901a0fbc3b2c6df0ec91ed636587b50b31202635e88090e731f6439c473790061cda7bdc15900553de610282309eef092c14647f78ff21fda7bac75b1ee7200c3884f7190161c663d887189003200c4004f6f87ae0fe27b6c5990f821fc43da4f6b9002200c3ad4f6983f60bb41f980c90ec6084436ec6dd0e191bce38487f90de5086e101821a841f07ec1074f6783fa08927b2c4910991) (ReplayFast.packedGroup 6 0x1f0c7db90ee9df3124c267458d8b1a01c489481e7016a04848958305225e3be413e8de71e3a435c78c4ef99cd214e42b78ef9223e37ac8098de4a23f13843c48f831ffe447c79590231e05447e86f8eff223e43a286fc06521bd44d62f0825e9df33be47869013a026408a899c5bd0c0144b62f88446a25701c489481e70b1a39a4895912f225a09f478e84551e3144b67f082890a72159489651318f8217fa897c4471f1617c414485390aca133c2a0912d8d3e1612894c58d225244b48975013a0261382897ce690ef6398c13e90c8a25b1634895c2851cc544a62c680711cd2111c7c585f11cc60a1483a8e611b9239b472f8e71224f01943ec50759cda11ac73540fd80ca0b0412f907501f9449615083210e79448e24c8ff8a2071aa432d86a6a19337247338e5f1cc21cbe033872e8b1b163486490ff9b9239b473390d780ce41fe2ef907ea19301c48678f8b1b923cc67368e5f1e6239d2862c159203142762a3854f09951636734858d00e2079c05a830507060a247c5908ca127124c015508d9cda1154733458d870601c4734858d05123e2c3bd458d80e209ec3bd90cf0b1a11ac736508581a200aa7cfc6c708013cb607d907504bd1dee7cf8f2908aa3cb2397d0230bda0b043bd872f04bd41fe8468434a0f31b0c20050778b7217fa829c5651c651be637c80109e6301943fc458d9bda3cb47808f3100ca16340495019837606fc1f28f2f8ada3de22c6c5e100ca1cb43bc858d1e52115421a458d9f061f0439487cf0bc2111c2f8858d1e5d405e3e7862e9f3f11ac2298f2a9f1717e4223458d85921632401c07720f11fe62f090768fe7117483f47f1847e414a3f5c2031f151fa62f090188fb3178480b47d38bc218123dfc5e122051ef610290fe8f77179484e47b980be43223d8c06d21251ebe22c90d68f4f016c86f47a5881a42123d1c06d2189089e0fe82268ecf157c7cf4249846e0922108c1fb042108360fd820c882f101420b441d880a1072111c1fd0445096e11c825a886f101c21b425f8472097a12ec23904b9106e232841a8e371d9c38d470f8ece1c3a37bc7670ded1dfe3d8877e8f0f1ec43d747598f621e1a39fc7590e7d1ba63ac86e88ea31e9c3a846d58f4e1b523bcc7a70ef11e163ec87848efb1f643be46f58fb21bd23aac7f90ea91cf63fc873c8f03200c3c046d38fa61b4a3d0c7d30fd512263f484888f1b1fa43c644e58fe613923a9c7f30ea50c463f983108e771fc439d46c98fe21b222ccc7bf0b311e7e3de85988f271eec2cc47838f72166229dc7a50a751e063cf853a8eff1e8c29d47558f4214ea272c79309c912263c084888ea71dfc24447518f0612221dbc755076d1d3e3a883b68e831d4c1db473d8e9e0eda188c73d06211cee39d83108e7f1d0418846d38e7e0c42008c6d300211b4636880108d931b2400846d58daa0042858c067216116c603f85b0a14301b4850437f881e0dfa138c24104e1416611f90588a07104c281502380da408a367c40d0d9d12a620684a89fb710347ed4feb80f23faa0afc20702bd19863558660853f090c14f42178406085a10cc2030431087e101821e84a708fc1294429881a10a2217c40d085d18563568614888f103c22344ed882613b2116c205045908ce102823284570814115442b881a10aa213c40d084d433e2fa90ce9f7b02047de4fd3881a3f4a890c5e1215d447e033806d1bc944761e483c306f142363bc87a70f921812219c5df080e4234219511b833200aa857c465215d44662f080650f96024a88bc39f037909862f082392202098288ac6870d49444e2a084cea22318e4325458d8c5e16342ff510f8c72193a20dc03f083544362ee91012101442e23c840f0a0e0dfa884c04908f93f8629e854109951c962ef87251fc2416a3cec5cd0f391c3638683b70f621d523b9c31d03051cbe3ac872e8e4b08e420387250ee6098421b835109de06fa377c7e90dde03e280bc2391fda0b0c80b5107891612da80cc23905864062803c5df200d44162ef9044a15f00fc7f98fa908351c068578700a207024c880d0150c0543fe1208271045543f62de85df208d43ee2b690f989161322830c55f20c143de2dd85fe883710142de841aa1eb090414650f380be180c86a90e4a1c3101c87050f184720b2412f50ef880a106a876c23904c142e611c85e12171427611c90b105924272813c5df204d43ae091808ca06f01f41208375206d43a62ef8434a1cf163430050e58062075404750e3822a00aa870c4f5086d422611c9088a1bf178484f50dd8b7a436e2ed8600a1b304bc04650d78b76416a825c6e92096180286ad04b0dd1434e0a981cb032d43462618558a19f103c03f8511088d43362f187b78c1218bc2cc87cd0fe61eda268c7eb0fa61f42006c5e30c1219f43f287ed0fe61d643db87010b3200340cb44cd899a152426850cb8b8a19a2864c35b0e8e024a375c7f10dd51f3e3f487ce8faf18bc39787590fad1d36401874d076d427e11c909ea12713d484950c78eb21c02849c4070bda424c862c3592141430e0f480450169426e036909b21414306343837c8bd301b42f450bf80da024c84dd09b0e5d10b6206842ca127424c21b50bd8a9e152428946fd8fe21bf285dc35d0cf942e61ac8260a16b153c289479d881a013c85a45e98bd2424c049476b8916)) (q (ReplayFast.packedGroup 6 0x150425c4dc39f8a122c29e84c88eef177c22a84350eee3ffc3c687c11c89370616e85f31f9136fe01581ab023d36f6131811d037936ee8958f1a9b730f941bd4db780d643821ccc39907f1000e0018dc89b6b18443974db387ba0fea6d7c5751b271d543d54d8f82b23f9a42fc03702a6072c869885d10be44e2498c29b0b6920562a3854f099d1ef627b867c8bfb1f0c2fe46ef8a9a155c265458d858a18ba001ce6d0006019c2c6844920fd000e00186ef1ccd1cbe05e829e8ddf163423c8e6a800739b47338e690dde000c2c684770bf21cbc039844904fa02c40968e651cc639dc30287c30f8a3edc3c6841b09ba381424b90c51cde1ef471581d11ff618fc1318e71058a24b2397c0b30b191bbe37780028a573c6c24c852a8ddf09ec73046cb87c20ffa348c4971ff114ae72384dc86c71c2410740fd877a0872077c069217102ae295841a8007163473480ef015611246f78f031e221cbc79584771e4e0a2405980b10d96390c00185eb1e6e1a5479c4003825a019484f80fd1e5a1c9c0018fb7210e3cd41b186911e6d0d8e1b1839f12611b2e7818def1e220b0409680b301621b2c2f38f330c7225a2365cdef1e063c4414480fd0442445a055c0ef0512163405584490dde363c03186cb10291bbe22484770dde37946f485bd221a37cc34a8df48ddf397c3778f0b0b7a443478986951e2902ae07780ab0b19260680a90de81570a2422480ab1302363e6f286071bd526064c086cb8dde181c78640ab813e02cc055844908f211dc3658dc71bca37b46f485e1215e37140ac8fdf0722060a365ce5f0dde3c3c3658f0a8ddf1bbc86f46cb8bc201942de8ff3215e09843e083511f06437c71c8fdf1c4103be73680ef050a163422486cb1bca379c03485e121720d64396877904c211242dd85bd1be237a484184771bda43846f546cb81de163473486cb1cbd205683f8efe8d97364c6c782851e2e16f462d8c590bc2018c05980b1015611243018261221a1f0c3e083511e423edc7c18fff1e36097c8118db305923c6478f8479102a17d425d84c10d95363e03184491b1d364e142844908ee364c3038f189b27018c6c7c6ef217103be0778dc892771f04368cfff204503be2c684491cd203bc7218e370da238fc8118fff0f82112430246d19c8638dc2f08065050a2f7c5f080b3016202ac224847908ee390471d8e3d0bea448c8578ff306a2380c3e18fb70da23c6c25d84c11b261b2e3658d8f127615626c7c65f0d1524ee10a817e8d97008c0ad8559042a037a077c0ef0d96163404f80b3016202ac224893b1e563c0c84d8351037e06f4011856d1c66038a49dc4491276260686b8efe927711247338607a0463ffc30340ef8d96163404f80b3016202ac224847908ee03ba40acf1d0bc2388a077ce691cda03bc72f48119f6e05463e1860481df08e403285e110223c9420285bd22460d440df802302a20564713803f102a10643b4876d1f061b243c684dd01de097a40ac49501c520462f080651cca448c8578351037e056470246ef9f06181a365c2850b1a027c05984491cd241d440a8db90dde24ec4088eff0d963bf2408c23920e620442028f22927736dc6d78db5204616f47ff87c120b5204605b8065130241cc791803b21fd1bbe22480b3102a027c05880ab08f624ec40881d70dde36dc6d78d8f02b2439c84d46ef824e02dc6dd8eff1c3e019c2ef8435209e1ddc11086ee9b7741cc7334db99e323bec8398db292773ca478090731b7120567958f0320e636ea408c8111b6e36bc03385e90bbe408c3dd909b1b863ffc6df83510bde1f040df87af211e00a46e08dbd0c1a1e92408c127102a24ec4088f0500ca26047128159037e0d44876872b0e961dcc1c64f059dfe019c27985df086a3c1c7ff8f090f821a343d78f049c4b02dc03290731c4a00dc8948351037e054436a912f8f921812894c0371302019405b812721da1c9c366815103760884894507380ca02dc093902321361ddc1a89073037a088407c5075850a163404f80b3016239a423c9074a24716f413050ff9e361da47c186c921da0544873c351037d41d683a90c51c0a398c864c1d71cd541d689789388b1b41d42c680731f1643fa798c5bb0c053c6e01d91228b1b16346e447d98f823e0c876458d8fb241d42c690c89c8b13743008495228d16363ec90750b1a0a1479847d98b1a41d403a912d06fe3c6c14287d88e530f9411946d19c8638dc72280650592097c3948f830f9e1f04873862e81f71b4407d508d8c7213324c0c5e10bda3caa498c931031e260283ace6920ea4232796c2c11e5941d6734914120e903f609680fca283450403a84470b36402283ad0751cd13cc67338e2b1cc63cc472f514987b2086a8a3c5b7085545161f2822a9e630d6484d4f1b9e62398a711cf171c463c748578f1aa24f0c540af47d9a24e018c7368e5f1ce21f6473051279c8638dc72291271c71450e2af8218a28339942308e6c8da341cc36846cb8bbe019c01d86cb2245391e3c6876c9c77390c71d8e3d1c8e38dc2de80650f7d181e3e086058c0e162c302513f8b9a441a89ec48f018144ee6308c630ab144e61a78010a26f15b4116512f9b92049c6cb458d80e2163400b80a7203144ae7d49132a02b4054899512980ca03e4839872921da42842f08f2aa23f44cc2de803f2027) (ReplayFast.packedGroup 6 0xaac58c403b807616f410382030c0642bc3e18b0d1f6e421c1558b3d16320cec0288184965716f410382031656180c85787c30f923edc3739221160e2c3401d82ab210e2c6459e805106860612595c1510bc2177c10382091f6e106c30287c90dce48845838b2b163a2c34155824116320144911c40f0055488601a81d9243f0244004813516c54876306901ea43708fc1208288a43310342078480a42f081c1028509037531562de85bf193e015462a52158bba180a909c4611b754846030920f83b2023a2d3c2070412169a906c5a30c4d482e60b920b1875022e02e81c70115482e1578b4aa41312742348418a037106480d808ca40f0dac838520586d606e2901c0612403023486a9132a3ff103c2694ba5974a0b141608c90974b155c2a685450aa62e1c1618ba4a03b407404651fd81620a2a8fdc5df202147e60678210a3ef098c1ce828ea3eb0ecc0fa8051052147ce31186250b6947c67cd86b4a3df15ac34381b50a2d423621c811d21191d7e1b283f10e8a1d7a8f6c24304820b7a8f5c421090947a60d681b30055479e0fd8754a3cb0d0c17351e385320b928f0c40d082212c28efc3e50ad606d432451dd87ca068411551db8ad6068c11651d98ad6068c32451d787ca06c411551d58916473c25851d3a3823ed42ba51d1a3823ed42bb46f78dee1eca8e7c5d11e1210b48e6c0dd043d472e2a785490a2d472611391c78e2215d28dfc2f9237d47164008f730d7a089c31480eb09a5470e3388189044947060648210a37f098c17151bd8212111426651bb9eda18028dcc2f7029945ce056830522e546de0bb834aa36b14f42a09174a35b0bb48d651b3815a0c140a742e78ba6094a171c2e707860b8a8c8c3db232146c6087863905fe0b928d7c07b088d15c62b88feea35b0a5415b51ab84c60df28d4c67106f1463e29a918ea34f098c88e82e0a34b201c35d51a39ed61aea8d0c0db0431467e39b82caa33b0a54177905e875b0eb48cc519b89d2057a873c6c321cd466618190789f470f7c7d1519587be46528cbc4451c65460e1d89182a32b0bd41fc43fd87ae0e8c1fe5193892603028c8c177042d454e0b09152a2f70f7c8bd518f8aba3fda32fc65f09d946361b5807d1f8d3f2e0758fcaa3170f7c8c4c3a507f90c061d78300a30f1b0c8a051858aba41aa8c1c3d907f946061818400a2ff036c7d8517d87be0bf41ff517b85f63e828bcc6210d6d45de2ae916e9f87122c2584145815a0ecc0fb814503f2056403b81011f8545d631c810f099d45ce1d98290a2d30e9c0fc479f892645a236ac6d50f3d45c633186b2a2df1b04835516d8a6a418a1ccc3dd07313e7e1d88f9ea2971b0c8a5516b872e0fe28b4c1030181459e2a484b6a2cb3e4435951638b9a10b28b0c67103120df28afc26906ed1d667c886b4893f1d6424f47ef8fde1aea8aec8010d79456e31c82e0a2b3185c35a515782ee0d228aac4430b69454e3318348a2a31b0c1d88400a29f05841a5514d80f200aa8a3c55d228d15c63fe87870ae1452e1d28400a28f1b1c835514187ba0e6c1fe51398d763dc4113512f82d2083a895c77f101544a617d83df05c9448e153873ca21b19ec35d50ff86161d32875c3270571439e1d6830186021002381c10b05c9076e38181da8eb31d643fe47038e121c0a872c3dd071e3dba870c18921b719c41bd4e4984c60b7a6b4c6f50e2d351e7248d6900da01ac6a34d699c9235a40348d4a9c93017402f80611c91435e02f845b0bda023c8078436a1a3077c8274e419dfe0cb4738471f83a6390438f80909f5f010477f8faf210d3dee03b8f7aa17304d4048509582b23f726e0c0791b8142262df80330dc61b847e88f83049244d483fc2950e810026047800901211d062f0805f226a43b418582cf0e721d0283ac5e11b8d41ce026814ea08f00d43f950158dce1f247fec5e10c053fee018846721dd3f9623786049e2b175478a47738b921dca7efc56b1ef13e160a680e49e73012c206802b085e03540c24f378e960e3279ac79709f93cce02784289e5b00bc7944f2b8baa01542174f299e3e0232793c75d07e13c962ef845d00663c8e2df85048c27184c14f4f21806a023a78fc6e7225d3c762df90da9e3300bc02d90ea9e2f142423a8f8a9e2b01542164f13805e176c0988505a0960232280c5050a021562788c2c922693c3e3f880de9e1b071c0474f0b8bb6411a784c0531f093c1e25e90d09e0b179c8444eff865a3bfa781c5c908313c063ff86b69dff171c1244efd8bca00bc0989010891b123430a4efb86260dea738cfe5071939ae2f3805f02560b24046901d04bd399e22a86009c8f079c7fe4435892a10d484a84189c8b3eac20c4e4380de04f40f380b49c8300fc19582489c7f01a41ac90ec9c7b01b42f085bd089e411a71dc2491faa1812712c041089e38941244e399bde1f0a71bc31307c60dea715c53d0a2d389e0ce815e9c4b3f443e1905a8db301042e490ef06561dc436c82488c0f11643034e23932224d40c789589c43178470fcff50b7e3f62701c5690ed537d62df8df39fea37c67e887c30bfd37be7e882489bdb0d648914deb82ee37a61ed8de78abe086a6f2c0410b7e18043e18fb70832125483d4dc78b7e180a6e2c5e122651dce0208773049126062f089809b7b0dac6de8fbc8973017c87244b5896a))) (q (q (ReplayFast.packedGroup 6 0x94c19b828e81c303dc61d8b8701c20cec0168035083612b4611441b84060824073433b8406082420d833b0eeb048406f433b867647ec67c4435892a2d5c5b5433b883604d421a86e3067510d610182091f6e10d46118ff9092a039a21acc3b0b9a12b4217441b9876004c027804d0836125406c84351f6e2d5c66b8b6b18ba1c7e09a8b18886b10d43ba90e9185110d6104820500c2017c02d8c7d172a0b7408f441b809a012c0278203040a0394090841b0dc60234048806100be01740e28cd71786318463e8bf10b7a1c7c9038cc488372d247db85bd23f62f0c630871f210e106c6628d090d3a33f2070cc3b04060824651806101c210d404686e30dce3edc3e48b4301ce315482d4b43892a12b46538ff9193d10d61018209168503860308c3b040608240908435005a00d407084ad193d10d609082030412037c090820301ca013c64f8c550bbe10d25c3c5570a9a13225b5c4ad19b92d7e10182090dde2e425a1c02d006a327c377c4ad01cd03de07b802f169503de5ef803b00b203dc377807916be2dac5a190a919152d7e6808b5f19f200bc2378f2896d7177c22e8bdf20212d5e2de84188ddf03dc3774b4388ae345207bc03b0106020407b828a83d7322c64890dd18f103de041803b01020a3c03d807f00b2004c5ef8b57168603dc5cf846f173103de2248083187603dc8b18b0c81ef2dac5fe8c8b16ba345401780b708da03dc69186e103d6022c5e64b4380f601fc040805916862dac5fe8b9f19162d748f24b4380f6155c2a684cf003e30ec30685cf004217c42da807b00fe020402c8c73170e2df45a185e1005e023437086e71f061f248408601175a16ec32d8ba898e7020463986e11f06437c6084c739e322d2a5abc03b00f6020403f801f187631cc5c58caf16ae2f9c65385e1005e11bc7358f19196a1b8c37086e70c1a17c47db8f830f923c6c8408c9f197a1e947988cb8a40b3ecc35a50cb99020b045cc4ce180a633823b7c76f2195480e09e81410075480603786eea3cb00bc78c80b701ee1b8286bc20704120904040802aa16f155c10185450412039406f804f096141d60e680909657017c04646eb8bce484a364c20704122caa07bc2390dd63e0c12f825b01ee164c0c986c89e4711bc2f08f22a0932c349008cdc9e4b3dd41f84efd8eba0fb26ddc46f0b7e3c4a688c7350ec12fe6292818f17f13386103820302fd319686a908e98b3115c77e4c1d8b76412237cc6f902d930160e784f521ad2f7e01d8c17169604940978b8100de2c525bccbdf16f2113c2328cfc97bf335c672845919c12de6680844d1a452dd622785df22652dc6015840f09952d8e20784c8969f0e8458ec1a9163900ee60b803b169e2d2a5aecb9f0582322a5a9c98d019e251a5a7c2ab18192d1649d9074967b16bc313403b985a08241038fdd0aae1514259823f0076011c0158b3d182e2d2c1048207047e011c0158fdd184604cc24c844b106a02c44814b3d881e30a2595c23f008e00aa593c3cf078a0824102811f098a0b82591c10f02912c76343837a83d7081c1018051066e07ac0be403b807630da2f2c5e520212c1e02891e4807700ec1038209160e3f74586cb0d08d211bc66e4b0d965e11845934b078076305c583846f16c60aac7344b07961a2c1a01dcc17162a00ec9058b2b163a00bc59e8b4523f6155c2a685450aa62c8a5a4ccd7163231725a2c02f1656155c103854504123f74259847f168a47ec66b4b45805e2d1467c85df24052d1611f802f040e080c1048f1b093236ec3b88903145e177c374802b049600240288ab102d22f0a59ecb152416305c01d8b1d0aae081c2a28209167a34441558c651fba3384259848509322bba59ed20b182e00ec58a8b1d055630349058c17162a00ec58e8b3d16560aac2078207041208fc7ee802b00a22d246758bbf1fda00bc3e187c91f6e1b9c004808b038a485c5a24b49881e00bc5a787c30f923edc3738b491e36002404581c5242e2fd25a7d0dd0a56346a59ecb2b1e3e2cf25a4c207041208fc7ee802b00a22f1c78d8bbe968b081c1048bdf17ea3f7478d8bec967b00bc0048f19011a071402e9217098a2df258ecb2b16ce2c7459e8b4f00663c7c90f808d038a01745a44b3d963a103c1038209047e173c7ee802b16ba00b40288b45167a487c04581c51693485c5a44b3d8dc61b9c7db87c9210e43748998b7516e217742f0860d16f22d4c32d901e963b081c1048b5f163a177c0308fdd16ba00d49004b2b826a04bc5b14b23855644ea58ecb4f16be2c660308f24867702340308c288077305c103820900760cec5838b271fba2c3219dcc1706762d74302812f005e1f2437382ab0012023462e81d900be330413a8c788677305c103820304123f7419d8b4f0b7e00cc30287c30f923f443738249243e0c740e281cf03aa2d245a2805320cd0cee155812f0412081c7ee8f1f005e081c1028009011a07140ec81cf00be31645ef920518a100ee01d8c1680af018421b403b9e3e00ec5958811006a105420d9087183a0cec0978009011a071402b805f0406325485b8bb680af0cec097808d00c200240e781c5040e0824120827516322f0c02b92229633080c1028b188677080c5a28b75067606040e281e1011e01745a44b19a31a060419d8c0480772cac5838b230076178458e8275161b) (ReplayFast.packedGroup 6 0x34261f283d49a031cd48d64cfd831207ca67cc1951ecd33ce2a784b099df0be47474ceb849a0a42672c0c30439337633886a499af0c4c1318378998b107c2eb426f8b6a1a141378378998309342da4cbd8a6e1aa2342c6810d0a16d265cc0cd056d32d631886350b6932be1ed821a995715a42674ca788721462319c6330c6e16d2651c04b04a5327e2378f129933174479c4c9580aa3c3a3bac44f0ee9169e23885a6878b11541e24c918bc2423a645c05f241d321622d9210990311547854c7d8b92389263cc5df1ccd26062308980815711940554c73889e43f2630c01520c11fc602987f0970f17445c34b7189162dc262ec5bb24290f2e2e383ca98ab0f6c8ab4009805e002225cc4710971314602f8f10982f00fc8774bfd809e42425fcc065213d139620584e48e7708f439d473f847a1cfa369c23d0da50c4611e831089131024244475388121d4a3a8c4090ea11bfe0e486fe97e315943b54bed8ab6441a5f3c0411e0507ae02681ea97c701fc90b4bdf88ce428a5edc03f210d2f360f0918c978701c48684bbf80fe3c5a3b3c2030ecd2df62b68b7c8f4f173c3d3454d8ba215325dbc0811f152eb602a9058974b3dcc4008ba497530f848ec4ba58d763d9c33881890a2d2e7e3fa87ff1ee620043b282270d7a0b141f94b998e121fdc10791530d652e56131905097231a0434291f297170bcc1f64b87884e157c8e74b819ee620047b3835d0d752df61f3811d04652dc689f84b296d70c5446b4b698f5215d25b3cb6916ce15625afc1b5228915fe2ad857e8df302dc01b86f896bb063c7b34b49821a051a5a1c56d164f04347bc42d18aea0b4435d4b0d87c639224c8c7230aed25ae0d083e506ed235e17082e5017645323f9c7f3099d22de02991629133157c10e484f819608423f9d03f00f613223ddc2ed052a0fb41db835305951e9e02682528eeb16f482d803520251dc613886488ddf00cc2df87f28d93017c89a45a78b7a3eac85145539fa21dca2a6c053085d10d6038815903be06fa1e5c33104910f160368f0a870316fc82d433b9be2092216ec27f0691097e880825e84130d64130408b80ee070a01dc08b162a0cec01d806f240500ee61d82dd0676082404b844900761e746168c2308c2117c6914209867610d42ab82070a9a082404b80b116e2305c5c083c5048247b445b82c118210cee21a833b03d600ea19dc09f05ba0f3c2a683c50aa60e0401d8bdf00ea01cc037807105be14541e585a7195e328c5f38cab067613d44c845a785ba0e0401d8bdf078a01cc1e7806f05be0f2c03a854d0aa601c428a820516ba0cec2d3809b1c45169e5f182c116f90cee19d845508d633f21e5c0750a9a154c0388515040a25944b5895101362fe44964381886a07aa16ec2dd0dde01d423c840f086a435c104820700561b2401d8c3b0f3a169c223850922160f2c1e28381186e10d43b88c23185a081405684611132235c427818d17b51dc605a81ed05111bf602682908ddf022c58a92010dde155c2a6863909911bbe10285570a9a08242659203023d10d600980430075106e03687ba8677432c65342dd81162c520f5c2030412037a07bc209040a0b7403c811e8043008481240e18e3a1bf40cb408b810630ec07b808b08921e74586808b01ee30ec224879d19ca118c68a408b986e03dc61d82030412022c070802d006a2dac07340e18116038407b833b03d61bbc207841a83d703dc070808b0676103c0f5841ba1ae013c66e41eb81ee0384045833b0ee2081c10481eb1fba39a468d8ca7190216fc21a41eb98f2106c02f8c9f172204a40468c9f174a07aa3b8cc3b16d6080c104801301cd1bbe640805f194e13145cc8129203a1e9a32dc129011907ae37086e71f061f2489a81ea886b017c3f4441b81062c9c68d81210bb6320402f90488677022c07080f70676196c0908c3b0406106c3e18fb7086a039232dc4c5194e04a45cc433b81c203dc2de90130116020c61d820306761b8c7db8435083613147c2433b8b7a404c046833b098a106e86e8d1a8677016c5cc408b81c203dc19d841b009e012c02686ef0eea196c262808b0b7a404c302408b840a31745df85bf19d6176c30087c30f923f443738ff50122022c66081c5240e2fb232dc04f0eea0134025840f18761dc462e8bbf172216fc02d808d0dc61b9c7e887c90492180419885dd0bb633bc679865b19d51dc602787750106080c3b88ff9092a3e123b8c2050ee23edc37487c3011a0244899805b00ba07142ee8b7d175a0dd4838465b8c1a196c2e5901e8eeb30ec1018121026a04ac64f8b8b098a32d42ed91330f863edc5a180e48ddf106c00980e10dde048409a812b164e2e2a377c0f70836012c009833b01c21bbc046809100be01740e28bb717c6485c0ea8c848ddf03dc20d804d009e006419d80e10dce1f24377877500be3c8a3bac6e70f921b8c7db840f187631e40f5860d0be2421c8998c950bba172c64c865b0b691bbe62e8dc518a1106e19d80e1081e03dc61d82070412435c20d8495095a1bbc3ba8b49011a1b8c3708fb71f062d0c7fc8c5d18f208fc3d3802b00f62d7a5a4c2070412016402f802b047e31423bac0e1081e435c041824705151bbe10182090ee9106e20d80f68677038420780f7010630ec1018209005a00d4019803121ae1bbc62e8bbf0b9e)) (q (ReplayFast.packedGroup 6 0x9541bc4889945a0fcc3ae875b141e0a5444688891446493c8ae8e8f170e18b43158645061e3ab4755861f1eda17fa3ddd23b0d451b560bc888a84b309647b482f323da48a212cc1fb25460c748cc8a8f01920bbc14a91c12486489494683b90f7603ac0798f2f14c5095e12c82570da9490e3838731041a490c159528d868e0d24123816125194a9618486b18d620aca946d28d0419490e0b09242a5474a848cc8a2d05e628b447dc3f30eba1fdc8b847bb852a0bbc383870b0e121b7439b874d0dea1cd43ae82cf059608f409b82b7056618b4315805f0b8600cc124871d1f0643b418787bb11f61ed2950c66324214a6e2b6929b081e38ca94fd05525354a761f08f78a53715b43b592998cda19ac65a5297a2f2417465c52958ada1daa7b7c3e11edd4a4e8f9844309914a462b68f86a35309548d4528f8dba202a908d21123814a3690782b29e031c3c780528b81921bca386c1fb0e194a267b98f12a50f07e40f7853103854a161d4834aa5073e641f85281833e44da7bacf751e2549fe0108fc8a4fb1afc351527b86260de48e1926ea4f3415489b52778876133293ac4e70cfe49ce33590d0a48b491435e527183ea0d0c352526f86260dda936c64900ee3de2935c7f51002443273cce791b9a0b2474d52698872499e2b484c8a4cb010c05a45578ad2155a931c4ed0ab11bce10886f3026d498688681952489076e0ed820ea4bf0ccc1ea525d831206540fa853115d9496e0b081f49e8b15b43248f451ef11afe33886be9ee3089c7b886bca2bf06c48af41b58d0e06d41bd525989361ad28ddc6750cf246ea92bc55f220d495684e8514a4a70e241f8524f935e0e24511523f87820c5482a8f78857718a415d51458a62068c0f94f8d8ad22eda7a2c19920a93d06336824d069538a633586a485370a6c85b45578aae14525c3cc1b0e7928f612583449117092c1a546b1848e0d1a055c3ab01550aee075876a846301bc03b81f08157222c0908a3d04060f6c0bb80ab06260f8c1a2824b232237ac7c680e30a860a641ea40ab947a05dc1ed888b038a048411882f9249e0bcc68a83f30eb61d7440087330fee0aec5368ad517021aec8868e291e8a19c457d85311e861a940558b871e810aee0bb83db0abe087c88880c30c2e1ac491f82ba9be3388c4064231911618e451e817702420be40598df1228a0a44147823f04960994133853704623c5c0fa8485090610e40e1831518aa19ac8f9842ea4a310e4266524f84624936053924b84960a42924c66b18a908c61ed83e71bd646447c6903b04612dae1e083c916d548fe1238663236d28f64458a3d062648fc923c2f307e549167b88f66a47f0f8c3ad875d1ee6200438491e52456438635d90e11ecd28f61798a3ca41715b431c923e947b0fcc3ae87f722e20fcc3ae87090eb62004905910d147a1aec33885310d49490e123834a947b470451e52418eba0fca91fc11d0ed548f612290a29f971af47e58226a46f068c5be4fa79f4e08428b3c53d22cd222e44582f307e61d74384923705e60fcc3ae87f7062648f48b88c54a47b0bcc1f9875b1ee63c4c3ae870924560bcc1f9875b10020c4c1f281a106f648ee33886ba91170bcc1f9875d0e12222c91bcd1523822a646f58a0e91170bcc1f9875d0fee1d6c400812111160f6c0bb9221247603ac0798a5b221a34545398a6d0ad248da91dc2f307e61d6c39b88011ee604841138d15052a29b4167855f091618a410f87f314b615a48868a72a4430f6c6f591911f1a14f4359866318aa46dc1e0922091170bcc1f9875d0e121d6c7b9888b1e2648aa91bc76b111f18a48ae488b85e60fcc3ae870924161d6c400910d1f0a48dc0b0817102f2083c447888b146e28f42b5915d0c5248e682a876aa46f0fcc3ae87f722e21d6c400910d0e661c241a58247238228f414a81a30a62457415a81f50c52185c140864aa46b18a432552338fea1ffc918cb811c4548be116911b833e446a916d1ed041d48ae8e08a04a4534704507505582324152913cf751ecd4896184874ca44719b42da52219ef2013481d521f9bd62b9a871c11b21c5485e908820ea29b045c8a651cd82f64732908cfa70d65483e39a870aa41747045115207a07e004c81d5203883e12d2900cb990e25467e1f98295233e1d6a8ffc17302f600aa8f6cf9907e547960d08b7ca39f3dd41f94e2585f238928d6cf75044d4636059818903e9329e8f48648926314bc65343cf87920ef41e78930a2af27ec0ca89bca2a70f241de8346a29b04440155145849a02cc148513f849a175a89ac41123fd43f63248f95037d435e4f28adb031e296a868c3170cc11dbe3b78bdaa19714dc35250b789221852851c3150055427e8e090919f4e1ad2838c5db242541863ae90598e124702824c1730055155e2a784c88a8b15142ab90b7096d40960278484a027086c809821c92633e7449883d4a03b013482b50138096038a7c5c3db043a086c025903a9f0b1fdc7f74f3985e63452794c1311b353c8e18b83d49e2f1034207847c9e2703cc1134b6388222d8a788cf251fe13c3e7ba83ec9e17013c2174f03804606fa735c0eb031208aa14fc0bf053d399e06191069c9319a43ef87929c4b098c059828e9973188465c4e238eca0fc26f8c2f90c95348e1f886170eb1346e3fb86b49a2b3fbc3ff876507e5) (ReplayFast.packedGroup 6 0x1af43148fa18fee1ad45b5c6170c9523f64f692431d1e0fcc46bcb810eb51ade11483d7232902ae7d091930156298c11481210d6e0be418b83c102ee02ac7a088f911fa464411488d70c661b545b546b782ee3d046f58ae70c42298c47c88fd23220f6c62a834511be198c33580e30d6e006c01187f5250e3dcc14086332441464e7d083db1f4608a27d0c22902423e8405588fd11f22b245318a2d23821c1c7b982271ece03ac0c4819515da14c42b481f703e605e40b8809b00560a648c94fa1a53e08a417a8fa0a53f08a409083c307be02ac47e88f91592298c51691c10e0e3dcc1138f6701d606240ca8aed0a6215a40fb81f302f205c404d802b2327464c072929b8c721daa89ec29901aa44f2949c0e3043d453e331914ea4ab15a492a525d8b96189a921c2f313d945e60c8818d14e536c631480eb05c509460bd82510695235e18a831707920c2412283350cc607f447e866d0c660b9407582270e261fdc39e91790d6e2b9c15382a90546245c46b8db0a47337c435e52219592089c7b380eb24ba09dc17151cd8532464a8afc24304820b82733d0e31ccd417682e82b8a2ab099c17150a58a6e120a82fd28f0d794126189866d0cd609ba797c6ad21493c8e51e9056836306c40d5802a9ccf0b8c8f1826d00550d8635d83611ecd33963558f22947b012c026834a92331504249901284530ea41144613817e184a48bc55f07b64732470c4e90ab1237e1ed817b147923167b9873704460b2c0c488c384aa0dda398c3db0406157c6f5876718c2412465746b1847e09141a342b780fe38ca12cc4cf099a12448aa4229856e1ac446192a905de0a5482f825904520f9418983db0ada19249368f790356044c470928d068e245c11f855f20aa478431f8b62836b0f940da4229856e1ac446192a905de0a5482f825907b60484114856d0c9249b47bc80eb02261cc44629221037e005c0ac821b042e157c81d4731852a0f6c0d688e1251a1cc41f9919f0eb61d7440089170abe087406192431836237c1ad86ba922f245c48c802a8e631cc457348e18cc63db41ed8ae711fa23e43b3929e91bf238446f8e6715a91cc647e88f91ccd08a635888c325520bbc14a905f04b20f6c09083c1078e15b41148f2f118a48848b88349068e4a340b9823f048e4154116923b0e62457c7198ad48e631cc43ad82b307e6030c44c8ae6918b1ffc672876507e62b22114c259056e230c177829520be0f1c358856b1e5e4aa41e183c107b608a41a48347251a05cc11f824720aa2312797c2031f26157c48c48c58ad60a5411688c503660fcc3ad875d22ba1ccc31482b3226a030c91242298d6215ac15b88c325520bbc14a905f04b20484331868d0d323cbc91c81190452146428b8fbd087214fc657817b160e4a2605a828ca47323ec462515f9002457488686290ed62bea672c7f50ffe20043b2910d07e62bb2462cae711fa23e494d8e6691871ac415b825907b6230c462923906261b0c9148a8f19ca34541f9834915321d740bd81730abe1fdc35a861722be00ac06a9106a473096415b86b10d8648a45478d151532230c4628ce5150e0fcc3ad8801221a2a7c733d2750ad6122c733863f2525399e2b5855f07b6441c06e80d523d248e40b9905504591ac612c83db255248a473380ab25124ab414a831307e61d743fb87330eb63dcc68a8f1307b629b42af86b3043a198c06186b0a55b0fcc3ad88011ee6291c4e68d1516ba089c35e8a99153e4aae07586291c054a261f9875b10023dcc0908d1525564a245368a5b0abe44348ae821d14e618a424585690fe54aae52389cd1fe22a1a733d2a9245209641ed8a8f14c60a540fe8f1320be1c4c57387f70abe1acc35a86630c2e399c92150e19ee6200487052a98d860ada953c3450ba60d22952c6630d514a8e338851ca49f0c4c8d4c3e506f10ade8c082b7235248a492783f30eb61d7440087f70d4619c435c92978c52483c35a524fa30223e447e8259251a0484927923f8ada48fa946c3db02f60d2c0268216a49f15b447c88fd07b631541a3834900a205cc82a8f79045a0f9435186a90a16406491d801b1fc238cc80952398ada0d2c1a48f4104960c5c18a8cb5247148ee03f81bea44b464c01551a9a35209648c09229056e198c14a92971eda0f6c47e88f915ce157c3b3821b02e64a7a8d4c2b7230248a412c83db04062a3c46188c50156273468a8a990abe3ad4630876704360e240b98a8700560c4c8afc3e522bd34261898d0899cb198c8d442b7a30248a412c923b052a489415b83db14c60fcc68a8c4d0eba29b4921855f19c9490e39992a50e790ade8c0923b04b248a407983db1e263dcc15b875b0186033410e855f07e62b9a15bc29524521c4c38b87330e720b3c31486470c2e0ada1dbc3b71e2548ee8c09229151e0fcc3ad880123521aec33186710d4548a617982ef151d48968c0866323520bbc9128f6d14c548968c0866323520bbc14a80f31e261c4c38b87f70e720b3c90fc6290d6e483e30b8646a3532a3c1798f6da2ca0fca797c25901562a3c1778295252e487a1dbc719076d3ab6154873c9ad30a2414880731f912e1e0799138911335a409b47bba41e0ada12cd19904b228b40558a0f052a0bbc95183f30eb63dcc40087371e2628142b687bb11120c4c1f28f7901d61aec8d482ca9117)))) (q (q (q (ReplayFast.packedGroup 6 0xdce1d48439087601ec261840f090a0dcc8b481f702f236fc7de81c3051a044c11f911a9b7f0ea40fb8f871b7e230c7f59037216e1a94335922286e70ea403d84c3097a103c17583731f7a3ddc146823f049a3cac7de807b081e4d3435286630e62415c9958f6d26894d362a28fbd081e19c434585ab200a12ac99591a3a68a38a68d183f286e70ea41898dbf048209cc1b986a50cd619b42da8615077a02fc1e18feb068a0dec02981b086e70c4c346903706e60d1c1a5864907b6014c013817e9b7f0ea47bb828d047e09346df90b70b6a1a147144dbf878602fc6df5347a65a07e29a2c9e90a462ba2749c0e51b49099e075864b07521b0c143828f05224d1c23f8483081a3cac28f86930d32122c25684c91e52151c2b68e9321a247cc13391c926894d1e1d48291049a092c143864b0c2e00ec25e84c308764d1c9a5c51f240b48142ba53498986103c03c811d20aa1dc40d58fbca68f103c2428fdb1e56188c8f990051c514d169868956a6870a7c2da532787b605ec02782169e534c9c7945341862a0f3418b9262a2d314dc8b4533f87b648f41a48347047e47fa99ec55f09614cee182814ca1eb40dc2894e9b847e43d2143c23f050d3a4e6cd8e9b08ea3a4a99cc93d23f2256a99bc2ed12c93a660728e991b363a546a9846f02622d4a838c0e51d2e35747678da51dba4c9c2378b5290430bcc17688209d373a646cd8e951d3641c47485221a442039a06cc0d900552cf62d08b3c9c4f0c54713520d8b364832994c34d025204b46ad4e939d2a3a6c6a98c591d25005600a8013023d4c4626a84db2651467e7b689851eb7136456e41c383f207dc0b881c2850f09041434c9f81ce053a61fc2ed233d30de988848509063ef47958391052130467ad8f6108ba35fa58acc3b187e30b461b8c11162a327c5a550b5a16a132299ac5cd084d3c2e2e68f0aa667373c75381271b39048e99993351b46048c6ad5335824e04ac6a053339baa362c0988d429d53375c74180651d510d366e6834d1d29471e8e38f66a66303340648a00a65f01a4104532d82f205c482a532b9b4a3b747678ee11d063b7c6ae8c9f8b72017c64f4dbf847e09cc6df926ea6533db44c35317a61a4c5a993d3271b4604bc6ad5327826604d46a04f299d2a3ca46a953259ed228ba991c4470b4a13b2990c17102f2438a98fc5cd0c4d4c761768966a6370bbc5464ea99d9e3aec7418ea91dba3b8c23087f8a6130f6c10190a39f3a428c1ea4a41a6122902743c2c505823a1a98cc7870aed4c5e52082ef12ad3cfe16282c11e7d3d261648f48a62b01dc03781f4a627036c44c531185163cac242530f85da0bcc4b4530d85da0bcc4a847118aee1c44113429f87b6080c2d5829f19c94c2e38c8226a613255c8ce8a5ca60f3c941134a9189b613645484f4385da3d0a239c5270112136c2394f0380363c0a982c9c3126646744f35303821a476a8f6d1ed23f146e605691b8a6030f945a14b278ada0f8459352ff86164b5a97ec1a504da0df297dc26b051d455e25f865d0041435e8ab90d68043230c01085b4a5f3173c1295179975a094c2e784b08117009c0455157a2f2455a97bc3a91e814bd60ba821683cb079432440278046007408f40218042009c08f52f3898a11f2978c5d10cdd4bbe08d82e2a5db0ecc0fb52eb83f607f450252e98b9619ba445c55f02ea222a309c19b0c253df67be910ca5cf065481752e5834e01bc0fb4ca78ad6329a971c16914754abe1f192aea5c31d6c1f9488b81ba086235cc319111517ae2f385eb0d714b7e53e8385150d4b762738558a5b719fc2738512a5b3198c3505281a0aa4a0401550058bea401296bc2950e791b2e1ec86ca972b166c2e78d6891170e7c5ca473987c6098c5ca91c306f11c5e38987170e7a1ce4184888b05954b569548712a457398c915820ea5a70ecc14748c3804a007c08f43b5876a0c2446182caa5a30e1c1b351138a7a444a275c4eb0cc14b3e34992ce8ebf0c2c3af52cf8d321982966d2c90d791d7e1c2875e9f973dcc4008fcaa2d70f748b552cb87164a0c89752c9900a2034711d2a91c454b1e29b8bb6a58b064481752c386320dea960c7f50e0e083c19486b2a57f0aa43a652bd808607d2173c28905ce0a3a818c2a720614aee1ee839707f50c9619282b2a56f4adc58652b985f216263618588a56f0f245ca52b58c7246fa959c30320f30e5c83c46b785e61ada309c31917290b6616c861285cf011c17352b1876a0c7c15951818d860ebc8c0502f8cf640bc88652af9ee6200487083c91f95076e0b481daa55b185c25a52a98e121fdc94fc20f24870cbc359522b86621aca386c70d23813c067808210a44301340258344a1cb3b3c6ae812b1bad0d360958d5285bb0b741a65061869201441a342298036004c07140ab84523efc0554bc38a6e121247ed03b03f21a6451e40ab81560e5447e822901560f8c1898263172a0be41bc90e514c60bcc8308ea10d0e0f6c346828f17860d22872c22907c6098c93d5061a0c2298c8f6922aa0c34384383875b23820fcc5164cefa1c21d6a47ec0ab04520bd487240ab875202aa35bd06107e502ae11480ab0d6e23f452d8a63137a0bcc1c48cee91fb1adc11482f911fa2b2417983f30eba46563fb91938d6a185c88848fd81561adc11482f911fa3fc438987191016) (ReplayFast.packedGroup 6 0x3de489b83c107720d240f180e88a8b1aec98c880a850f0ea4143828f19d60ccc2b680bf0c96444408f84cb08224a642b086a48667120c90c864b22224a64318901f06663ef225fc3a919d60a3c2b680bf0ade151434c84bf0d5e14e493a8b5f0c96444431a863124fd1abe2a283a90522092c675828f0ada02fc32586af091638cc23a933c8d5f18d42b680bf085e11fc21e82711ef11a0637d85748a8b0ea46758291050e151478a868109164cf2340c3a905220a1c675854507b60a3c2b680bf0c9618e408f89190995158681b822c8a8b15b41028485090648643258f2b097618c494c855f200a1a9225fcc5507823de225ec49309950dbe7bc82d987820ee41a341c182ee07e208fcfbd16be2eda07bc023002e038a05fc3a9017e190c3188635097e18e431f81c101ee12f42a28deb18c2047c03c828e81ef131c075856f240e3ca416c8561162a147c1478ceb01ee37048ab802106671a0435242d9a40e0b6410183db1f16085c29f8543051e0a446758dc106660d0c010836f259e1a9218acf2b052107061d480bf0c86131425f863f022604640e08315097b12f47f58290897b131431f848308fe107c3498699081a3c8c883853f21a23a6c65a431596c6245c99e8483081a1a6499f41c18232044c36183a9017e131c32186350c7218fc2b786af0ac2039479483150c2a295425e8287051e0a441258dc104e21dc48ef8f87209a06c429c8817038241c218ac4c5090611fc85286930d320c52357c3a9017e0b6432183db1f16150c3578dc1051d3426279843296c70f6c2af8917267a478421685a104452a462a58555099129061208dbe929b0a3c03c93268383148c0e0894d019e35024cac9370a46265241acf69135120c626c84db145d1fbe2348f508d5f081468442db906a13544184223a3fe086a05fc0bf05b60eac35786450446122c7f587ef148214c434c834b1e4605e425a9107085a40d42cd91ae94830eac0fc81f702f2415c25a91071e1240d447ed0cf0d491fbe1ed855f23aa46da111c0bf0d860b6c35786450fde0eac075861511fa03949928db90a3e07e40fb816103120bac07582f9152243f410787070e123dcc3ae822307e629023f7c3ab0ada044c5b18e9b0fde4d1c34c86d5223607ba47ec3ab02ee23f48c846af85b602fc357864b0c2e4d2c6f583ab03f207dc0bc916320ae370c8678f418d4a0d0c1484a3d9f7a0a3a357c2db075602fc075864b0d5e3d0428f8699147a46447948b149e832cf41d581f703f20a3c148824d0686189c35285ad264240da357cb3d241a0eac2b681190fde07e42988699088e0d2c7b285cf0c4d0b6e05f86af09160b6c32283a9239e0be47a04feb9e2a4cf480e84b49e83151401380151fd601e481f811f096a3184216817f1e813fae14687951fd5473e245856d023a04645b184c91d361cc47f58fbd23be2eda7f5cf77051a415c49acf1509690b6e05f86af091624d41d4864b0c2e1894311803b050e0a3c14880791fd6092c78a8dbf206a13246e1854b207e415c16d83db24be32ba6dfc40f0bf22edc93a85b495bb149c49c49358d5e122c2b684c907520a1c14782910bf2092c9a446af817e0ea430a86c301d61abc175864505f224d490393251b720dcc56e895d239e089a6dccdb91b7d24d61d4856d022604645b1932b0752185449a9324a657039481d83db1232237c7bb84c906263ef249ac3a90c2a24d428f837315ba0fcc3ad88010d7619c43528663233d2b769828527130924d656e9169126a1a6499549359d76357476f8463092e2632357c0bf075218540758287051e0a44325824b049a185c906903b0c4e3ca499c86af1da23a9c6ad8eb908d224d44ac81d923911abe0758dbf0a3e257411391390e2619c43fb86a50cc61aba6dfcdbf09aa47244ac53398ada4d247b24a3d947a40ea995d28d267d4c4681a821ea33f4c448cf4add89b613647188adca64f0a3c325920d1f914c9676a8d5b1b463ae47688ed3005e127423485db22663ea45ab4b158aea1ea43d58f730e122c52713c4e91c4d488e17683f2a2d343f48b485750f561c248fc84bca2d345a426a91ed130945a67188986a1fb252426a89469fc70bcc1778a089523136c26c8a91264a2b72748d1f90e1e1ffc7f74dbfa392256a6dcc4db09b247245324d539e2a0d2a5a9c5f923e52c56113933894ab03947948d9b1d223a546a9846316a51fbe2b68b6326591e5678a933c8c2b3f4c21386cf0ba20d2a271d3350c9512f698e898686e7136426d8aee84cf4c9c21440bf84ce0c0c32282f9017e40d423f8483081a147c1d485370a5e1a4c34c84bd06e60c5625e9057220e3cac217834b051a166c0bf80e900f23f2418a8db9004d0dce81a82eb01d60f6c1b9821d01764cfc08c8e3123920b4452a867b14c112f6125805306950dce189834704e60df403b8dbe86d31fbc1b440bf84ce0be4322830305d610c420784bd098601ec21d843907520dcc28f853708ea1a4c34c84e31f7a3ddc146823f049a02fc82b84b50ade02fc2b0905701d6472458a93411c62290482a84eb0b6a1ab430a83c321f902fe99f80bf022642dc1f4934289c71a64349851f07520bac1898dbf048209cc8a983470696175c85b83b907b605842da837b259e06242718e310aea1ea43d587950e1213fc1078a2a9b7f0de41be83e51fc5)) (q (ReplayFast.packedGroup 6 0x1a1465a84eb00550cfe48c803a866b142437d403b817a0c1401d41718ad242d201dc0bd029a040c084810f029e00ec207891f02e20f6c06b80db267e48f4336902d0c9612146da920d167a3304313844700561ab4274815f051e4c9c1b8930882e302f40a68103029e00ec48f864b0dfa039c3118625095a1214520828e807702f40a784cd02060424087810d01d62a44361891f02e2120c32586171b6a00ec2cf848b0992151c2b48291051e185c12083350d4a17dc81c8795087a481219ac241066a0d0c19f83d507d20dc41358e010f2a210c21e91c88b3f40d459e8d41195e47fc2cf85ad0c4d350637e80e699832cf48ff922096a7103c1208b52993f35cc2308d86986f0d1c4cacf09068925364a68df91bfe0b0c6fe494d9e7e3d2479e491f817a247c08481030c963a6c14782910496253420785f9247a00ac34c869309d64cfc8f98c9e929b15bc05e81710c9633ac0a784bf08fe14e42b48f650992122c3134171875625340b886430c720a3c4ca829096c74a3c107494d82e2190c318863f017a147c5b180eb021a040c1d3828f19d60a446e0824b06261a64349853718aa10b40a780c301ce3f0c29f8661203e15d44a687a90f560ee47b987091df608440c48f6710c92d8e0b889198c86247a0b8c0bd060a05c23b8d2331fdd05c605e817109164b4c8b9864b0ee2043c48c8995875607e40fb8343206e1a924a6c5750f561c241a48161239208344324771899a32ac9638770923f053405e443d887a242240bc5f50d1505c61d580bd1d364b4c67591730c96189c125920d0b5a12440b880810d621dc40878103005602fc61b8bb68ee3052465584bf090a2eda358c5370a62111a0b8c64b19d6189c2d68e9b099a3d9408781090206151c4a6802b247a05c40cd815e887b148448f411fa506084205fc1711c4d02f62b780bf023e26543218645099a444c3b880bd09163f0c655843b88ea14e205ec0bf132a190c40a811f0ade191426687710d261a64868869f081e444c40b83db043a32bc94686b102e610f429c843b08ea038c05e90b7227e16d240bc0bf132a047c36182eb0a3e03940918e310aea3ecc40b4771817e26543219113099a191408f869f0a6e14c45db8b630ee23f0a5b1c11f0a6e265432180bf0d3e2d8c36191130c8a147c30a8f8f01ca048c8b4932496c70be44ca4b158c522b724cac9950c52047c56ec51f0d01295607991c8932b047c48cc64b0a3e185c902485f80fa413a40bcfef130d1fc65db84cc887b103c655844521250a1e2a58555099d070e2b48514823f1b0c3f886430c7218fc14383a903f205dc0bc81f7017e0d3408f883703863f844c4843d091612c4675842c887b4c3c74c41c3881e433c94c86a4823f0a1c1d481f9023e1fc432186310c72120c90c8485087210f461b81c3083e3d0474d86848fe302fc266840f050e0ea40fc817703ee047c3f890cf0d4a19ac3368343102e15a43b5825901ca048c41b4817976e0a323f8c1f7099a01fc2078815222607e40bb817102f249dc242843903861fc432288171e5610bc072854d0b42454c91248178916107c25b80df004a02f485b85b50d0a49ca3f8c64b0b9a10bc74d8795a3e62e4493946fb80fe111a00dc01b0026037a357c5f90b690dbe38387091ee61eac113812d0aed0a1e1d480bf0d860dbc31f86390c860d3414383731aba3b3c76e8e9708de4cdc4c24287890a30dc20f8e9b050d0dbe1d480bf099a444c1b786fb0d5e0dcc1a681230c8a03942458cab09622edc3b8cf1505191abe6ae8ecf1dba11bc35746fb86de02fc266840f2226047c36183a9089249dc24284390d5e4d1437d8421083e1dc41758645220e037c01280bd216e16d433586a50ce2468a3b8c64b069a185c4ae894b0d6a1fd43fe92331ee6200436e8f67044e1aec108820f09ee018c05b885e8df73cac07281231296265414882eb23d91abe8728d5d1bae3b3c76e86050f8a1f243c686e709ba3c6424a8e9286df02fc26683a90df60dbc2458cab176e1abc1b9834d051a19143ca46afa1ca35746eb8ecf1dc23b74741846f05920a3c17c896486df0ea405f84cd07b61b0c37d86150d5e48342fc84430bea192c75482eb06dd1bee88983db043a32bc0258203099a103c93b8485087210f43f886fb18c23a6c11146fb885e15342ce86a5068e0c4c34546afa22608742668919045215866558446897f12b4785437395ba263a1a6c34d2652350c09a8dd486df4d141b785210a4e27da1b7c98f06e63f02199c59b088d0a1e199828e823f15b405f811f0c7e133c3b58491050e1a7c1b74287817e047c143863f0ada133c248876b099a0ea4313866d0b9e1a9416c90cf04550a1e31f856d099e12443b58287263e12141b7c6990c4e173c1b742878c7e15b426784910ed61a7c31385cd0909047e2b680bf0ade0ea414386430ed6133c2a78561097e1a4c34c90d11f7e15b42678493099a44d408f8e9b051a3ddc1268259245e14e225fc0bf0ada0a1c321876b0752158430a929d0d5e3efc331856d099e124c2a084cd05d612fc072919f26491abe2b684cd0d4a433c11645618ada133c248854f226a49dc35784850d261a648688561047e3302357cf2b0ac219ac33685b5003210ba2b0c56d06dd12fe1ed811f051a3ddc1a19292850f0ea42b680bf0522092c25f82870d32) (ReplayFast.packedGroup 6 0x32345f28c7f18f607342de9046805b022c6a385d9005a323458f8be518fe326c22e85ef19262dfc37086e71ffe1f246db8f31190e1a3c64b4b7f839a1174047803117722c1c64b85bb1902320a016c5d90116351c01685ef1a6a2d046048d0d08ba03bc0e6872d1f061b9c3e0825d811e3cc40188d3f160e2f5a016c08b1a8e17ec016835916222ffc5f9845d220a097253fc44901162cdc22782839e2a2ca2016c5d921da3e0c3e0802d0116340c6838fed165a11c428a8cfe805b17648768f830f821cb4373872b0e96166c045825d005a0a0c59b845516610a0e04581cd08ba0e34678831d175900b60458605166e07341c6808f063a00b4129425d96222ffc601845d1fd9022e13b8283011630e412e8b7f14fe34c42fa8d73171b2e3467184611a2534c653f8d3119fe11ac67d4d3188b22fe622a8d129757332c22c8cc694ff11248858f151a8229fc2278bef18f6330c0778f830f821a3c5d0ccc10bfd29fe6a08a7e96ff097461c808b08920a0c13b8b7f1a823c545d08a7f998e31fc5f98cd914fe03ba5d0c44f18492dfe13b828304ba022c22482810a96154403a8b7f0a2e44b41e883c705c2152c2a88517079a0ddc6198c19183e312c5ee8c1318820d6c27b82c315092e3e619846b185d2dfe12e8c3901160a0c13b8c2f183e312c5ee8c1308c217740778c251f06420c3e090f7188929fe7c185bd226109760458449050609dc1e383cd00e229fc867837904ba14246fc912d050d09765bf808b089229fc867840f18720a0c14082770d5a1aac11f86a50ba616d42ec85f104ba2e362328c2484bb321c6568ccb1a5a34a4671835b058616f43e5825c96ff375c53fc08b1872112478a8c25089e30aa2f4c5e9089e116467145e999fe119466c45158d26343a045c08b0bd2145468145e9811636d413b86d1191914560458db51f060a0c6668277191a0a04658851517fe1aac2f48ba1058201945fc825b012617641a88dc31a6917a613b82810506022c658840f1b6a3e0c6668c8d0d5a15541e9854b0a8608fc2628d310bce0b0c12e85e906b6401469a45e98b9e192a28ac0690f460d647828d0304b63574698408b9b6a3ffc7c18283050209dc1e383cd171a18143e18fb701160ddc5d585e121be29fc28a80691c7e3c145c78cd1199636dc2628cc68a2b1aac2a5855117d62dfc2f48c091b722fcc28a806d0d163c142f78c029b731ab42aa83d30a96150c11f840f0bea40146b985cf0ba62fbc6008c07082e2fda2f4cbfb06b617a46df4a7fa1be178453f8beb16fe36e4604835b214236fe12e8bf3058613146014db9a216408c5f94a7f8bc238fc8408cd52216408c663408b84ee18143e18fb7011617642f08a7f1a81022e13b8281050636d45c68f830d56022c5d590df21da0d446dc8dbf1bfb17d46e1c5110d1536fe7ff8f831e0a43b41a886ab1b7e1a2c2f790231a0d36fe2778437185536e66da8f831e0a0a0c6dc8b8f19a213143688cc69b7336d47c18f051ffe024c5d78d3d098a408c6864bab84ee304a53fc277081e011c35686ab047e35cc2da8c7b0ba6093464b8bdb1b7e2ee2045c27705020a0c6da8b8d0c0a1f0c7db8f830d5a155435583d30a96150c11f8001011629fc20785f52216144486790051ae61a2c2e98351175631ec8438c969757437c12e82c31b722e4c8438baa9b734bcc6204a7f84ee200a045c2770116200e615806d1825022e13b82830116304c60f835b1895022e20783cd078e09dc1418379050236d45c68f830d5a0f44355823f01160b7c4018a7f21be0b0c5d385f11ae616d45c985cf1f5a2e8c24b8b9a94ff103c35686ab047e2e241628c930be235cc2da8c7b0b9e3eb464784971905200e12e8a7f171202c4641812d12c5022e13b8db51f06022c12e8c12811709dc609827705020a0c6da8b8d05860f341e383791bf21544045847720de131421a8d2919da42bc5e9408b84ee0a0c15e83cd078e0de46fc840f008e1ab4355823f0d4a174c2da840f0886200c0568f4501152e367c183c7079a31d464e85e101de2fa430287c31f6e36e41bc8cbf06b6024c8508065194a2e346e18df988f214240f388029b8732b46e18ca11baf175428d4dc38002011c8579087177632ec1a18dbf83be410a6dcc6050f863edc7ff86ad0aaa0f4c2a58543047e408c652840f0bea40146b985cf0ba632846548cb3082e32ea6dac7c10c0a30e26b9c6ad0d5608fc20685d50b69105e2e08497082d357616084c51741350e8478f311a7135062ef85e118fd33c66818ce708a22cda660c5bd0b7633c2653c06d04bd321603282c104bd3186361918a962b0f6410b4a41865e1dba12fc5e104bd1c8e2ba872307e1247e2ad906a923302b499d47478e8e4282455c0db0969210e01790d8908300cc04645ed8bda40821fdc3d705b20fea3cac3e1194d1c960c691c68dfb1eac38487f704221ad406192ac8dab083c8538f668c770c2c9624623870a0fba2b0c5610999184e1ce8e248b5b00cc642459f84063182275c39d0c250e9e1d386d4879700f41e544c9822a473214dc63b0535131e0368724887b029c8fa43719156148c420433f95be149c4f4403b875200ea05ec10d029900ee01d86431d360a3c675829104960cfc6e084c7098a02f408181090c522c54241837108261a0421e86870a250dc618986312532))) (q (q (ReplayFast.packedGroup 6 0xc4046406d9872181461c805f220a35cc2f785f121be2e5c6868cfb210204d45f98f1f00ee017c421808d16c200c405d9095178900160028c38809b074c5e7402d838a410a002cc1f000a022c147806d005a2c7c59485e10b7a0a0c0008065161617fc2f087c31f6e022c598808b24263fe45848495009a0b7609f903a8507022c71e8b2d0bc21aac14187c11f06024c8768b4106a237f2141c5bd0bc217fa016c02d00a31174302845d00c24412016c06d183e001411f802d18f6017c02887f9049711bc66f405199b21aac67a835b0a2217d486785b70d1611241a88260805b11a44088005183e00b412584690b7a014437387c90c063ff42c88c97086229045dc4051800a307c016824b08d2014420d8283192e2f6c5dc428388d216f4355805f04c208241a881d305ba2f14285881680a316f401a8469000a307c016824b047e01440ac843100be0a0c130820906a207140c1824d18561ab42aa83d30a96150c207923b200a1424696443182b20144356855507a6152c2a1823f18fe325c64d840f17be433c8028c870a6e09340c1424b88d216f41e383cd0ce217741bc86030f861f047db8f83205231fc64b807f17be2f6c6438bb90a1205640f181be805b11a42de80350d5a1aac2e984310bba180c3e187c10f923edc7c186e7083240a424a866f04960d0c3138bb9191e074c016808f01222d5402d812120762e22218c5d308d216f435685550d560f4c2a58543047e10c420785b5200a176430187c90dce106c1a1866e886311a42de803518fe34347fe87c90dce0a0c3478cfe8837326c5eb805f03a608221adc6ad0aaa0f4c2a5854319ea3364207900480db0d6c03684310116120c78a42dd83b2074c5e5406d86b601b422e80610baa307c35582dd0836325c33783430c0e2ee220dcd730bb2411479842dd80da0d6c6b9808b051e001428a85ef0d1e0efc1e682dd08ba35cc2ec85d500aa05640f1842f0dc6347468f841b0b762e6c03b84c68dc7117436887c11e6234ec62c8c9116ee12b469c451586b601b422e80611ae6176460f85150dc6307469f46e38baa1aac337834317ae181e01881d320fa181228ac45d217d01b61ad808b183e2c7c03685150c0e3c54224868f0ff22d02303cd7301162cfc2dd8f1500da11243df8b3116820f142f78b3a8a2b022c3038b3286b71754206808b051e307c356855507a6152c2a1823f0a2a2c7c596900516820d6c37187a316661a946b985d9011619145d68b0716720c74587907703ae3cdc3e346e38a96175411f840d0a861ab42aa83d3200a1e8c35345159ae614543718c7f1a0a017c90684ad19f62d8423781311e591b8e28a8c1f01160a3c2ea840d0d5a15541e9854b0a8608fc80287a30dc6191435346e3991e3bbc693805f08e21fe228acc1f000a145437187a388ea3c5216ec2dd17591b8e6b985f10a96175411f840d0a861ab42aa83d3200a01fc2dc85d90f461b8c60947a38b7235cc2ec8c9b1a7a34b402f847103b2423c12f87c905921b9c5d784b9001202445eb87b916f514562dc8c1f1ae617640028c7f0dc634342f78d070f461f043e48f830dce31445cb80770a2a33fc23881d9097200240488bc516c21ee609080bb19291e8e6b985d920ed1b8e3e59028850711c4645425d805e04c4046400581161aac1e383cd06ee00145928c77199a2fac02f85e104ba335414186e3198644cc3e487a30dce331c10485f5039e1a2c2838cca8f47178402f87c10f923e0c7ff86e7214210dc0c882088dc7022c5928ccd0506017c356855507a6152c2a1823f081a17548028cc7220a022c5928ccd05061d2c3718cd28e97178479846e38a9608fc20685430d5a15541e985d5200a331c5838bbd006230143478cca850711a422e8cc3198e17d46b9425d811600145928c7700be2fac66690810e5a3e0c37387c104ba11242348f151985097662e8cd3160e2ef40188f0c805b00bc2dc9208800b0014016825d191a2ffc02f9029039a1cb4373828319ce00d4047835988c6345a141cc8d039a2eb418e87b884bb0014016825d0c0a112423784691e2a337a12ec7c10f8e1f247c1874b0dce40a45f2805d06ba07341c68209063a2eb463d406999fe338c69485f11ae500b60458b37163e2c448408f830f8201a42f0808b0ff217fc22485bd050500161e683c706ee022c3558005005a2cdc58f8b111682178407785f51f0635cc34587c11652141c7f98b32805b103c35685550d560f4c2a58543047e00b46468be5193601740e685f5200a35cc34585d318f6141c64b8209190e0d64371402d80be00b42ec85f51a6a302407781cd0e5a3e0c37387c1041233d412e872b88923c52104c4691e4100b602f840f0d5a1aac11f8d730b6a16dc2e9802d0e56082434585070f4508261048c088f47178402f82090c062fbc6038bfb06b21f0a395c02d0d562ffc69a8ce71a6607343458035011e141c3718d2506b33edc5ef402d8d5600b469a8ce70d16119c2838d24805b1aac238846919ea338c283868a800b0f341e38377011600b46b9800519e20d6422e846919b10d660458a7f165900166a38359000a2cdc58f8ded165100161ac800516fd0d663558bff18122fcc5f78d410d1613bc21b908b16e900161ac81cd000a1e8c0778d02800b1aac395872d069e1b9c002808f09de00d43458cf496ff) (ReplayFast.packedGroup 6 0x1f1c3404b978c2e18a45c9c6b522ba1fd25c4c0c302952dfe157821096f70f647d143f987b20fe25bccf2516b9242e1cf91aa90a32144291890a8ae7364c2b94b738f0a1eb25aac68f0a5e06ec1be4b4187ca068477d4b3b973e1aca58fc30722952c462af80db043d2c2e1c78db291fb0f5c47e4a7f8abe4682520c0ad03dd27be75b8d5708ba3af2489c4511abd24267cc820e91fb0c4c1c78348902f0f848c44481890220463e989088ff313642bb47e78ab63fda3dcc3e11fbd1e8e29e821a8f230f9c7bc4413882612748b7855d20ca21ea2bdc5650ab1104e207840d0f2215ec2098b791852112c3dc457b881e30ac2278c3888271e8c20884130fa615ec2be85588fa7103c2f647a38f22103c76687d3089a1ee477247918f46103c2068c251d823adc61184530f223aea24ec49d081a1f9c75c449d893a1f9c3fc844f1da11fe62078ec30fcf1274207840d0fce3adc22a8ebc8fcf112c2308ec68fa7103c2068ec108963b323e5d091041d1db611d823d0e791bf61eb8c60893b1274493876d0dfa1ee66168c2f0f223b6a37ecf17121112763b68577093a244c20686fc893b1ee43e587ab0e121fdc108849d0d691f2e3b689090af21f1e28f8f168903103c20680b309011ee63b687a3881a3ae23b6c9091e2e1db429989268f2315f42bd8f928f1f103c208856d0f1d1db678b851f0eda1ba4800478f821a132a3b6cf170a3e4004206876c8edf0f5c1ff476d8e121fdc10886b50186185c25a89128dd31c243fb925904211b8e7d386b4804343ec01046af80864092303cf1b08c23eaa2fec05b025611bc04645fb80ba00cc0e6808e8bdf0f648be45838ace160a2f6c5ed1dba3b3c22a8ec48bdb17b476884591d8517b623584531d8d174e02090ee8b9f36dc5f54591897e192a1adc5e1026a0d6a2c5c5550a96402a20bc4171f6e1f0c847450b80be097a269c2c30d910d668438fa91fe5093e2de8bdb0ede3edc2c885fc8497019c874408b80c243a2036c0610062074c04740518a961554269404d8cfa182480b87e6805b1f2c86f400581160014016858b0bf235cc026805106b22cda028c46908c22cc2026cb290496339a016c58b009a00b4036800504e608fc28885cf049e142c028451580ba0734104450b824215542a18ca9025e04a42588b6520762e6a028c23f000a144412785d301020144026802d00da09d4045850b1a2e33245fb8f1f20e9142e68b8d1f0bda2f243028fa917b510c678f809080a33094026c051000a08fc285402d80da0144002827504e608fc01685d30a22331c6818ca5026a18143e486e720ea02445f981c503a63f3c5e2402d80da001413a8273011608fc218802d0b1617e42888d730b6e093c02685ef0c021f0c3e48fb70dce14546618ca117de04d483a45ef9962339c5ff8135006a125c02e901a809b14442db80810bda17bc20a804d199a330c88f8bbc809b17ec09a804d09ba181c24b86e72132339a026c7910f1e1ba43e48091211e01322fdcca1197e32ec2fd8bba8c0f1374048849703a62f022fdc653148117d631089ee8bdb103c0ac802b0bda17be24288fc8bdb152c1e3850903c6413c0898f788b1701446154515806a1a42016c051000a08fc016850b8baa1444615402d8a1610c4036800504ea09cc28a85cf049e09346678ce9196634e46a181350f861f247db86e717b641d40488bd1005a300228ac50b086201b402880050d5a08fc2888d0b19b23cc401a87c31f6e3fe424a86271a09144635686ab081e1aba285c051000a1ab4355823f1a0634bc20785f90a2110c60368051000a09d413986ad0d5608fc2ec8d730862142c6818d2f081e14462e785b48a170014139827500a201b42ec8d73047e10c428586ad0d5617742ed8511026a14542e785b5081e341c31f8d0e8a2b333c7778d390c0a1f0c3e48fb70dce2f7c83a8d27082a3002288c051000a09cc356855507a6152c2a1823f194a32fc659840f0b9e4012218c4310a17330c6738ca119b2177409a8cf50c0a1f24373907517de144414144318b1600d424b84190eda3edc3c687c30c0a32c420dc13509b901460458051162d1056285828280a3014461c433986861e9a141c6ab0bee0dd4345400598260014036c08b162d01a6598846b1665001661c806d000a117402f9006800b01b47c187c11872001419c8283082a10c4689806908de3fb2141c283083510c623887d2867301b47c187c10e5a1b9c61c85e1000a09fc34e84310bfe017c2dc85bb067232ec6858d3908de210c23a879d16ed10c6002869d00da3e0c3e08c39083717845d0406d80be30e4002827f00da11bc234845d0752106c5d68ca08837437c7828d1d19f613145cd43398b76347a036c005050630e403683390836017c002827f187201b460c87c11e0a437c6768b93098a1b4466c441b987201b419c87c31f6e3304855433999823ff2141c6ab0672174c337406d800a09fc60c805f187217840028f0500da347409a828306720cdc69d8bd30b7600c41adc60121aa2caa141c05f1e0a437c5d385d5081a178487686ad0aaa0f4c2a58543047e0d6c69e90051a0e3c7c421809116e61e9c69b8c910f823ffc2f68191180601dc141435b80be3c1486f8ba71ae619c484085fb180601ec1418b731e3e210a141c05f0f4e02ec69b8fdd192205643e48bd30dce)) (q (ReplayFast.packedGroup 6 0x313c3a18645060a22dc0168c39171e07843bb84b711da10a442048ed809221023bbc3bf0a86010c10d905683c307843bb48b7989e30e43a18b8f0c8600146078c1318822e0c432c5bf04bd21066198c1317664484612477797ba304c60f909718791d0e01688ec8d930e141f841e1808a077c0f0469b99960cb469545dd8bba307a34acd0b065a331a2f6c3891e2117761968c448ba7001464e8c57065a32ea20bc005082e316c637832f1769105e806832d06622ef21b3c0050bba315c5ac82b119650b7e0028c7106562f5a14bc005052107860388305016906e602f8840805b313c61c802d0d36169a016c417189e0b7c0f08c390ba6304c02f8383000a00b47fe87c30f821f247e88f830dce1b2434a8c71160a00cc124808f06164b5c3a18367039e1a7c696402d98720b7c0f08c13116e0a5c0dc8c3905be304c2f082391fa200b47eb429783c2241a0dcc6750ba500b6627802d05be06e40f08c39082e304c2f080050c061f043e48f830dce1b2431582971a3a31b45818033049217f43a045d3882e30e40f08c4f005a0b7c0dc80050ba631b464985bf00be09822e9c4171872078462780050eee017c2f685d30d2a31c23bbc2df182517b62ed800500be43b47c187c118ba174c34d8c6e8ba716fc1304417962e00b420b425f8592019412f4417850a30620f0cc4f005a0784658869f1a2e34942368285166d0786627802d03c21a7c142806883c3078465441b98c8632c465481b903c311ac20b41b98c8632a4658800518ae16fc63a85e10c52152c1e3869b0d2a180c65d8cbf0f861f047e88f83079642045dd8be902b207842e98071073e131c0dc8ca5098a3de22e9c7c90dce1f047c187c31fa232c40028c570b7e31d457f8b2100661b242fe907f0491169e00285bf0b7631ba034c06908de11c468942df805a313c16f864318310b7e627802d04f20b7a2c5cf850eb90b7e5488cb71962176c65482df0482144413e8b210b1632842e6864a8b17001462b85bf0082391424b8cb30b9632ec2d384178d3e32b216fc279196232a4237827d164100b620b802d0f3a07960028c0f05562d32016c5d304fa00b462785d30eee0bac1e883c703ca0af417082df098a0ab46978d05191e16fc65341e5989e174c3bb802d03ca21945b785bf055a2e8c6428c8e83cb162c20b85d3009215542a584cb03ca17722c5c58b0ba500b662785d30d3e17b43bb8b6f04fa00b4641846b0d3e321a016c7770b7e21940168b9b08d61a7c5ce402d8bc200b2432c2eb0fa507962a583c7027a07923bbc0051cd231a43bb846b17fd1dde2a88555000a152c2a18c690eee44ec63585b905d609f46298c85170a1f4e262864a8eef0014734845518d616e463c87c104fa1b4462945d3882e313c2e980050eee1e7431f87d31cd22c6c6318b5118b231b23e9c2ab16da2d94584871f16c11dde17580050fa62d4c09a877718d634bc58c8d048eef2d4c09a85dd009e00141568c6918c601843bb45d3882e00142e98b5310ca31a45b7c2ad1a5d2d4e0028b1b055a2ce2432c4170ba630f417587d3026a11bc3e986050f8a1e3431084dc8fa71f4c68c45dd800a17745f58c6a8bbb0ab41558b6e8ba70bac00286ad0d5617343138b530515105e61c8417189e001435685d31cd2337c020863f1a3a176c2ee8865092a189c2e58d1f06b21a7c689458b80ea162a2e9c417184a174c47fc005181d174e62784610b7a18fc62090dd0ba61f0a0f2c0b503ca40fa20bc417000a317c1568ce88bbb1a7c5c6441785d6313c0028bf31806175c2ee87d311fe001423082ad082e31ba5ffc69f18cd23fe00288fe8bbb0b6c2a185550962001435686ab0bb216d42ee88ff855a31a22eec2410bba17845ff8c83092e23fa601c69b189d2ffe2308b8d0d2e34825f9cd191a5e118434d82db1a5e001435686ab0bae34e45f985d90bc216d41208c8e97e70014635804106b21a7c6934beb855e2d422e9cfb70ba51ebe84587ae96f31744288433b8b7e0cea476c005051122de3e18ffc82b7056c7ca83b904350dbe108870906de490243dc38b16f121de25b88b71f8920467ba8f8081b30b6c06980d88f8f0b6c06b9084893b03440be4413a68a2baa208c3931c6d10361788fc085b7104c16d87c710210b6e16d887b0aea1eac3fb849d10ee104420686b51fde185c99e88ec85b70b6c718857505d63e843d54be585e638c25efc3630f552f6e4c883f097a70e2c1f8470387ce1c0a5e7d1c91c620b143404bc98ad61e4256ec0eb15b9249e1ee892697430e3c7f44add9d0e39e2408c51f1021249e1c78efa92071b0c35343b783fa0eda44ec10f05c521ee16d88518d860c0c327439987b20e62326c6c30c99207636186468fa7001473482ad19511e3e7d28fee8bdf1b042c242db85b6104e209892689031b0c2f7440f82162d7a16dc87b05b61e3c40e86291742103c4818add0fa5103e5d08629081e135444e86bd0d02202c28f8719044e3d9c075818924aa12044284ba18c522e8216dc81d0c522e8416d4bc187b20f845dcc30320550b6e16d84d909b6240a5d7cf0f16b92c2e1eb8b0a974f19c496c481d903a21ee314870490cb16f40208e44903b10442068b9709624cf440e849d0c52103c3c78fe110ca03ac7b8479182161e4240ec629103a136c24e8ba110f5207624e881c9743) (q (ReplayFast.packedGroup 6 0x1ac640426b878e152c0398069189e00b461c801500ae15541e984cb04d604f4117426b8116313c31f836683df015c2aa854b03de18fc265826b06cd07be02b800503de09ac1418b5918ae329401c85bf20b61f0c7e882490d32174a141c1ef0c0a1f0c47f8fd104d60efc2a182ab16b63fd45a38045043a03a2135c0431c8507be620860518561f047ff90b11705022e13d802d04d6093c6278c39002a015c34c841703de105404541ef800a0f341df834503de2f744e98b17038e2eca045c0050116331c6318d0b1a1a2f144768c5c8117169c002905b0f861f047e88fff01162c6c5928ff5161d09ae627802d002a00141df83cd04f609ac34c834684d7313c0168c39002a01a4135869900ae00146158c0f184a177463e426b80ae0f1c1e68053085a166c1358fe7003a05647e4869306f509ae00281c51856303c3778b16849f313c0168c39002a015c0f0cc2b08aa30ba034c639189e00b461c80151522015e1e383cd0bf22edc19a850706f63ef431c805680cf012421440578d320f345db8507078e17e419a837b1f7a0204120851100ae173400283d1078e0be414882e5021e430c20b8bb3185e31146128461049d015e00283d1078e175c35882f905220b94024810f0169005600a81e1048200b402b85110ba21a94016801503c2090402b85110ba200141e683bf068e2edc034854b0aa219c486780670d0e3ef45be8a4b174a44e43fa80eb1fde4a6c5584067848214442e885dd11fd015e16d8287002a01a40f08241187200b400286ad0aaa1aac2a585430aa209ac89d85df05060a5c18e82df0bee16d43d285b7082e416c02987c11ffe36dc02b843717c22c6c02c8067206e0dd40ac81df170a45347e342df8d564bc4352429783c20a1c13585510aaa00142a5854322760a0c016801500d20efc1e682970ce2144c55a89950d490a5e16d81e1050e09ac2a88555000a152c2a1913b050630e403482410d5a1aac63885f70b6a16dc2194283800a13bc27984f518e20a0c5f0426b85b600b461c81e1002a01a412080050d5a1aac1df854b079a15442df82970ba23c242da83450bb217dc30185130f863f4416f8ab5049209ac01e8aa10cf62f5a16fc2db187216fc01681e100d21aac3568241002a0a5c2e885b51e1217dc14382df1a12331c1958bc485bf0b7c66a429785b600b40f0801504821ab435582970b9a16d42fb86a4852f00b461c85bf03c20a1c0348297199e341469c85df20b60cb43e187c11fa23ffc35282491b6e0004600843709de0a0a14bc005079a0efc0168347187216fc0f08287002a01a414b8695082e177c82d80530f821f247ff86e7056236dc60f82db04820cb42d68b77180e2cfc03e815903be00ac24e80b4852f00141e683bf005a0d1c352867100d2313c15686c31c522a9a143c01500d2078461c802d000a15542a585430aa2319c66585bf050e33fc82d87c31fa23fd45e58f091a563bfc019803916662d9c13d879d195a0ab46934287800a319c0168ccb1602005403481e104820efc1e68511176e17342e88d27068e1a6c35286870ce2433c5508bfb06aa40c435d401580d207841208c39005a005467182970a2205440028c67008216fc7db8fd117ce0924143869a852f001463385bf0d5633fc63e905b063a1a6c3e18fb717ce19bc143c5cb0c42349a00ac06903c230e40168c4f002a23fc6128287198e177c2df877520b642bc59287c30f822ef40138fff0b9d0a1e2df8faf050e12c43ba8d0b052e01042df86ab1f6e3f445f38249063a19bc2e586211a0912c62df86ab165a2cfc63e905b063a1f0c7db8be70cde172c3108b38850f0a1c61542978f8648543468d0c850f1b647d785bf0d56177c63e905b063a1f0c3e08fff1b6e0a1c5ea866f04f6172c420428797ba009e0ac81df008a154a00ac8ff03c201a461c802d189e0a5c12085110bd218143e187c91fa21b9c7fa827b048214440408bb70bf200142aa85430c8a190c2eb84b1050e0be41828fc9002a2ca43bb81d90bf617d40d48bee802b0f1c1e6855123de2c7400a80270ee62eca2f4c5b7198601043228643199e332466884970bb6391214bc069187200b462785e9052e327466188b70e860aac5ad48b7993a18fc1568cce8e87334414385db1bc917a60168005052230e40f082410a2216dc0348c25008238ec03481e1048214442f48c25176e313c18e8c450db2172c2a585510d1a145c3a18841008a410a420cbd1055a2eea3a1c5510a96145c0ef8bb28bd33ebc612406998722e340168c3903c2001412085e918ce1d0c28885cd1a4e22dc034474397f233fa2f4c45908d633ec23585e90cc62edc3a18d1d0d4a1a1c31c8fbc8e8701a431482410a22173413d864a8bd309042f48ccb1756334c23285110ba2330a2f4c2410e86116423584650bd2210468f87770a2233ea3bbc5d10b9633a22f4c46b08b209043bb82db0d5a1aac2f48d0b1a0e174480f48418e86116400285db108217a46858c631e122f1483b88ed9faa3fd2420c74308d609043bbc5111a3e17445c647438eee1d0c120800518ce34ac42085e90a22172c69388b7855a09ec656484185b6001463385bf04821ab435585d11e1216d45e585d91be51dde120847108ba11a46958cff16f2338a3a1c24116662cfc22c8465165a2de459441e1805a001414685430aaa) (ReplayFast.packedGroup 6 0x168400c8243003e16cc01283511d36084c279866e85833aac7368ebd0db23852109c2410032007c11f80250a860efc6078c131872086c80985bf0bc2077c24a80b5089209847d6880308ee3092091c39f0042048400c8243003e091411f80251b52310c7588c451ce6037c09185110bfe3a7416083d50426386419582f311950b061208e8907ca0f8c46182c11bbd17fe0128019073e007c09080211b52037c62282411d1208fc7398eb11886090c122835105f217fc1f2896b1d363b9c1ea80b50bc2084c2248e1f1c3117fe1208e89047e39cc4618ddf00ca3b9c2df85e10fb217fa174c89101e622c2160c821058222ca091c20316050086174812102460884461802101860e7c999431f85de3dfa091c0c9019a030c09183b907ca218444c889e8247008411f88a50ada3e1c09183971cc60aac1818e8e8247032406680c3063e21cc09188e8863f0bcc1208245073e0de43388e2885d33efc4528245073e1ce2152c2f92435031e075863905d100861c180c30032090c0148245047e033406482a5063e00843f5886510ce0ac460783d5018e39a425a81311aa2048c0bf847b107a43247024867818600641218029048a30f41ea80c71da612d40988d61024605fc23d883d1c2e075c76f48658242006400f80b51d35215615882af1cc11fae60682b11875048e00c80290abe1faa063c87d10aa0f6c1ec88cd071623a2010c2a507060c7c0918241048a0ddc4328b090242006400f80b5070616bc2d485a1048216cc11f921b05f2190432286271dd6031c72f8dc90bc2008490984771cc9031e22480c70b7e18143e18fd104923bfc7fa831d0b42006401485b3030619bc70c486587063a6c06380cd0242006400f80b50892090400f8029047e3a047348ed10b7e17847228eb9098e11dc76141238706030c0908019003e08fc075812710ce185c09180b510ca39a2433c23f1da60ac4734431f82420c7c093823f1cd20ac41208019003e08fc94488658482112490d8ed30c823a0476888651da90c7e1f283e31186090400c801f047e37246e582b10556376c6e686411d3637646ea8ddd016a16fc37583c51ba211dc6e942a581920e0c120824512d62c1443082a5063e49bc82883dd10ce2044439431f81920904122896b10c208fc18f834503be0a3218fc241077249ea152cb0501920e0c120824512d608fc4368b09161e06240ef831f10c207f411f8f670e261cf496b82a1054a219c17c8e60863f0c8418f8e04961f21841c181210482091411f90511186219c07982951b920c7c1db4b09847e09041c1828c960b0e0c58280c30706071406380cd047e0d44720890f161235440988e6896130904122855f228608740ef83b906ed2c1606191910b4216cc33785af0482091411f8e7305623bb4313855f2286087476b83b902620ddc0ef8d6296070f741ec8f9c907b032441e46f786164b4203bc07700fe3f8209dc13b0dee15da580c569087238ca57fcf251ecd2ad6189839306912a4617691ec932b2014405880d0e121c643b28211044e04941f948ff8a4215e626d857891db13647e048b7831e148c8e34841821a44da3dfc3e7021608aa3d2d255099a0624314924487df0bb41f747959f0a1eaa3bbc62124091d0e27481ad0a2d1cc6011801d0a211be629185748d6303243dd91c08d371d641f94695875607ca349c90907e10d8e0b083628d1b3dcc7b3409d815202740154685a13a41ba2dbc5b70b7a146c73242098b7a017c80a82088cb702ec02582da8c673de42fac3b90439168e037813d218509ae2d18395062616942cd826a8bd3019478245dd8c1a189a2ecc05b0cb5175e30685f1011504ae76c8de1025635922e9c20f0df208422e7c6c10c9d12ce21080dd0965172e10886b50186185c5f645b59ee6200411386bd01d618a45f845ad811e435462e45a788ae42e216dc2db1ef5152e16d879484470b6c111451185b64cfa283c2db265913d616d90a289e70b6c98444b185b647fa0d8c2db0361127616d9280886f0b6c88d443385b649e2218c2db1ccd105616d904887a70b6c398425985b609621e7c2db19690f3616d8f4486eb0b6c91f436785b6438a16fc2db20a90a5e16d914c850f0b6c1e7428385b62e42137c2db243909ae16d826e849f0b6c31941ef85b61a120f2c2db23d1078616d91f2828b0b6c0a2408b85b616d2015c2db005501ce2f0805f0b7e00cc03990ed0116023c1c38e391ff9022e2df904a80e717842df910080d3017c84481b880af04ac808402d82b2078c284923b00fe413c1f28bbf005a0e547f44051826a10c2016c1e31b1d005600a8c4f0d2601a402b802d1872014400a8c4f000a0a246098699079a0f1c1bc8c1f188a0784617807b08de2c5c0a08df921862f7437f8bb280d300b461c8051002a313c34c85a70d26304c60f8b832232312a02bc051002a30e40168c4f00ae00146098c0f183e2e0c2df80650f7e01a202bc02d00a2001402b828c80d31a4c6254057805a0144002828900de020c075802d002a05048618005079a0efc1a282eb0a86303c60f821b17660cac509928b12e50146016800501160a440458069189e00b461c801500ae0f4c1e3807303de079c056826b03ca08bc02841ef8116093c627802d1872005402b81ef04d60a0a0f2c1e518310a0e0028c2b181e31046178bdd0b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a2421cee9168a3ba422a8ed8907b16fc3e08600904b24ec63c4821855636aa40ccde51dd117962ed8241026a11bc2f285050c023b2c02e87c91c6a1b9c32d80911c3607140ea8dbd0a123b8a2f4c28104ee3a7c745907b0bd23782195c5db08c244cc3e18fb70b7a0cac5f38001006a39d46b2828104ee3a7c3f48e8a902f386c01387c29027196c70d45f5845a08ac29e85f4837f005c00981be9007148c340426184c244ba0e5c75b0eba3dcc3848f670396083a20ac3e308290f461ca83d08967157c259441d87ae205a01fc03f08391fae02f88428c770e1c31d42e986060ba23a1c56b0e851cc600b873088630f745d0424b88aa092a143c3c3050d095e11c8256828b0bdc0a24415a2be10c21e8c3e3082909662b4825884470f6c1114375848a0dd2143c3d1050d0c6e18d86608fb315a494d45b78b6e0fc23a3c227058a1af2152c3a905491bc656e8e791bba0b0c6e546859f820fcc09391ac8bff10e434245cb87e61d7438482108b8f48b41988f6c84c31c243d586f8830b13dc35d40c79106171c46880290032061406392cb10b1031e12082450766098495483850e261eac46d80c712d6246c45285750a423d9c28f918d120909861f8823f04c21d722e3c2431245105e12d875c86c70e4466b434b9eda0fcc331875d06c60d2a121c8830b960e0c1f58243047e105c331834b02c2083c384875d0b8d105e20b8f6c8b970fac12183a907d6090c441823f07aa453c34945c7882e0fca2dbc75b1ee620041bc457f8d8215fa2d9c66307661a922d7c7cd0c5d154e1c283d48a870bb4714441785d606ee0dd83778766486a0ddc019005208fc01281830376486c06f83a902fa105c1bb8e05055636321bbc2f3102620940b488188377060c00c802906ee05f42a181bb1c39150e0c18377005200640be85a1048208fc2a1828b016206ec21689051c2a38342328e128a871a7c90d4417830600a400c817d037638220c1c18306ef0ea490d42c190aa365c1568d9a83070ddc90d8383073e00a400c8183082e20dc53f8b3d11a200640148183047e0b0220bc8d1047e236c5c5830b05e647c43ad8c151cc20a9c3a643d5a2ca0fc21bcc2271b621af21bbc5a10b6619ba0ddc8590376234215fc8010e9a0afc35e43718d860c021a0c1691c120ab4702432b88c23912174c3af24350a9612182a505b31b14180424391e245b42d785a1003200a42d9823f048623443378183054a29fc31382c185b20b0473783311dd90b6670b82c18c42243a152c2c1106d090e152824311a106ee0b48882803f090400f8029048a06ec8d481be858341942d0801922da00a40c185b30cde048400f80b50d8208fc48282c101123bdc42342c1847e41a446842a5a2da2162130c7090fee4aa4915425b8e121fdc2e54243a596220a109c39f0d49048e7c88bd2818f06a486040938e7a3bf2010c1210482006400f8245047e00941a88021073e024c33181230426096c1bb80c70a220d2c06f81df1b2e366405a84490b8e369c30282610f8600046f740c784820e7c122825b06ee084c09180830042031c8ef896b04860a9445882ef026e1bd43b0921b06060fcc46542a5873e084c12d80210246020c7df80c68487007c01480eb2031031e120824311220a9416080c71112089a160c24104860bac8ad42a59122091445882e9052a0bbc09b88c50de1096e10981230106024c331839f004208fc1ee83e507c60b64465889105d222c417988891e25084e0918093073e00840908019005208fc18e82130166096c15282c10772060c1a042c1848209143438378854b048411f8021073e024c12d81230426198c0598019063a00a40c180250032038c24580df0abe080c120801f005216cc122841706820ee41bb81bb0ada498a12dcd97065a3672109c121003e0e7c12082450246006405a896b01260a9411f81211186084c45e80f31149084e6e7832d1b91048e1cf8e9a81270e7c120823f051a024c010839f024604842d485a10482006400f85b3004a02d412d821303e6430478484470582037c0bb866e858336646ce8da51b4236446d38d9f08ca1ec2109c0930242006400f80b5038a0d44010839f04260f941f183b90b52091411f81df03520d1422382c1068236746c68da11b2e0cac3a343418032009406f8de701c50b0609088c3048208fc73d8e5f1b960d04703425b848200643478e4706f9024e1cf812304260f94120801f00523a6c0598b550242084c1f1839f06a20f9474d80b30892230c120823f012639ec72f8e831d0a372c27986051c0e1f041ea8fff08ee092c73f40938242084c1f1839f06a20f9474d84491186024c23b825b21363b1a12dc5e10c0a1f047c190a121da01946e9409386a200841cf821307ca0f8c09090651d3602cc22488c30032009404985e10c0a1f047c190ed00ca362c6e880e3092a3eb2049c019005208fc1a88eab1dba39b46ec8ebd058201942a987270126096c77480f30d0e0dc445743d58892150c03283d508f9150e1208019005208fc72f8e851cfa154c0a843d5847e17848768f830f8218046e385b686830cac174421382460e7c0108121048200641218245004a0d441bc83770426037c5a68b4b07aa367411f8d9700321a3c6d28e9b1b4e13cc6c6834103be419a279c32b1fea075c738421384820e7c12283770242) (ReplayFast.packedGroup 6 0x11d47718ed9007a3bcc2ed80511d3e09cc73a80331b8e1f2437385fd1bc209e475981d90bf6002471a865b1b5501460168ed9007a11d477185f908920bac02882410062014c0ec81cf1d6638d40ac8bcd06d600ac1388fc9052e478a01ec02d1db211d477185f9089200c401e8eb304f23a7c02881cf1c6a2f341b584c104e237047bc403d805a3b6423a8ee3048211240188053189207640288e9f04e60b4c73a8fbd0b7e00cc1a88e411dea153401e8eef056218146d587c30f923f4437382490bf60c7471a8159193100f62e8826f1fb61294260865c805b00c47848ef5007a00b46b28f151cea00cc77f8fd10f86050201cc2771ce900b6016803100a609ec78a91631d3e219c73a402d80623c2477a803d0b763a2c78a8e75005a4cbc0398e351aca077c03d402d806203a478a8e751d1600f47848ef50072359422e80331d963bfc016871d1c6a3e0c07740399d1600c4074803d03d201ec71a80ef0e4e3f4401c407b80a610b42d0815900e201ea01cc03101d207a47458f151cea172474f8053007a3c2477a8039025202d2074c03d070600c478486a480730a040a18e751b5600e477f403d827e3acc0188053007a3a2c13c8e9f22c6219a03dc02b00a61b3c036c59f01d100f675985c91d3e0a1401e807b1d16172474f828500d901ee13e806d854e359201ecd6500be178401980311e123bd42dd8ed900d204ac282403180620f14765803d1d6601ec7748e1b089211ec6b2806100d90f1603d8475006300c409fcf151ce900c6018803d1d663ba46fa8e1a81c309ec7454031807a3acc03d80311d3e3ba470d85df0bc2176c7658e8b1de611d41398bbf176e09ec1698e751c6a13bc6b28fbd1fea01740e3815306a2038201ec0311d3e3ba41c080311d3e075470d813f1cea0f141fb8d6500be00f40278dab095a0f2c77a44ad8d3a01ea1e5c3cb0e421b9c253c25d1db100f609f8e751dd20f141fb8d650b7e386c01e8ef51fb20f2a01ecee91c3600f403d85d1085a11d476c8ecb00d2015c6f043f780620a1474f43c580623a7c1e282851ac90f161538ee8827f00c413f8e9e825301d476c84551d9501ee0188e9f02523acc09f8ee900623a7c0948eb307023b8c03d8d6508e2386c2df83c521e63a2a1e2c0311d3e04a413c8eb2870317840eac2791d1504a60948ecb1dd23b8c03d8d6508e200c474f8e1b03aa39d40398e1f09e63a2c2ed83511de60b4c7de41d59dd23b8c03d8d6508e200c474f8e1b04e63a2c78f84b88253386c771807b1aca3ba4238806102523acc036d02700d904a67748e1b1dc601ec6b280311d3e04a409fc27f1ce904a60ea86ee80f73b8c03d8e75025200c474f8ee91c3609ec1428e8b1c423aca094cee908d63b6203dc03105023a7a018c07b1d963ba476c84551dd200c41c090831dea16ec03d8ecb0bbe18043e08031025239d403d813f1d950e06018807b1d9604a473a8ee91dc6116430287c1027f09dc3688e8a80f700c40948dd71ce900c60948e7500f6378470d8d65006204fc1c08ecb0e563594745805f1dd23b6409a808d0dc23e0c26988648703359409f8e8b1dd2386c018845d108e3b6209fcee9027e1b9c3e481419fca3b6209fcee9025239d470d8ed908de04d404881d304ea3aca094c07b1bc23ba470d803d0b9216fc74581291aca0ab477785cd027e1f0c7e882ab1fea36ac75984ad0bba3b642f28ef2827f35947748141027e3b2a0a0cd651dd20a9c2628140854f11bc76c413f88ba0e02094c2ab055a36ac77784ad20f501ee774807b1cea16fc094813f1aca11dc7658ed90496422c63c413f8252112403d8e751dd2386c01e85d9055604fc3738dab1dde1f242e684ad0bba050678e8ef2827f01ec1568e74825301ec3ce8e7480f73ba470d807b0062359413b812880f701ec6b2827700f6359477481299d16437c39687791bae3b2c1258ed880f7175402a8ee91c3604a403d81d31d6609d474590df0e5a1b9c5958449085901ee78a844900a23b6202bc45700ad01a62e48e9f00d236ac027813f00f635940a0844908d63b8c14290831c8e168c37f8eb2828301bc2e48e9f027e013c2f085bf0c021f0c3e08fd11f061b447658477016a0a147598ff51c7e206203dc0691b56172474f813f01762ff4777804f0bc216fc0758c471892312c02f803308de01cc648850b1d661f0c3e087c9057a3f447c186e7049243b404782a7061640ec3a7873d0e82129c25587450eba0f1437b83ed1d9606240e7819100f608bc77183f708ea1404570406981d6172462381411aca017c23781311b7601a20a0c5e10b7e172474f806f0282210c765845510da11ec77180b3050a3acc3d88e1f1c6a386c0ac84c690db01242e48e9f016a0a14759886d1dc6420c72390c30dff3bd471a86ff1c3521b62f087b11c3e2062421c0490b923a7c0a0806f0bc216fc23b80b505620a147778eb30b9a4024771846b1c3e4cbc40cce1b03be38d22e4c5c91aca210c76588191d7e11dc3cec2ab1b561e74433c2ad1ddd206676c883d1bc2210c7658865107a37842e48d650bce219c15588191b55219e2308ee890cb1314779483d9db2260477445c99dd220f475f85c9006611a4430c35b1db120f602f88431d963ba42f0883d1e0a437c7798859898a378241ecf83107a0aac15684491b561e747774847826a)) (q (ReplayFast.packedGroup 6 0x1fdc35986b5064e185c023404b8096248c47882eb1f8220dc322864305d6136426d802107e63db434d875b0b82200435d86b70c36220c0288019046a08fc01288d901c6203c8dd8e6d0562369a028c5a10032122c99e842d091649a448d910d11b5012e4789177048500d62ae8034808f313473b91231de101060c492a2806b159c2f740319ee620047b391610d7500be13292ee805b045c088802b03621ae2013c2f9003f0a3c02382888013018c05b80fa80033ba40048ebf0002118476c40019dd23c7c0178eb300120004013847f1db200b474f8ebf1aca00d477485bd0bfa14546f08e35003e017c7458241006209cc7798e750bb60cac24c86011b561f0c32d8fd11fea386a00fc0270012000423f84851aca00bc7598ebf1dd2145471a8509006a3b642fe8de1011e09740e281d31b56007c409402f8012000476c802d1d3e3afc6b280351dd200bc03080410f861f247db86e716ae3c6c04684951b56012c0954041801200b474f802f1d7e44cc774402d800235940048ebf006a015c3e486e70bb237843e18fb7005a3a2c12080271dd216f476c847f026a3c6c262808d012236ac779805d0bca38d4759865b00d100e63d186488063016c42c402d80123afc0008d65006a3ba42de886080033b640008eef00a23a7c0168e8b0b9239d4023823f1dd217840048ebf242600c44c08dab1d96378409e80bb0f4e01d483d9057095e088a000cee9005a3a2c2f080511d3e002475f85bd0c0232143e187c11bc23edc3688ecb1db21a4400087e910c900b60288e9f005a3bbc1568038805b3ba401685db1de6002475f860d0c0a1f0c7db82771cea01045f39087092a497477a402d80d6009c0048ebf1dd216f43008e450f8212547ff8ed9242636ac01684791d96092c83d8de0805b002475f8ee900d616f43008ed9242636ac72287c31f6e3f4424a80271dc60d6460b8ef51c3600b473a80b300861dcc05880f680d7002475f80410071009e774860500da3b2c03580091d7e009c6b280351dd216f43e187c91f6e1b9c5ab849500e636ac76c85fd1bc2131477985db00963a7c1ad85e51d15012e0048ebf1dd20b74025911f1c3501ce77480091d7e1f0c7db8f1b1db101b60048ebf004e35943ba8ee880d7009c6b28ee900123afc036806b0eea3b2a036cf1f1dd101ae76c8eb300123afc0138d65006a3ba42de85fd0a2a378471a84c51de6176c30186070f8636ac7db806b1dc63fec6458e1b1d16090432d406b804e359477480091d7e142419a8bb70b523a2c32d820900d3074c70d406180be0752017c3811dd1009e77480271d96177c0178e8b00123afc13b827d1cea3acc0308b751c3e205a030ce3500d63ba40048c731d7d009e013851f00a23a7c0178e8b176e3ba46248c4b04ee09f473a8eb3055636ac76c80611de612ec280815100123afc0208ee90b7a3f447fa82491c360c740f482150301018677480091d7e176c86e8de50f8a37843c6812d05a21382013c0091d7e00bc74582771cea09f475986d91c363ba40288e9f1f1a2edc030802702a101860048ebf04ee39d413e8eb31f5e3bd477480410b7a145c27380570f863f4415682491dde0c7497440578c0a3ba2028c02f01c100f618c919a805f00bc7658ed900633ba40048ebf0b7a2092017c02f1cea0a0474f803d0062378201ec009107a3afa018c02f1cea0a0474f8ee90bc2002475f85bd098a3bcc3f490dd00021f047228f83092a17a46d592131db100be77480310f8600ba018cee900123afc0208fb716ae00c43108eee8063172474f8ee90bc2002475f85bd0c823bcc76c86eb04be36ac6f28de0805f00246e28ebe805b002475f8419182e125c24c8e1b1dde0ce46d540099dd200f473a80091aca00b476c847b1dc611240178ecb0bbe00c402887c11ffe36dc1258e351bc201a4745824104f6196c4108e9e80a300f473a85bf005a1124017905b1d9500f60188061005a11240178ecb0bbe00246b2847b1dc600f471a87af1b6d00f60048d65007a09dc745403d80123594016803102b2077c7dc8ef50b7601c4224802f098e3b2a017c0091aca11dc0168ee880133ba40288e8b00123b2c016844901063b6401e8e75005e09d403c807d1d6637840958e350496403c83a403d80a23a2c0048ecb0bbe00cc02b8de100f200f438f8e9e80a300b4039849500da1b943c6805108923b6403d8e7504fe106c74f407b80da1b9c3e485e1005a11246e3407380da1b9c3e4802d089200c42a6874b1de901b60168449010601b473a81b91db201a4095406d80a200b422480310baa0cdc13f8e9f0fd6328c6d540518bc200b422480311d6601cc73a823f00da01446d58b071dea16ec798932f0f8238d47ff865b0892020c095902301223b2c0ec84751dc501b62f0802d089200c437387c91e6201865838ef480a3017c22484a680130204004402f807a3a7c0048ecb0bbe0904016844904ea3acc0288dab005e04bc80840519d96014471a81cd0bbe00b422484bf1db23bbc63285a680a300c402981590056014477181e300da3caa028c083005a147c241403d80123b2c2ef8241005a11240188c49007a3bcc2f982d304e639d40198ed900ae37840288121026236ac32d822f04e240fa028c03323f500f60048ecb00c23b646408c590b7236ac25f8eee8013090401684490062) (ReplayFast.packedGroup 6 0x136c41c424b849600820e7c40b081207f43aa81ce848b008428f885b0a4e0914483424b920e147c122c40b081209143aa880503b31aec35e86710c520762122c4070872309a120d2db08fa107c046423f8c4208fa11ac7f51fdd04a63ca87f8822f044c094410581d6380a010c021020a097448e811710b6102c2048daf0a6230c208bc91d080a102c2038409050208d46d785750f561fdc359824122fe30846188c2708ea099c7e98c0b0d9e045c5d88331112509062ba87ad0efa10142038c211862309c23a883908e6241a11ac8f30aea1eac3fb86b30f661d9416885970b26163c13a9253215a19a208bc56b080a101c3dc83e1162a02ec3248117009e3aec2848eb6826b04d432441e5834614c40bb869483733fbc1768f9682a313a40d68173224d04160c1888d081610240828151037209fc43141b9844208d20a8c10510ea060c4468021110e10142058407081236bc2ba81fd0f5a1a04431877d0c522ea441f847310f206e487d8cf709b221fa082c183111a0a044318021110e102c20482d11b5e1c8c1c18105107e09d41c4886f041221c2082c56b03463e1c5ec835d10e10086010810510c6091416d929110e10416010810510ea09140fe81e502a20ec40c481950ce221c41ee837b0776461a082c02103062234140818300422234082876303c71e1c2ba41058042218c122824105b619c443881a1020a206c1f982f1121621a2082c86310e20684090824a8043091408281e3004209741358281103e4a4416d882884d72f9447584d90ae1008612e82c1162a030c2028409004220cc13584d5054e20ba010c26f0042136c48082a7848219c41d8853712050086205840900420a9c4504021a29214f458a840500420f847bc926d0312066405d81e50056013c66d426f962a030c13742c1830624940ba84050816101c2048daf186230841608c26854f07f42b941a58336069409541e3848a041415381e302de05d416942dd81fe17d2169c8a705a6237416dc67b0481078e2058407114e24440f18025031213fc3cc8fee83c7030c06b80d103c6031c42041e3880a10240f188a0858311d42144105848a060c2af82c101b629fc445816f01fa249414088a681fb08741dc80ff045618cc0cf80fd018d03fe08280fe85a7477414180ff81fe00aa160c2451072097415388a711162f9447982ab87c2022a153c28104b90a961d090ca852f0f9c039822a850704148eb42818816102413fc1fd1b5d09ee1ec91868483102c2038240848b13bc12e840b081209146d7427587161c8a137c40508121364135c57516e6128212fc3d9177109760c1892481fb152407e42599f363fba127c0750666146a125c863103621c42b6810d0e5109160c18405080e30c4613843b1841090e361841c80430f840109148848313f436d91a482a3102c2038150847f1014204849f1fdd08d640d8875164e218a0f2c40b080e0792117d3230ab1060e0c1891104471b0448f4219830a077a08ec48b0ab608142b28b7d023a2fc4719863d0df6143c00a85588307060c831415182a23cd2009c429084e004c199418383061b048328405114e12542b38edb0b0a3b042548f331de2126c6d64183830614d442d41838a5a147c48e818308062d7210ac40b081244ac8864209862606d20f7c4390386155c92a84e709d24bcc046842300f507960a8879709fd078e7f786210ff61e1425141e18ace15742c241df83fa102c204853b0e363d9a0ecc439217a49a20eac55d0b01074e27b8e28839f165c2c988050e261d7435d8f6721760fc20ddc0af028d06e621c8886836310e43d241838816101c0c784fe81270a54049417f87c6098c17085b707920e0c39c417d86d60db48e5415b9ee620043a341598ff23ed442741518812102c3aa414587c6469a07ec12b01fa03020a1c16f0255050615482a30b9504a62b6848b0abe01ec0a083c7077e1924094821a8283080c0ad8558827f14d42c1402d8ca61ef200cc019005904d600c865a813b006404e41318032175a097c01904d504ae00c87c681b3006406c412980320b6a08bc0190a95044600c822281f7006428340ef803212c2074c0190361038600c849c818f006421b40b7803210ca05ac01907a1024600c83d2811f006412c408d80320f3a045c019079901f600c836680f7006416f407380320a5a036c019050501ae00c824e80d300640f740618032079202fc01903c1017600c814480b70064045402b803200aa014c6172469009610b82190772008629e864880330064010921b07660ba44788021030500660108589003200840dd401980b60094425805d11f2008411f8019018621540a780b111c6149c902401990e6006401482110e1e1ffc37186b30cc6017c0bf823f2509017e425887300420064014823f02fa0d04465402590e60064012882b01be008411f82c1213d017601082a52435016e010837680af0f6c9894021860a0082028c0db0abe15b408686328097036c92b40478ac614b42bf4021860623c4025823f1cee090474682eb0042220c2e380c700a20e0c1a5402185f220dc010804b047e39dc1208e8d189a0bac02380510706015c45888c7052a0fcc1a9900280af091411f83db11f60d1a028ceb5050a359c77580330bc20cea023c04b047e39dc1758047065a3db2023c04b047e39dc17583f50eba))) (q (q (ReplayFast.packedGroup 6 0x21c4cc86c107023ce41ab438183c23ce451a4357952e20445354327a0b21c4a043c08715d200b41ab832686f72fb48b18fcc864f00b451c832715ee2664427870b0e6a080454d436f85fa443a193c2fd04f318e42e7425f9e261c4c399820185de0a5465c41ff8cd619b404640e38d5e038c81d8ef8810f45dc016cafd13ee0dbc016899904be0dec26c808724162bda043c99905e615b413c83f30eb61d743b087330fee1bd454d80070abe1ad430b91070186187c30d86b310020bcc14a82b3046e1af435d86290c5a194c193876b0f2607fc10080eb0f4230fc09b80870cf909e6003899905e6136c26c8a97122a3e047b68e310d361d6c331851f0c2e186c30f88010d7a1aec314862d0ce2194c32587931fae1a943ef87a10f860e0c13c82850cd219f4847830b012607fc1008b351912021e043825686f70ddc4cc425f84be2ba2039c07322790dbe12f8999005a28e47df91c10e121d743858735213e186c90885c10e0e0dac06481fb07e60c9c546425f84be3efc016425f805a0f8412f8999147207ec8e09211213e0324383870b0b82186c39a8a9b064f001c40082ef052a1d3435e86bb056608f432c862d064e39221b6c7a90f5620043fb92970d790b9e17385f704c61a2a016c999230200b44fd8a7315da02ac560838b0bda204491c8bd315b62a7c314875b1ee6089c07591be805b0dbc8c0899906da0af4016885d048b001c17992470d3609147b6402d933246041b68a6f06de0af42f68377004215d417992470d363db43ad861b1ee620047b386bb0d7a178c31784d1005900863d487b31ee61d94010437785e63f021b7d18115d104ce00385770e0a1ea43d588010fee1aec35986b50ca6178c2e087b6824b0dbc342812502661c421b6c99914de2a6c40880f3268a47221b5c2f326350d9e1898b9884330e3c10c436183fa3c4c0798295227219c438b435b8f9a16321acc3dd072e0fe21abc6c5123d04fe360813e86a718a417585ce86830354063433ba40a00a434042e580d60b9219cc75d24450cde96092d6866707f47b9880106c21d3210cc3d706262e6410c43318ce2198c352432d873e05fc39c862907921af4586832b901603ac985431987be1b0c7dd42e986260e4439c42df8766432a150c7070fea073a12ec00707e61d6c40086bd0d76178c7b6869b0cca199c3db42458b821d6c40086bb0d7a194c86642198e26201435d8f670ce20624493421582564bd20b6c7070f521fd410892590aed003e007816c8017147c0ef40078816102400391e7100a1aec33881fb0efe1ff48b8825d000e102c20481fb1b5e002c28f86c30d41002e12e8007081610248f387ab03f636bc28f88050016085442686f90a4e0ba210ac007081610248f381fb0efe1ff416f870f0eba0fcc0e7cb7f0d69002e0e282150632091412e840b0812001c8f388050d7607ec6d7821900161c040e74245848a102c204800723ce20143ae83f30d7607ec1f882df0e1e084444a835705421d5a18cc25d000e102c20491e703f636bc28f8713100a225c35e8219044e3d9c35d862911ee03ac0c482e18ce2077a122c25d000e102c20491e703f636bc3bf87fd0eba1c4c40286bb07e219c41c18245031206a47b388ad0a42226c359866321950916205840904ba001c8f382df0e1e083c0b0875d07e20e0c0fd8daf0a3e07ca10ac215260208541f281a111e60974003840b0812479c3d5857703f61dfc3fe82df0e1e1d7440286bb07e2083c10883f30ce20e0c0998efb2486209a10ac2e104ba001c205840923ce1eac2bb81fb1b5e147c16f870f0eba201418c86bb04220fcc35e867105d604cc3148829042a20ec0d1906d0e8610f4122431984ba001c205840923ce1eac2bb81fb1b5e147c40288d5105a085426d82e991ee076447242e1800e102c20491e705be1c3c402856d1082043435e8629099e124c06380a11692030c10842df800e07ec20584090a750b6e14c80e885a715b4086876a8583198c55a42a78872122c933418382de02da003c183000e2492140c55f0406122c2b48b0109661564081810904ff13a4015413587c215ac09a87b884df029c275809b0055099e31c8414846715ac03082328247048c35a424580f62052003c007110908fe222819683bf472c655419781aa037401540fd8aee00861f9812d044d003e36b87e10cd1002e007800b081610240fe878103be1d6c0cb835d07e1001e0108245000e244448e8219000e03f42908907114e08fc26c8839015e21045a4819f033204aa11fc23f122103f6291885a800f247429085230502001c13f826f10b5001e48e85230a420a0407e8267080a30842038c270016001c41c890705e611dc7148f6d186a16b4589426784ce20e2140c91d114e0866205840903fa44ac10c427f9f6223ca137c0d501ba157c28f80c7120e23cc8a483b102de02740fb40fd90b629fc06d855f111605bc07e426b87e61ad435e82eb0051099e20584090f021d6c9234231817607c411880430055092e0bb80bf232204ac0d3809503e10916122840b0812092c13388f31752229c0fe87810eaa1ea440287130aee1af411384d50c5203ac701891084cf0714277800f0016102c2048267114e07f40ef81cf0f021d543f6875b100a431c1f886bb06ba065a133d1df03ca2374469838507e21d8c3c385772606) (ReplayFast.packedGroup 6 0x147c0ec83728a0b0e6c48144e1809a0f4426a8b27097b3fbc3fa87f71002002c2028a6688fb1e9c325440986e201321b1c3dd07364aec1dd90e08587025c0a6427f9392149c549404190023dcc2b491c51ece1aec2a78040809b0b0c026827f06c6108427785750d020b443d587b30bc61fdc3b28e310d661ad492985c10ca6182433e87e507620bb445c427f89c20b0c026852f04fe0764405880d0e321e1c3b28575097a29a213fc04d09c214bc21c82c3138e26e440884830362102449b847d0132040c13f44ff841e07248e38a6889fb07245ef44f387e21d6c3b188010f0e1014210857489c30b0c026836323be07bc27083891596149c19d44e58a4e15d2270c2c3009a07bc1b187230843149c5774363809a27ca10ac0170429013624a804c867b0cf4210426585f2099213cc2f904f1093e23b824e86570f8c1b1412f87c604ba01fc5c5007d013602682c30656135406b8a9282e318d4341844302e1134e1768e308657013426c852f03de0cac2978439090602c44ae432b880a0cac0d844d18eb6494a263c0b10075130640081d8897b0fc40e88f66867738c4175833a887b12f48f843659f0a002e40287130f561aec35e8f67044e15d43388629031203ac00542c395c6013416184d515bd0b0e02682c309b22b8a161c52f0872120c058898883df10e40f7421783fa3fc40c6830b070e1c4c38a92450e7a1d1410b41b38ad210f20c5c4390ad23dcc40082271ece03ac0c49251213a18a435f851c809b013427781b3058613041b28a950a8a1c142f185770f523dcc7b3818b0f661d945e98ff10f561fdc0fe84ef0d6a1acc30c861d0ca619f43f28311076208ec3a644c193621c1438885770f521eac3d98f730fee1d947b38063080d0d961e88a42858713440d9c1b30aee1eac3fb87050c523f0435a82eb16d506ce0d984ef0aee1ea43d58f730e0a1514314862d058607f43888f671fe203ac0c58cab090e1d5432b867d09ca1f92161c04d07a22972116c08d011d06ce11689e8835b279c7f88ac282f706b40d9812a809b13bc260817b06ca0b0c1a887050a8a15dc7d9804c86cb1304116c991244505ee260810d16be05ec1b283d1045a2a021b2c3d1138d05ee260810d16be05ea16ec3d113cd0b0e2638963125a08b61c48bda82f71c147e0862905860b142668fbd1bed035e1768d1481a33a444cf40618ad605440bd80d701a203fc030822c82f715ac0a8817b05ba018407f83c2842f0b1c1b2417b87b605ec10b44d187a22a22263c37709830f44571441993ce46744e143c39ef20f0c20c8632897b00a491c44bb9f7a3f2431a84cc83df14bc0f7848289733ef40e18fbd21e90c6e273831a88f311e451e403d835e00f218dc689063512c68b18fc4895f09b40db90c0895b15549348014894f11c42328d7088fb11f40248482894b14fc67944a3811a110c87c41efa21207ba250c4390aad127e314905e848314bc120449d89b20fda120c569087209041534499818624d20f7c4390ad207bc03081130979125e7b988010577089c15d86bc892727bc249844f1225124e76384691ab1081e10388e088f7252c49c816912ed11ce34d8a5e88930ea4352443da13a147221dc1b7035e00aa21bc7a924621eca104c395041110ce1c2897e884f14fc71544238c521a02210c00524bd107e03d84e91e0e070a20ec4430d06146220dc4db1eb510662a080c0882b19c416844118872120a205c1a9082103f63fa87fd0ffe3dcc3c3876501f90fe60d383f8881315a40e191c30a2501362f186b30d6a194c026440790021aec7b98f670d661ad41f886530b822e0400644058a5e0762201c4450a310fe60ce802a8307068c1d9818322890fde36f8f1286d7124c077434f803a111a192c18d15a50b9e3998295064a4b5a0fcc34f002104b61ca8e36801307e41758009133204b47cf82eb06d614d436083b305ce440c354866d00d6193a173c3b322061aa417386a6879f265435d426584ca026c969412d801207e409683c585d64542096c3cf03f226641e282f302590fd69199192825b0af41758aed11ea2984099812d044e465438943d38f56388c3d943cf9f7e0f1201cc19902de00e21e2c1f906d62662122c3e10d86460a0fcc1f922da00220fcc3cf03f20af4122869b1eda0fcc3ad88010b821aec35e86530bc6182431787cd0fa20ec43d0823b11520ccc33e42459f7e07e657e83cf001226640fc83f30eb63dcc1228a6e83f326640fc83d30d363db42e083f30ec61e1c3ad880106824a443fc8fc10d761af455c8ad3152e245426d862b070a0c2c1e28c3501250f4e7b6866307e61d8c3c3875b100237ac3fc8fc10d76136c33883ab21962bc2122cf13117e09120fcc6b7147102a634c81f88117022c21080a909090f463ca8576879f2ba41d68008868315b4445855f022e44dc1a0863286f7037c1bd43cd8d363db41f9861d0c321d6c40086bb0d7a178c32983ca801300b4043800913320bcc1f9875d0fee456431c86c10c8d0f2e31787cf077d0d5e33487df0721088e33e87a107210026004822300590026043899906ae4704384875d1e723e0454b4007800e00221e3c0070ba5095e0038256878b001c8dd4011800e0042006c00700190efe00387828763001c7eb4397800e16621c8c0070f250e3e00387b48703001c3664357805a)) (q (ReplayFast.packedGroup 6 0x394066825f13920ae417783031b350ae6495824306b1097e36389c9019a07f414a825f125218841088f0109c21c1c331892f075e0c0c3a6830905711456383870902b64902068c9f904f20342284d3350ca105ce1ed8caf02e604ac10e40d193f2034428489e7138e24dc8bb88348a1314244e18f391259142606b930481a327e406889e7138e0bb436083051d4103464fc85090d82078406880d713d1142636085091d2246144cf45098d82188414a80d7136a07f48bb89a523f2033c28484e10e0e3c044e88f731002198c11383a9058a49f227fc39f255d13f60ad875a81270bb41c2830b012511de6f886ba88cf4c044d14431870a268a210c10d02950f1e7a98f6108ce36021b1c3330eb5033606680cf12510c660a983c6842f28cc0b48ab6835b06b416d8029095e2bda0d6c1ad042e0b6c01483190a461be445b87a90f5620043fb910d06c6090c57143638052297452b82d10d6619c433189270862217c47e431980122c7c572421785b600a410b86f90f52200488688b706322b0c5e08a56863309ec571421780122b9455c830707b20c64361916b152e1b2c569821714d506b60d682db0052108451a83630a461be416887b30cf61d9450e80192446282a210caf70a2a1be21efc6750cf20d5a192ce310aea48143d5870916fd06b61ef86f90f561fdc38487a910021ecc291832505b606b418e824311ce289c88681fb041e084435a86b302c61704154861b082b0b443ab86730cee0caa203c0c912f906b61ef86f90f561fdc38487a91002148c16d84210d8606b48868a1d0d660e6c33184150d4506b6897910d154606b48e08406884313fc51343df864a0b6c0148ae500520b6c51a83df225e090c55c43df8d861c3c3ff8009060e0dae8ac8650864b0c9416d86f906c61ea43d58f7310021c241b588b714ba0f5c1b3910d14ad0dae5ae83de86c722dc500432580520b6c51a8ae500520b6c53584210d860c1c1928ab906d60f5c1d2876f15a60f049008ff0864b44bc0b487070daa0d8c19243fb87160fb21c8c0ef043d0dae1838b0a869304344209113099a3c0c657807f01dd0ae61eb83fb0692091c0b0820d0e161cd415c42db86d613cc23b82da86571b4c1c842db85b60dac01489990656162c91183f107122a141e884d5159e02c401d82d686570b6c1b580290b16488c54d832b0ce21e3c35d42db86d60b6c279c4d906ed0b6e1b5802905b612be291833a85b7266455e838b247218a40918617060a192a00cc39f05f2098c0138019161a0b6c95b4367872a0d9a1b5c36b084211de2918776887b0bf483c4421805200221c0c3810dd90c6617f831886d700a41b8856f08261dda19ec099029106b6183907882fb11dc2664029805205f44f94141809a48cc19981410d6901363ad82a107e500a60be802909fa06b4026836b211a108419e436b82fa13f40d6851c867b38c439183890a2d06b627e817d009a1a1c31c84f307060be40a24029867a013417f817d09fa00a40d69275021e15a431c808f099e46f41b592f6835b10f41c581ac867b01340be84fd00520944087863924a2108413a8ab684a31a1c1f1820307b60e54097831324ea04b42578f2f00b606bc05a92a704a200ac1a382990679147656885ed14d1145e179897c89fb05f41b78ae2805305f4519817d005213f402681cb1f7e1adc4ad44fd86de00a40be804d130e289c8e087091f7e002c52e41cb839615d439184fd238d13fe8978aa8805301340be836f0052042c5af82ff15c6145c27f8a1c8a2f0f9c08582ff0a2a15d428b83892472047c31480c323c6052411980a50841145e0858b5f15a114563d587b30e121d9410783f107e6075c5bf9204835b0e2455140298a3a013417f817d005214540d681cb14ae13fe1c4843c835b13fc2ba40298a3a013417f817d06de29740d68ac30e2606343fb924500521ad227fc7ab0f661c243b2820f07e2075c27f4515940217b450e450785fe44421b7c6c306dd12f6384800a880f2524897897487bf28048978a4c82fb01347df817c85bb02c40a4417d82fa0b741ef89b5080e3ce4495440782fa0b74026840707a10f7e02682dd02fa0f7c49582fd09b2474418c899c880f135428a89b686df0dbc02642dd8a0e05f416e84d509790b7627785770e0a1c443d487ab0f663dcc3fb87651ece018c20382dc8a0f0f7c28344d18d860b5a1bcc2f90c6e45521acc47b0302363217ac2f506b105f60be850685af0bfc887417d809a05f416b857709aa18e428b8a6685af1eac3fb804d05fe464a16ac39f05ee098c058828e82fb0f7c026853b02fa0b542ba85270a3e043c2b48639102a06c45d284d115990b563d488010d7619c435e86291ee6089c0758f670312077c28f833a82fb1a1c2a085750a3e08d41f182ff1ee620049578fcb06f205f416a82d7195515063d48f731ece0624485453b8f2a15d4087863924a20cfa0e5c53b03960fc438381d10d1914ee10781cb03ae0fc228ec04d0a33043c95a43df809a12041ef4517821e494228ac10f0c7249421efc04d05f60f7c087863923c6039e0a5814d0086039a285c0b1029d14268fc80cf0f75138631091f9019e1c1c3858f010e9a1cd487544098ce2240a026c4e1152a0134361840905de0c0c750440989c210244c944e189c2141e1e884d91fde18843fa92051002) (q (ReplayFast.packedGroup 6 0x1aec1d28408837700b40dd8009039e075e14a81fb0aea1a0416892050f521eac3d9862b0cf6187c3a687090eda10540aa820e839f15bc28f84130a460e94361893925421aa20ddc02d048208240e781bb23a625fa0e7c56d04820a540fd81bb0d020b442ba92050c521ea43d5876b0e6e1d3438480eb06be2dfc16541bb84860cfa0cfc4db23a103e631482d2814304342b68b4310820ee40cc819f025608541e180e0805b00b417380a1005a03e401481ad13aa276498082d9139d03e607c80a1005a06ec028810d0ada1dac4d08a170c52200a0ddc56b00a20434580876b1342284c31485270d0103e6050802d01f200a40d689d513b204342b681fb094103e6050802d021a15b43b5862903ae275a06cc7090fee073a050c0f9005a036417380a1035a271c4e58fef0fea2004980910d13810286050802881b300b406c802d01f206ec02b8a0c837703e40dd802c859f27242918a9a8377043494a8629037507c6036920300d106ee0eb89c881ff172c34d849b1f810366981810d0ada21040cc819f01b1028629880a081f300b417380f8814303fc0bc80ff034602840f840d99c6603643b581bb225903e601680f9059e18a40309301069103e601680f909e606b406b89a889e7043494a8629059f0b3c91144cf87520c141268d68899718a494a40f98242043407c44a182da200435e86bb0c52133c24384278f0213c419d41d78d0248e435e81d716c50b3e8ae875a81f315b40fd822105da0a545489223245a1d6c3ae87370e12084401b80c5084e03e43149295099e00a40d689f5090e38c471484f10f0103e616682cf047203e2213c1fb02aa1d321bac4f3146508de1d59113206a41ec81d8fbd1eed079662a928d06e904c614a86b0805b08dc016813112c23ce453c86b70682281a098c4a1075604c400481e50d7644343388b4112c5079640288010fee01347f7893f1bd6259a098c1a30a62079449f8e91009a259c40086bd0d7618a4338906d084e154409844a18756107e1798f6d0d360fcc7e086630b821d6c26d88010d7a1aec30486710bc6194c31790cb0f9a22d41d84237846e15e4911875b10020bb434d861f0c363db441186bd0d7618b43298356880b44344bf42df8482002211bc23705be3e043b187870eb62004178802d06824a443fc8aa30d7a38c47e0910d0c52147c26d80091562068c25042df9f021d74384875b10020bc401691c11eda3f0435d866309b619c416f8a12846f00b41d582370012101420f8f8f0a7a3e1c22444c18cf638a2224d22306ee1d6c26c8801221a2b4220fc2f11f023f043ad875d09b22004384910d0d7619c45a091c1143910167c0875b1002443435e86bb0c5219c47c0875d0e12470414a875b0e6e37ac1d582f10ada1dac07582cb04aa493c50f423785e2068c29881e51f021d6c3ae88010e121af435d86290ce241b421385511f82101409891c1106104c693a853103460eac102841d252a017c07d841f257a441a093c2cb01d64a5203dc07b046e1dac7198625026100b601689c912720bc47c0875b0ec620043c389d71eda198c224402d899615bc093802d0b262582016c1270996169c2cc856f005a0bcc1bb83f31c62136c3ad851f098229da2d3c56f041200b42ccc52317c9164e10484af0059132e26589e109962a0c093c1ad092a488c1768f6d024e1a6a265c5930b32132c4e445a3a3e20fc41ea92390b821d6c30488010d76194c33c83ca89970e2426592528b33164c2bcc57905da3db471886630a3e0e0c911875b1002337435d457987e2132e1ea875b0ec6198c400878708931aec2ba86710a3e1122093c75b0eba1d8c40087330f0e049a11fc5270af108de2af856b091601ec883823f0995049e2e086bd0d7615d42bb862d0c56194c29386690fb61f741c7878d047608e411b84dd187e0bb409382b28b2715bc2c9896f14ea273c1788f81035a1d8c3c386f9005a090455085271c61164e2cc8389137e24bc7c0875b0ec620043c385928b3347c41f883d50eb620042cc45a18a4e0904559459994f6170430d86bd0d7618b432986690fb6233c1c745978caa08f435e862d06ad164e2b7892f221a1fe41798fc1005a275426d824113a5163e4f2867b13f50da60ca867b06d1163602691f1257e047a2c4c621019e41747f7453b83fa1af45c9880505461cf20cdc19b2585051e3cf853b028d16161f190e08503157c14044a79ee62004061916705750ed607583b4814b117c052407980f213320afc3bb02bd117e22f84a7078d117e22f846b08da35d21c0cd81182211646bc40a5993e35fa04cc0a5013200aa07cc065070203e227ec4fd17a5160e97d805a81ff476c05f80fe8aff0bfc31c889c85070c1432841ab87ca0a0c11581ab029515ce7b988010ad20aea2b8c10f0acf02c40a64557a5fe20122aac0ad1f1106ae0d580d885030a04588436386c6488a140c0db09160a0443b42b5852a488c68882b48a9f0e247be454d85fe02b48fb42e7860a02b405e420d85da07ec38482e70419152e12391728a830c1405692d28a770424015451d85d64aba28bc30b070a4b9a270c18924b50e3611d823d0e9901de420810d00ee444c8968fe0858718841618fee86b30c1428542d9a4d63fba161cd010ff50ae63a4838c84bf0e7c0a240d182120b0a066c0d113f209e44f982d9228e) (ReplayFast.packedGroup 6 0x1fdc3b686b50d66170416886810bc6194c3048222874f0e9419d82cf14bd0e9618e86fd00610e8e2f187f70d66194c195c7f70d6a1acc3b6874d0b821824195438f8c720a9a15bc1ad00520adc0f24307860e27aa187d261143d0a667f789de82033fbc4dc40d3861e27d2060c2990202123c06980c086df043c580412f8abe167c08840b5825e19b433580b5050e017c035848c86cf115c7af43639e5e02d21adc0a324950c6629089f0861f3a444d642cf863a3efc018d18100610ace15989ba806300c4167800f02a20c64187434b85da488c0e99226863320445e7851f0a420acc49c89f1173e0e543598663098e1aa2187c2cf061b00744dd403182a20b3c00e89b5001e13bc2b78413006100ee9478062806313bc2ba91c7239229543d4819501d624cc4ee83950d0200c431484cd176e0c14058803b0c9d0c1e93089dc859f003c00e84af116e297a15bd26113bd0ace93089e085031fdc0054269891615a487c87f30886032602f9106801f460400740a98482090a007c151003a003c064826901ae00740a8800f019209a40048a6b122a07940e28281146a488c026875d1ee61c240548f66850307941d5817905662b4a134ca6115ca09a41d582811d2228aa140c00902f22b1c14a8fef06661fd2134c2db13d507960d689f48193003c0a8801d03ca035c06441e581920d9401481e5016627fc14a854b0b110326571802914d20a0413480c9056e050456842b7943a0ace14a8362850300a405982699022264a0f2d19d12ad003e0a881e5001e2ba40048269179e0a041d5851f147202b401d81bb254a1aca155c0af007632f2140ca39039627da134c04b0c2e092e176869a8493157c02580db0961003e0a881e5001e15a424b82158eb6488a007c15103ca07f410a8569048209240e2824b019228a4562800b052a1c243fb873d041e084435986b5061e0c3401b85c1001d092e125898909b60fda125ca25130a41640054249867e15d424b87a8842b080c1ed855f0ad2090424580150ab2081c12583ab0a6205dc10a821f0a1a0922125c5690abe0cfc8e4859f022203ac8cb41e5803a29bc00e815114be09040f2833b24460bb43ae870904860eac50184730696084430b84988487299c29389ba83cb090400a81e5261a090c4ae4249832e4c54719424394ce136c7e042379aa612d210ec1e500961aac2568625011907d667e8f668137026c0fa4215817e0f6c2af891702ee087c06a819707f2100a0f2c3db050106ee3fa87fd1ee61b747b384e1041d045e2988116834b15a48cb419389ee15d20a8c09914f5045e0578410813302641d68116827703f43594117822e026454583ab0276054454d926115060c4c0bc8a0d009a3dcc40090e11ece1aec1dc84f706ce40020bcc1772322069452041518a62092c0648a0d02822a0a09dc09915160eac20f8968826f48d429d4131a40a15d43d487ab06661c241548210822f007452240c9875614c434381a9015a49c48b940b38a62092a054c22700c7018c18c820e814f3dcc5c08f67044e047c34981930151026653d8099003a029c4d886c307ae02cc4e5926122822702059c6c3074a0f5c01480b322fe0c1c4cf876f07822e6400540b38052211449681330482136c4e240a7803a026452280a7059e15d439287a901663dcc5ae8a84814f29140d680a7005902ce3d483a507ba0c4c87040a9806e001a04cc01d0132270c06480b3138602a4064c9b1108a15d48e48e310f521eac40087f70d6a1acc2e086bb0d02194c2f1860907620d6a059c029059d026600e8099148a2a2c0e58a0c813306b404c80a9859e029e120827e813329140d685750f561fdc1ed8a8b238e06248e480eb116e157c48b80a706260e5435a86b31c62185c33182eb0e620d1c05480db115612dc0a485d5085a123c04c40a9872a157c004859f218209a4088402d805a1a02053c5ed150500ce30b804a805b4aac8e4401d803a00b41218a7a805b00740168a8a803b00cc593801c806700cc1d6801d803a00b455540918ada0f643b38117253900ce016801d00660ebc016801d233200ca00fc289003e4be2019c971006628441778131052a03248e0870b0e6a0acc2e1870710021c34908861b0b2d00ce4e881ad0ada0bbc14a88c9040a157c0488aad0a461be434082d1240a1eac3d686290c5618b433986170c3e1ccc37a9295071e441c075871d01860acc09b80330491024624589d104822a9c19f80150112136c3408559027618a40758814803b0074173801d014e00b400e8091005a2624054803b010602cc0a840a9a382127c0544151a38203248e882ef0e0e1bcc20d880101d6132c35e40a9852a0bbc90786b081230244053c3e107fa0e8c1558179074e029c05440b78cc60792048ca291bd60eac0bb8caf0a7a3e1c0f2919103fe08da00ec02d037600745938091134a015c4f38061078502460d680571451007601681bb048605444d289330832245c048801d0ada02dc08b82b682a3090c0d68a29122e05440048523035a1a043148917022e4a520a8d27502a201ee2b5807a826b0dbc2af9149026a08720ddc1bb005a085401481ad164e279c1e1c9eb26020b644ee4349a21a277210ac1bb005a090c2b782d30c521a04104c413039f090419f41bb805a06ec0d681cf1d2224da0e7d1d30a3e10648e087071002))))) (q (q (q (ReplayFast.packedGroup 6 0x19c4314837d04aa47945068295024d04ee1ce91aa825b44347b586c881ab0e147be40b5a522026e4bf8557080901f6889817280d7136c26a895a80c71ea43d588010fee443414c403b9f7e0072007c06b00c60c7404f83ab0076003c00e80990136297c176807c81370c7404f85750f561ecc3fb876524463fbc0eb8a5d1bd627fa03ec51f14be38a41988f6c80c701ac18e809f00c605dc1ed803b001e13bc04c809b00fa02d41a580d480fb027c0968f130e263dcc3fb875b244601f405f409b80d60c7404f806302ee0f6c01d8099001e13bc52a91c70aea06543d587b30fee1d94911809b016a035204dc97b00fb0b04359406b875a027a031c31d00760264007807d013604ec031834b1451018e18e803b001e148404c809f038a01ac359866300c6027c1d582ab15bd04ee2ba87ab0fee3fbc059d2050c3e0cf204dc07d063a00ec04c800f016604b4789809b05de3dcc9708a28825b0d2c4c440b394aa2f3c0eb894480c7488c7cc806280fb0c7404f83ab0076026405983dd21ce086403e894a81670c7401d800f0132027c873830f013649844bf409b864e3c4a03ec2ef06c101ae3fa87fd1ee61b740354063809a018c346406b9ece018e7b981fd044e0e34031403b9f7e027c01d817700d60eac060807d14fe02cc04d85750a3e02b40e0409b8f521eac40087f71fde295c8868a6a80fb3efc035809f00760304096807d0012257452c82f3098101f604f8fbf007601ac1d5812d0a6205dc1ed809b12ba0ddc26d84d900fa2992096cfbf00d6027c1d68a5e81c7237c01540d5817e2ba2035c09f007601ac8da8f8e80d700ec04f83ad01820eac035800902ee0f6c17c8265249a02fc93080e30abe087c06a85110cc604ec4bf40e395a204a44bf40bfa4c22b12035c06b007501f631c8569048210e4071931080d7027c1d582f9249a02fc03e9275013e05dc97b806b011d040617c92f706f20a1c035810105c60f0413b8344818305dc1ed820306260f8c1b18ab4813702fc0bb83db122e157c10f80d5032e0fe404d40b5872605e2053c125014e08ec199403b825a3efc04f803b016a030449e917b067627fa098c48b22e90306060803b240a185c28340c1816a00ec0968fbf0dfa0c944ab40b580760c7404f81c503fa15d43d487ab1ee61fdc05a86b30d6a3fbc2e080c122f604c471887231ece0a8c3a6865502ae0d5418882b8826315d43d48f73144e1a04113833d0c5203ac7018a2a818304b44a580b5807615d43d587f70e121ea47b981fd063a084410786b5055204c416886811ece054c1d1403b9f7e00ec501803b025a3efc04f8e9112ba29a48bd8a5f009a200435e86bb0c5202d4533852114de043c70140b58ce20eac17f80af2196429432580b50cd6017c52c843f0cf629ba01dc6fd013e00ec096894b14520bfc0608a310a4228e40f883f5143d0306096803b12961bf4514809f018249842a68a1e81830bfc04f83ab0a3e02bc24280c1062a0bfc1d581bb07ea288201dc12d007506ee05a822280771bf404f83ab0a3e082417f803b009a3dcc4008f67044e06240758141255e1aec35e867109ee18a40ef8ad680773a4437e831d013e0eac28f81c511de2b8c01d867103762b7c2908ae9044a1c4c38487f70422083c35986b5018605843318617046d08967b38227097a018a0ddc0af219606ec8b8403b844a44e401d86ba841326240268141041225fa060c0af214a2f0c17f83ab017e110418a80c123d600aa10ec639091603ac6558008825b087409686fd013e0eac15e8881145204bc9238a1f04121d6a128d2470eb615a41bb84db092e062c517421d825a1bf48e087070e12049404f83ab024208740058008843b3dcc67c8ac504130c4c2c2412d8dfa3efc0968a0283e31a1c205412d8d6e297a083cf67000e089a080c2f905c9027e18e80310dfa027c01482cf035a15bc080841313760ba401489bb056e0acc3b889e282030c7401886fd013e00a416781ad0aea1ea43d588010fee04048e386bb031219c40968307086e0a6204fc209063a00c40f8809f043a0944083831913ed0946104809f059e07c44dd831d00621bf42b7841300120acc49c83e306260e546779246843b0c7401886fd041215bc04f8413059e07c44dd82e90439088e352806d222108764dd82b3135a05044f1409f863a00c437e82090a3e0e9404f833f04a2088c0f882bd10ae2784097821d127104be92388d70b45027e0978441013e120a083c2ff020d0e96111831d0062082428f83a703e21bf40e789ab02822782111c209059e02a2104c31d00620b3c37e822303e2125410485750f561fdc3d48f73063a00c41688f670ce2062409683070d6a1acc21b85c113c60cf60fe85750f523dcc3d5868105a2089c7b3876d0c12178c33984f9077e36bc05c8488844707c418e80310dfa0b3c0168209867626d2083c0c11bd2036c0778107067907c618e80310446147c291852704120f541d285ed07ae0f6c1018ad700122bcc1f18313072a02d406d8f2f03e21a921ebc25104822b321eac2090446148c28f831d00620e940e585ed143e0e9c51c43a5859e148c451831d00620e9428f8a59074e29ba1d2c38924a60f548f892390eb61704304880107be1aea104c223074a15bc10443c385fe2daa1d3c395016a4452111c3a703fa15d439288b70f56) (ReplayFast.packedGroup 6 0x1cc03481210012057c17992470eb61d8c4008787221a1aec3fc88ff0ce2295c53283a111f6432a035c06d001201ac0728069013a49844b3897d02f2184c4c6406b80d201cc007895b12a604b44aa80d707a22544035861312b102fe151825c814f3fbc31087f523e23dcc1c181f480db01a4007806d017e2bdc3108b930c52029a05fc0bf01cb062c7f740bfa4c203d454a809d86962f3a036c07300d2003c5378a69149e035c0968195148901a60348073013a03944c480ed0aee136c1208ade80d30274004809301ca003c039809d131203b452f855f017e15dc2ba83a10916136c56f84b322f2054c3fa86b30cc6432c0348671170e2a2a034c3a1219601b414d8cc500d103b64c484950f521eac7b9880114be07f478982271ece1aec35e80eb01da18a42f181450eaa13e409741458c1618bc3a887d4825f380c00440f18ce218a41c182eb028903960728147038a05bc006c2f30d36187c0fe92470eb60e347b68f73044e03c47b3880110221aec35e812f0ca600320b7c0e5028e057e923875b1ee63d9c17981d31c61051e24580e503fa0274049855f001e051c00485310ad206641208497001600543ad87a90fea081c1f885770d6a1acc30b82ad0546441c7e1873d032e2eb419184450ef625ca0a3c09d01ca1254930817903320bb44b4897f0c26263a072c0e505e601cc0a38fc109b609045334147828e0394179809d00e600241bb84db14ce04b47148f6d14b219c433182a4828f01cc0078a4e81cb02740ba40d99116450c264816f005502760499313077a29fc0b7888b01b61e7c0a3809d0491024e039809301b2039452f80eb03f6003c11387131ee61c243fb821115564b0475686b481cb28a406cc15f01ca0364049415f82be01cc0d0931701ca06c41f941a182be039403981a103631d7438491c112b90686039815f01ca024c00781a1022a1b2435b83f312aa0bac131826f25a50686923895282bf0394049815f01b303ac11387131ee61d6c06c83f282bf024c03980eb01ca057c0d0819383261d749118a44834307ec0a882ed052a488c91688090eb61d7431688010e6e1d3435d82cb06be19640aa832a83271c2410787f703f64aa40c986b2832b153452c415f821e024a072c093034203ac113871910163dcc3ad87130fee09aa063c6bd0c5205fa053c305018e46ca049c0730126029c48c8a5f01ca47048e987070e123dcc400800b024e0022072c91901262622053c093123225140538129144d029e039809313fe003c5088919128a029c5048fe3052a3c4c079831f076e1c4c6f186450c860c2c399876b1436459c1ce80c32562373a053c6390fb2002493091bf1435024e07286b7123206c40ca80e5001e06ec05382eb0126057c10891f9080e0cb498e41bb9d2225d20d8c19501ca246400781b1014e0bb40dd896882bf1c1c3848f7310021eac0058f670d76057c2ba41bb801e06c405382eb0fb226640dd838302e61c8a0ddc093009a4abc4bf41b183320bb40a886390fb246fc4cc926112dd066671883f30eb63dcc40084971ece1aec2b4815f89ee2662053c1fb1c6248b41f980a702bd065648c817580e62572072c91900e606640ba80e5032a0bcc47681ba832b280499884d91b4505d60cc89191292003c4a08073127a05d426a89470a6e06c44cc812d12860e8411a80d7032a34520ccc1a11232066424a81bb85e638c4923875b1ee63d9c40086bb04a213dc00441a180e6280a0ccc9191295065628e893e82eb15dc7e081750f5210dc175893f09fe250a045c1fb0aee1eac3d987090eca022a0c9c3290b19062e31087f502a648120c2c8050e261eac35d81931ecd05e629080b282eb1c447e082c50e09041e1c6810682e72bfc27b847682bf1d6c3ae816b02ca001e7b987091ece089c108876d000d055e553818b1559054e7b98801024f06147b340f58a9a2b42053c09303fa488c17685150eb648b41088f7310020e340b58165018a3d9c11386bb09ee03d40fc90d2812707f404986c9014e1d6a057c0af17862eb48b940c788fa45ca050c30b070a40ba045c20f0116084204dd20b0039022e7e0912507e101ce0458245018e026c04580a100e60022050c0a11f7e049c9488449233a2b8a093c1291529031e0508fbf003a026c045899312d209144c481b9252210ca039d1db034614c40c18025802e05d411880248073222c01c819900e6031a01cc3e7052e19240b780390a8e057a050c3410115026e050808b824e022c5d4809b0d6e47048e891d30e0e136c28f8801016b076456f409b824e3efc00e808b175207ec17389691312488c14a80930eba1cf44bf830907ca2d3a045c12705ce026c7df80b502a600241f0929102b247048e891d30e0e136c28f8801221a2b440458acc82a70074545829523821c3438383090616200456286bb03420f941d090da816b3efc00e812703f60b9c4b480b51331026e09382e700121adc0a9801d024e07ec173896924460bb414a809b0eb61d340d083e523ba0e8439b83b482a7049c35b82e7001e25dc09691e512fd049e173894b024e2ea45148375248e1d6c40086bd0c520a9c51884db06ed049e173894b001e285451c812714523efc50682ef2522287c886880525fe0c0c60a412794720b9c4a5800f142a0dd4179812d248e287c3ad81a10742200439b86bb0d7a)) (q (ReplayFast.packedGroup 6 0xb4c31489e9259a26aa04ac00d1271018e03889371252034c4994033812a048401880a900660024006809113e61fe413d806281530254090800d015200244f48f8105e210343ad8e3109b6200428f81d913e102a6018801d012a00344f4812d05e227847148e311eda19c428f866304250256018800d01fe24e2019cba901d900c60918033012a00340188071026a293c501912f02be1c2453787ab015215d209aca4f026a01c409b8a5e824701b4019c095024601c40b688b702a22a6c00587090fee44bc35a80331419048e04a800d0062048c0a38071116e05a455e8569092e1ea42d0857482d3082c0068181116e072c2b7912f02d21c2436a8069001606340e8841315ae0e6c7054147801a00c44eb800300e207f400689f7001615a424b8336824702540068031028e01c409188b7147215a4120849714621ea4272412380e204d4025861702461ad45cf8aaa824722dc09186b505022ba20a3c003001a26ac038800d026a012c30b86b50fee2e7c00589ea812b02545229181028d057e4dd8261149d051e0068031012a051c0c1815f02f2002405491d282f31adc0bc41839256254c9658956828f051c04a8a0282f326d41308a4882bf01cc0ac89b8828f02541018147001a057c2af81790012025412081750486108a0bcc095028e00344dd86f90f661d947c08a5f02df1b0c1b6415f80e646744dc4147812a2572092c275128902d63048667079502560a3815f016a054404a8a0d024a2a2c0068181139205a43618e1c816b057c0a38f1314aa0fdc38c851f09b6202c006816f001220448c080b482df3c4c3898709116e47044d5414782be051c0b7800d139222ec45b8009048204cc26d8a9282df057c0a3855f04063c4c38c880b0d7a18a4006816f001205d62458569095a4b741344173854e27c20b7c0f3227219c47898719101644344088a55116e27a428f850513c1051e039814702db00344e44147801a051a0afc153001a057c4cc802d04820dca0afc00d116e24e20a9c00d00e624e20a3c073093a27ca0a1c00d005104de0198122826b45fc0384127813e24ba012d1db0306068c012410b873606d41dd914081cb043c3ec405d81d6017204dc6390afe043c3f840038006039404d8099116e293a04dc07101360396001852300e215d43d587f70d6a185c02580030a4615d43d587f70d6a185c072810b0d860a0a085c5230aea1ecc3b28261116e2f4c4ff40e5964e000c29185750f661d9413080a197a628a204ec0f92471000e1b88002808707ec4028801066d000e006809f13ae00344f480030086027417f8071092a04b405080b302a61d6c3fa83f107e61ad43598617064604da050c071001a027c4d982ff04c60e7c144801f175a22aa04ec071001a01b44e48b9f011700cc35a40438006010c036808b07a64b242ba812725aa05ca045c12d00e2125400689a302f20b544d3406d801a26ea021c00d0006010c04e89c8808700340c9899c800703fc006809f00e213bc04582ff02161e443df814d029606ac29e85490312010c06180a122f2000c03686e3100a1d7415683f30691022e006808b134a270c0fd930101c9022e0388495001a04840968467011604d491184d30eb61d742908801041a137435d86bd018a1e2c278862b0ea6479a09ac4ef001a4c040a340ff80a201c2050c9a50142268a072c9dd0aae0d22038c37101ca003403989e9001a00a403989f700e202740068073139101c61b8800d00e626ec0388305028501c6038800d00e6267474889b881a703fc1e981350aed01c6182800d013e01cc03880d313423a444ea40d382160f9c006802900e6034c0af857f0c7215b4115825522ea0624243875f02de05b48df89de82db07ec964816d084e1aea0b7c019134501c6006807300e20c320afc9e71d22269209ac6e9026a3c9a038c00d005201cc0868841260202f40a58071018612ec0a386f10c5200a403986bd100a1c2410889ad134a04b44d141479396270c09689c081cb0034014810f0afe18e426680e5176d050e0068029021a21045a180bd26020ee421a821b0ace01da09dcfc90a8104d60fd8135057e1c1c3fa929e826b0c841919216825f0bb415a40f580520792076c3d90269039617b8570817f147c22f40af82120692053c15114f902660e2809e80630c740184095863a0262049c49505b501ce0e281ac80db1c243fb821110aa1ad2035c2fd073100361d6800c80d32f7c2ba400d801a01cc034806b1fde1fd4400806d0a620f4426a84d903b22612036cfef0ffa1e1c3fa88011ee600240948575024e255a035c069001a003c1e884d5015e2b7a034c00d00d22b8a02ec62905c1003602e800d06ca01aa02ec05d001a01ac039806d0b16488c364809303521a1c09d8f3912a1024e79c895480db01cc007806c80bb0034035809300ba14c47f786211a2a029c3fa91f105d63dcc1c18f67044e062407581f7029602540a1405d80d614c402e80ad25d90176039806b001a024c05f8531033a06a40d3812b1fde035c3ff87650d92017451f40bf81ae054408791b8801b01a405f807300d629a427781c5001a264a05fc06900d601cc53480e5121a03b41c283f1017e1d72076c53115a206a42aa40bf8fee1ad40fe830b25fe02fc39e40e5801e2ada053cfef014e1ff428f81e280db3ce44a9406b80d6) (ReplayFast.packedGroup 6 0xcc50b800d134201cc4a0801d09b618e41538a128067001c010800d134201cc00e88b7241627f2014c00d000e00b401480330d6e01cc003801d23a647040cf920b0a461c1c0ab8a48805300b4006802880671adc4e8402d800e008450a4029800e049c4b881cb0076254a003c02d003a0bfc0148071000e0394001800d0ade27dc89792cb0e1e104c3ff86c306d500a6003802d0066149c038800d0042007401480428067003404a402d800e0034031803300d200b4004801d00da4b2c8c0809280db067c31c8172805b13bc291801d0ade00b484f806d082501a6019800d003a24e489792cb0e1e1ffc35a861700d22622019c063001a001c01080330012090404a85271461025601089aa806700840194063801a0074039806302a6056435b909f13ce01b630b80698c721b0c0c3406380e6008449481291351010e51c80338a4626aa016c6b7127100a61b78a30800f00740198029000e00b40fd85750f521eac384912f00860bec031830b0d021d3431482930e0601b2031c00d1366000c5e489e2808715d43d58709225e0034954872313d100b6019801d005a0bec90286810c2e18a4326402d801a00a4016802100c615d2016c021134a010c3914007805200cc090800700d2008439288b7005a2882034c121000e0034010801d134615d434091c90f5210dc31480eb066626941499128800f07f400e82bd00d215d40b581650f52001c3d540298066048400e82bd005207ec2ba87a90f561c248978211041e05ac0b28091012a2c9c0364095803a0af409081fb0f521eac3848211041e05ac0b28091225e003404a8003081e0f4c4f5409587a626d2048cf73020d00a6019802901222c9c0108a0281230074019802905f60e6c9578b688053003401480950ae900b60168070806700cc01085750f661d940488a1f0d921a040068629012a034c90240958042018c4d24091804215d43d587090122083c00691c108f50246010801d005210f45144043871610c2019c00d004215d43d58709041e474c23d402980660072010c043012a00840148099149e00740108073116e0242028c48b207900a600e802100e6482c01480210716007491c862923e20f0c014802100a207141c587230486148c16f807280a30074010802907160fc43ad88010bda21ec04f805105fe031c56b409f8052008400e807310f60246018800880a300a4010838b247218a40398105260d00c6101803080530244010802900a2024e0908523001201cc0e281ce80a300840148073003a01449058a5e80a304840e2809300e60074059821d239100a60148989004201cc00e81c50ade03942094029804201cc90286170096007401080290c7622dc4bd801912ad0086006809f13ae01440908203003a02a40108009006318e40184021801a0084050812d13c102a60508021001a0144090801d057a050c004812d1092277c26c87f90e0a15143d586770ce61fdc35980b50d69028600e800d257227a2010c00d00a2048400e8351014202a426c80ed001203d43438021241626ea010c4db003a0af407e80210d6615d400086650a521e6c3f1867d0b2a03c2076c051001a028405484d9003a03b407f920b00d903fe02880a1003a0af40fe81850eda03c6179825c81db007415e885305e6491c7b6869b1c521d6c33386650c3619dc40083b10b5e1af2054c01d1f82151438282eb0ce218a412f40a1803a0bd405440959f7e0072048c4810039014604a804380e200742af80db021e3f1407282ff0c72026c0be814880671c8c1688e3101e21a02014c01d0c72080c0068999005200c62b48e030236028200ec0330062007402881c5008603b45938009012244bc38487ab0aea07bc13f4091812200cc50640ed80a202440198031003a2a2c9658a0c808701440218091806201440398091001a03fc019801d15160e2c391852304fe07bc0044051801a00cc4e44043806600c400e8261141900ce028803300e600c4048804302420074091851f0a46149c00480ed03f644bc383880103b21b0c085829521fe2b32076c52701da01ca091c0510aea1a043d586290fee1ad4069c617103901460198043024201440398031003a018c11f86f90012034c35b80ed848228c2031c7ab00c61eca028c03300a2010c11f812100e600c400e86f90012032431486bd101a1d945e980d383de2b7a064c56d040a43ec22280a080a31ea440086bd0c5200c401980730abe15b40218121040a1dac08c80a100a20022050d0f90abe122c2568207088615640cb84e7019101463d488010d7a18a40198073006215b487c876b01d600743d9876517a61eac3fb873700860c74277863b158a1ad430b829505de3f0c1658bad049e09541cf828c808700cc03981c500620074245804301222c9c0288999129644bc383870910021eac35e85750c5249a41b940518066010c0b786f8808700cc0398031003a014402182d30c521af4402880d00c71c243b2912f0141010e0288033038a00c400e804304c2148c0924051806601cc0e28031003a014403180438012010c0f7837280c700c40198073003a0144291804384ea2622019c0d300c600c400e80330d86474c02192110a3e2e9c35d4033801a00cc4d540d380c600c4593809480c700cc031800d01521adc4d540a9801a27a2031c033006200740068063012a))) (q (q (ReplayFast.packedGroup 6 0x1862ad848b0af5017e0438e910169016e2f390f0803f3efc00f404587120e2c082401f804a0114066801f00c2024c5e080ab000e048401d838b0131011600f855f091607bc2b58205002a032410385590c6218d4273805f00b6011403d4099800e0fb43ae873301e6080407e401fa3be01e400f80fd013a009400f80cd01ea024c1c3809907c2032c0f780308197032c897870b0dea135c04481391cd6076a00fc01f01320c0c820401f8132018490583e10ad603847de80e91c0619041d7801e81d30264262885081c3038427390f90c8218fc1ff8401077619fc289869d0cc1038631284a300bd027603080aa8127003c1828093001e2c9c04cc00700c2009405580f7259601e2049c10d108205ec0a5406180e600940498061024a03940664061812601cc0868b5f164e001c03083830712042c18283e70c72478c1ad823280c3024c030920b01e50186039810d060a052c039830501262c9c0038061021a030c03583e7236218e48f183c9077a0ea4910406b823e01aa049c2bd00e601845938007021a2d7c18e8025013a0a540708099057a2c9c911875b0eba20043a687090fee17ac074814522ba03e404940e98472083c10886b50d6605540b385c10caa03a439f861b072d03a68ae862b018a095a04cc0cd01320b4c447804c81c301cc5938007004a01840868b5f057a027407d92230eba1fdc35986b50b821954911875b0e6e08f418e80e10c5a18ac1ab409d964e07ec0748107028a0e2404e809281f71d3410a40e185da0b32039c029001d011621284a4804b14c483191db0766068c29881f703e6011408980e109d2070c26280fb02320094981841d23b209c48ef9237175204cc04a807300d6021c08382f1070a188c60d8e7b1d5e1d6c16390fe8267476c1d981a30a6207cc07d816123be48dc5d4816900ba04cc3494169a606003c1d981a30a6207cc0b081691752001a0b4c9091f0103a6074809882cb1d641f7415f82b211546c3415982a6055c23584531af9055e237846d06cd054e1c08c1108e2116c7ae40e980ae0332015c0e9258600aa0a8c55b1f8505265e381c717e9051e182828e828b01ac06b80948287173432840038006163a09fc00325c5033600180cc826f000c86b413580064baa099c00325bd04b60018ada8253000c4de41278006291a092c0031399048e00189208237000c57e410b80062a1a083c003144504160018aa48203000c56a40ff80062b2207ec00315f103de00189f881eb000c56c40f380062a72078c00315f503b60018aec81d7000c50240d9800629b2069c00314b503060018a52817f000c53140b9800627b205bc00315cd02d60018aba8167000c4ed40ab80062afa054c003158102960018aae8143000c4fd409f8006279204cc003135d02560018a2c8127000c51b40878006286203cc003147501ce001894e80e3000c26f406d80062a62035c003141d01a60018a9e80bb000c54740518d561ab402d404180ea111a018c00315e900b60018ac1005a294a013c1fb009a3a447b988011ece089c35d86bd0cee13e43c080b902890036018800d001214c40138006806300c400680090a62009a018c00d001214c401280410abe122c0068009048215a42988203006205d400a8051040e139c0468b71032e111484e83b325c9010600680090a620174020924680bb000c79c8a6c808315a43ad8f731002010435d86bd044e2e94287805c80c7029405f8063078e118c7ab406388de1fba01dc03b0087000c914403b8006262c176896c80733ef403c8fc8804f158c0ea4021800603cc46083cd153100360068fbf004246446f580f70452009c1d5800d018205dc1ed928720f60402013c3ab062e4922010d18f000600840068fbf14a625e4013802da4c22a92013c00300d62abc9238f390eb6009c55d4021801a2dec0018021005a003401d80430072018c52d838505e63df2031c003005a008428b8ad88087010c7df800314b60b6453640438006145c79c8ad48077000c010802d001a260c185838505b2265c01c92e712bd00ce1798f971fdd00b60018021001a00b4573803914c6000c564830b0c724b9c1b4838304aa0be400f864a805b000c16c8ac8804f0e841f188010d7619c40cd92fd032e0362010c00d07420be42758263004e099a006d18f0006003401080a712da00a600180aa80430eb4019802900420eac6f59191018600ec05b802d24d61aca01dc00313160b0c4cb4021800600a4006802112f100a60018033001a00a4055800312be49844c1403384f64a44001800d00520f6c0bb8ab50cc602ac001895f1676262a014c00312f2294c4088aae804346741a08aba801b0034010855d027d00860018a9d004200a4007800d06820bc406a802d8006467456a4029800600341228aea80434a44006d177001a00760018a70801b45dc0018a9d001a20448c7800f8006266a006d17700174604003caeb0007003c005800309a20072001c00b003a00345e4800b0006001c55e400d803a002c0388007001a00b400180e514a227640e58aac8017007401d8073241600cc010819f00520fac0068043010e00ec0398007003a002c1c78a4a801700cc01091c10e1200a41f5800d0086002c0434043804200ec019852323a500ee006800713ad00ce0038976804300740038021057a21ac09980070042) (ReplayFast.packedGroup 6 0x71404a838b00320302012c0cf01b1008606c801902010076035805c8033045409092b3001b01cc05580070042003400e800f01ee4b2c03c838b247200641cf84770c5203cc338803302ca03f430b855f252a441c08c811301ba00aa010c01d000e03d4364875b10024434064400d801a003c0168073003a0084052810501c20fca010c007001a003c016801d01ea0354012400d8042003c0068079000e3da40794021a3ca0076039800f0042007403c8123000e02ac96580f7005a02ec34d80fd0c2e03a2010c007001e003408e800f004203da053c16f0235023e17680a681170c1405882908113355c0b98d5e8103384470a81451a8901c6040807102ea05cc6b740819e9635b40188f4e80e335ac0a28f4c80db05d475e40679cae05d47274059a44e0fca01fc0891ab500f601e81c50d82031a01ec067042e071401e847b010205dc6c2403d860a1422011c023007a3af40a38ec6807b05cc0af8eb6806b0c141ed8313072a49d401a803d068e4184398803f04ee0164222806d0a2100f693a866d03fe46f4047810300e203bc01e4071a4ea19b40ff808f02060e541898071088a038a038c68700e206dc08481b280e30e5418980e2806b1a1c2b48439126214bc0db81af0bfe144c09581030a7e00d2036c12b049a160c14e879e80b30f6c18980fb068e4184398803f04ee03e201fc687218244740db843b02561e7a014c073060a00a40348b9f01ae022c078402987c6043c2bf863923c609b48898110802304cc0088073060a00a418e835100f200dc1768069004e049a01bc07903f6013474883f31eda1a6c3ae8709041e0844154874d02aa195439d878900e23a52008c073005204cc18e80790a3215a41828e91009a00443ae9223024e125c036401183f60e3474883510e121fdc10782110d661ad40b08037018a0ac4154866316fe00f4730874d0636055432a873b0da61da43c48011007e01c402c8f471fba1754081822c82674c040394115a602003a074c07907e61d6c3ae8709094e0842065c54122e6015604c805500c5011602280950171008e7618eb902ae3b4200bc023002e0dea05acfc516e240240a74095808a03fc1c380a4810f16ac3978ce4805b0f14003813305e6003404a8181017e00b41d082eb255e0a82016c02d0302001c0908073001a007405a8087020a0f3c1d9923301d102d603c80f5079e154c33885b2805b14dc1e285350059022676880311d71010e147829100772edc044402d824201cc01682eb0076032c1d992d30a622edc1318159016a061c6aa402d824214d42988181030601cc0f681e700860454137802c822b04840c0807305d6045495b802d81ea00b40c3c385000d060e0f6818306fe3a94755815f1d4d060e090800903ce07b4716800109f6060c12781859d563a8c0b98ea6830714d40908ecd00e607b40f486991c1e3a94764832f015506068b682eb22a23efc021417f885a054a0acc08305223c540bf8ebd02b23b1a0bfc16d00623ada02dc60900b6179c16487d682fb09f404c411d808e460452f4047803a05f44dd86c1023a29a40bf804714de0fcc2a78e290eb61d7452c867110021fdc1cf86a30d7a198c90f411d823a3ce44ae417f823a0bcc4ae417d87d604744ae800d140604744ae82f302f9047600e817f0d8e04720bfc301023b297c0bf811d14d105fe00e86c1230a3a44501411d803a047452286c1230a280c12d833882fb3a44534801d082e0fca0bdc0d90372049a0bcc5f10df505ae0c8816f03b9054e0b58ec71dba054c75e416b82f605ac0bc8eb682f73b140ab8eba806311a4018417988ca00c20bbc4d7006105d6231803082e71184018416f8a4a00c20b6c45d006105ae22c803082d3115c018415f88aa00c20acc4510061055e227803082a711340184147889600c20a2c46f006100ae1f2802a827f118429540eb860a0b72032c0b1028d016e032805a801b048400640bb90220f32059c0c102524b2c0754045808a02ca044cf1501f10206044803080ab02ec04085d50a3609cc02a814d001d01562ea80551e2a159481984750b0102ee09f84bf04e63c5428582731e2a020479580bb098611d42c0800e827f09cc3e940bb8ab612ac285800e8103175428d82731e52048409f901d00aa04fc0a284ab010202ec0888bac828b048481d413f84e6175428d834c80c7018c2428030827317348044131818e083a08ec5650261037e78181bf01bd041e05b8389020e3a4408040b3813e0e1405940998906026401840f988fe124c018403587b60e42018c03123022b7a018c035146245dc01840358d6e03e4018803512b204e44c685b50eb6488c13c8964806b03e4018803514623a444c6811d04b60ce44b24035806a00c2070c0e10eb503e607c8030827318845c983530d35031e07b813f015500860108029018e18e42f6810505f205fa063c1210716031c5d780090ad20fec3ad84971e7203f2063c2eb004217b45e9875b1002031c07a4021804204ce17880f2804304cc1c5812107f62ebc3ad80091ee620042b4822705760082099c0291022029a07dcf15186d03e636083050b9e2e5c14140e986621aca070c801221a009205bc0951d2202da012c0250011032e17980a48193007c00440b585e603fa04ec0b1017902660a9815902ae057c6bd4093814641ca03dcfef0169)) (q (ReplayFast.packedGroup 6 0x843234039801a01242d88503066a166c00e802b02f22f8c03f8f07004e00e4323405380a600340138e5902e63972029c0071c5d01260038023801a008a01ec03d1a9500ee02a8e53028a3942003c027000e009c00e800d00b60124029802f0075016e013800d005e10a202cc305051100f66a7815f1a9900ee0668615007a0202018c03b00ce00c40a28e4a80af00fc0a2806c80ab05a40b68e5680a3357c0af8d58809f13ec6bc4043860a010a026d12d0c9d012e001848b003e1404023c00f006e013c216859d0b360d3c2764045873e06fa01dcd4d1a9205cc6a74039a41a189c3078560804b009c012400382a2000a00bc017000500de0308002806b07840014033a0a6000a017c91f000500b67e68002805714b400140298aca000a013c6c1000500962c38002804315f4001401f8ab6000a00ec5350005006600c80750039006600187e700323f3400e813d225a2fc200ec0030ab63f1409e90528033000c2ad8305049e414c09e80b48023004400c8d8302e6362200cc03102ea3d8a008cf591aee05147aa400f97da000a006c5330005002e8358002800f4614001c00d001e004428c800b001a003c00e80070c2e000c12581248007000c0058d23000d000e00580070c2e1a6c00c800b001a003c003861703921f2c03c838b0022023c001818f006a00a200cc00b000e185c34d80031ece346c389400380060bb4093401180160fac00c4007801a003c14186c3000e0034007801d00060084094801f05061b0c00c83050c9618e40088035009600ac0bd40118d860064001801101650086006800f050600743618019003e1a1c1cf83050c9618a435e88050e1249140c491ab004201e400881308043003400783050c96007414186c30c52006400f8687073e1af49228189100a1fdc406876507e646ac01a804b01e6033427e807a803f00340078283003a1b0c182864b0c52007c00c86390042003400783050c9618a435e880d0eca000c911812680431af4405880d10021c643b28021009a01e2010c00d001e012c0668b5d17a600a4054401f800602fc05c80ed031e491200ec0ad003a14c4065401d815a007c2a040198042080c006801d001e00640018305004a033401383a907b600b41f4802f0c9618d42678d69011a3cac043829f01d649d4001800d026e06f405385391caa396c6ca813f1c9900be006800f060a0d6c31f920d172a014401c862700ca0a3c2488611012e158408184f4805b00340078305021e18e4017807c804f006401280cd00060114003811d0bda096408040258042003400e800f0096157c06d86251f8a015c5d68025005a009c06d855f1f8a0c1434f9009052100b6072809a804f2eb4006800f060a009c0519162804f0a2c7de8098804b0c14058808b23fa2c8c34f8fbd02f90086003801900f2009c01092cb004a0ea40554027800602e40948141013d0096003800300f200340078305004a0e24069804d006e0bb424b80270ad204b2012c00d001e0c1474791f1055e047a010c079000604d4006800f060a033408380b725961a4c08f83f100be058c0b380250eb60ea4048815b1d1d0076003801d0042006407b80030bda011a010c0190006034c010810b05da488c02c875b0ae604da010c00d05ae003a00ec003001a003c003802101a600745cf82d7021500860038019019a0e24001800d001e17b416b817a803b3fbc0804019803200340078305003a4b4c00fd17300aa14dc01d401d801a02b40074019801a003c298817100320394057813a80330034007853102e215a400c801d00723ef46e0909d097100760068541001d006608b8531060a18e405684e300c5000e006800f0006006418280bd03ce210200cc0190006007c29c4019801a003c182801d2296000c00c802d006601e4010810d171100ce7df830500ae0ea41ad80b108f233ac21780f8805b003400780191f7e0c141c180b106b2019423c814d1b82164407c4021823e001a001c00307520072001c01d001a003c00c8fbf060a0d6c0018fbd0132025c0588fc90b3605fa001c00d001e0074016801904423efc1828065051e02b404b8033003e001c086856d00060e24096810b02de035c4a68021225a38ca001c0191f7e049400185428067007c006800f003a00b400c830505120a3c05682471f7e00cc05080ed025a01a492982ed025e1d6c0868f3b1bf6016c8ae4033801a003c00e802d00320c1414780ad010601947df803301fe042c04f816f1e8500ce33d910d08ee201c05c808502d500b61828f6e803b007c006800f060a0274016800d001e460400c830500660074035804500ba1082035c01d001a003c18280ad008501767558ea7028a05cc0af8d551d463a94051813d0be215b43b5842a803b0ecc1c18033001a003c00c91811f7e0c140868b43108218d406880770976052c1dc90c50de2030c10d801c806700b4006800f003200cc1d9810d108215b437d81bf004638cc2154033801a003c1828fbf003235a4016809304a500b6006800f00323efc182859b005a35a42ea810d1082159c019402d801a003c182809d0766166c006800f060a00b434f8143108200ce37d8022805b003400780190b3608141828015005a04345a188410ada01dc068901902960ee48628f0302ba42cc10d80e6805b054c0208062801b4604090800c8057) (q (ReplayFast.packedGroup 4 0xc34f800d000a0004003805102d205147634007801a00ac00380128003002c00680030d3e0014000802f0d9d001614281390ca10006006808100061a7c34b800d005600740028651060a00240008019002e0e7c01a842901be003a000c01f0002004c00880150095007e59881c717ed005e001802b003a0112000c001002e071c0274005801a12a4002401b807e015c0444019800600ac00e9116802f00ec01e401599c22f8c0a4401180262cc45978046801700740668007803e0016001869f0015000e00a8007001a00ac00e801901f22edc00280310072000a002cbe30b62140c1468005006d000e010800d0056001c00c80f9176e005400f828d000a000c014802d0916005c00d81eb045d000e101800d0056001c00c80f9176e0a3c175828d000a00c400e8071002a46640168003006e1e9c30b802700220df41ae869b13b9009e015868f0e62197a010c00d0056010c00cc01900ea005403780328033007400a8007001a00ac010801924c9008600a801f000e3f1200ac007001a00ac00e80cd00922edc00a8053004e008401c910b00ea010435185a50b3619bc02c8185039201547064059a1860d0c02c40559dd605cc76d403980e207340448d5a804f009c0054015801a015400a803880ab00340248335241a0034015804902f2) (ReplayFast.packedGroup 0 0x250056003400080030d3e001400d828500ea0132002c0230003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32039 : (runProg 6 (evenMask 217) (s32039,get4 s32039 0) p32039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h16 h22 h31 h42 h46 h47 h56 h62 h63 h64 h80 h84 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s32039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z5064,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1657 u80 80),Z6276,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7173 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4161 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1027 84),Z5523,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1868 u116 116),(R Z6418 u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u124 Z3029 124),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z329,Z4555,Z329,Z329⟩,⟨(R u84 Z1244 84),Z5926,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2217,(R Z6578 u116 116),Z2217,Z2217⟩,⟨Z3430,Z7494,Z3430,Z3430⟩⟩,⟨⟨(R Z508 u106 106),Z4843,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1412,(R (R Z6110 u16 16) u80 80),Z1412,Z1412⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6857 u104 104) u116 116),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,Z5132,Z724,Z724⟩,⟨Z1751,(R (R Z6309 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u62 (R u22 Z2754 22) 62),Z7203,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z178,Z4219,Z178,Z178⟩,⟨(R u22 Z1098 22),Z5588,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1946 u46 46),Z6456,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z353,(R (R Z4653 u42 42) u106 106),Z353,Z353⟩,⟨Z1310,Z5984,Z1310,Z1310⟩,⟨Z2247,(R Z6624 u104 104),Z2247,Z2247⟩,⟨Z3495,Z7520,Z3495,Z3495⟩⟩,⟨⟨Z544,Z4908,Z544,Z544⟩,⟨(R u124 Z1449 124),(R Z6148 u116 116),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2510 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5224,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R (R Z6336 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u120 Z2870 120),Z7313,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z244,Z4401,Z244,Z244⟩,⟨Z1154,Z5638,Z1154,Z1154⟩,⟨(R u103 Z2020 103),Z6494,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z385,Z4755,Z385,Z385⟩,⟨Z1352,Z6024,Z1352,Z1352⟩,⟨(R u109 Z2315 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3561,Z7633,Z3561,Z3561⟩⟩,⟨⟨Z563,Z4967,Z563,Z563⟩,⟨(R u93 Z1489 93),Z6196,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),Z6956,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4122,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z960 u20 20),Z5262,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,Z6366,Z1830,Z1830⟩,⟨Z2942,(R (R Z7399 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z295,Z4496,Z295,Z295⟩,⟨Z1196,Z5711,Z1196,Z1196⟩,⟨(R (R Z2055 u39 39) u56 56),Z6542,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3351,(R (R Z7470 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z459,Z4813,Z459,Z459⟩,⟨Z1376,Z6068,Z1376,Z1376⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z6788 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3617,(R (R Z7797 u104 104) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z594,(R (R Z4995 u42 42) u106 106),Z594,Z594⟩,⟨(R u93 Z1582 93),Z6240,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3884,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5104,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6288,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z159,Z4169,Z159,Z159⟩,⟨(R (R u84 Z1037 84) u116 116),Z5533,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R Z1894 u39 39),(R Z6425 u116 116),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3041,(R (R Z7420 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4564 u42 42) u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1254,Z5956,Z1254,Z1254⟩,⟨Z2224,Z6590,Z2224,Z2224⟩,⟨Z3452,(R Z7500 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z512,(R (R Z4852 u42 42) u106 106),Z512,Z512⟩,⟨Z1419,Z6120,Z1419,Z1419⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6872 u116 116),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,(R (R Z5141 u42 42) u106 106),Z767,Z767⟩,⟨(R Z1760 u106 106),(R (R Z6314 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2787,Z7227,Z2787,Z2787⟩⟩,⟨⟨Z182,Z4229,Z182,Z182⟩,⟨(R u22 Z1105 22),Z5599,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1967,(R Z6464 u104 104),Z1967,Z1967⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7437 u16 16) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z359,Z4733,Z359,Z359⟩,⟨Z1317,Z5992,Z1317,Z1317⟩,⟨(R (R Z2266 u42 42) u60 60),Z6640,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3501,Z7532,Z3501,Z3501⟩⟩,⟨⟨Z548,Z4912,Z548,Z548⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6158,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u113 Z2514 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z907 u20 20),Z5236,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,(R (R Z6342 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u120 (R Z2888 u116 116) 120),Z7323,(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨(R u22 Z261 22),Z4425,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1167,Z5658,Z1167,Z1167⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6504 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z3317,(R (R Z7458 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z402 u104 104),Z4759,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1356,Z6038,Z1356,Z1356⟩,⟨(R u109 Z2319 109),Z6769,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3582,Z7669,Z3582,Z3582⟩⟩,⟨⟨Z568,(R (R Z4972 u42 42) u106 106),Z568,Z568⟩,⟨(R u93 Z1493 93),(R Z6204 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z970 84),(R (R Z5278 u42 42) u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1834,(R Z6380 u116 116),Z1834,Z1834⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z299 u86 86),Z4518,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1200,(R (R Z5732 u42 42) u106 106),Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z6552,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3359,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z471,(R (R Z4819 u42 42) u106 106),Z471,Z471⟩,⟨(R Z1386 u31 31),Z6076,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6809,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3632⟩,⟨⟨Z606,(R (R Z5005 u42 42) u106 106),Z606,Z606⟩,⟨(R Z1604 u127 127),Z6248,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2589 49),Z7085,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3973,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z5116,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2714 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4202,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1041 84) u116 116),Z5542,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6434,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z3082 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z340,(R (R Z4595 u42 42) u106 106),Z340,Z340⟩,⟨Z1278,Z5968,Z1278,Z1278⟩,⟨Z2235,(R Z6602 u104 104),Z2235,Z2235⟩,⟨Z3460,(R Z7506 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z522,Z4862,Z522,Z522⟩,⟨(R u84 Z1441 84),Z6130,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2496 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),(R (R Z5150 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,(R (R Z6321 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u84 Z186 84),Z4370,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u22 Z1114 22),Z5608,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1971 u104 104),(R Z6472 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z366,Z4739,Z366,Z366⟩,⟨Z1327,(R Z6000 u104 104),Z1327,Z1327⟩,⟨(R u124 Z2278 124),(R Z6660 u116 116),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3527,Z7550,Z3527,Z3527⟩⟩,⟨⟨Z555,Z4923,Z555,Z555⟩,⟨(R u124 Z1458 124),(R (R Z6173 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2518 113),Z6947,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z929,Z5241,Z929,Z929⟩,⟨Z1822,Z6350,Z1822,Z1822⟩,⟨(R u120 (R (R Z2892 u104 104) u116 116) 120),(R Z7362 u104 104),(R u120 (R (R Z2892 u104 104) u116 116) 120),(R u120 (R (R Z2892 u104 104) u116 116) 120)⟩⟩,⟨⟨Z275,(R (R Z4442 u42 42) u106 106),Z275,Z275⟩,⟨Z1180,(R (R Z5673 u42 42) u106 106),Z1180,Z1180⟩,⟨(R (R u103 Z2028 103) u104 104),Z6520,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3321,(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z406,Z4770,Z406,Z406⟩,⟨Z1360,Z6048,Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3593,(R Z7741 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z575,Z4980,Z575,Z575⟩,⟨(R u93 Z1497 93),Z6216,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2556 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4143,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,(R (R Z5293 u42 42) u106 106),Z988,Z988⟩,⟨Z1838,Z6396,Z1838,Z1838⟩,⟨Z2999,(R (R Z7407 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z305,(R (R Z4526 u42 42) u106 106),Z305,Z305⟩,⟨Z1209,Z5755,Z1209,Z1209⟩,⟨Z2192,Z6560,Z2192,Z2192⟩,⟨Z3392,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z488,Z4827,Z488,Z488⟩,⟨Z1403,Z6086,Z1403,Z1403⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z6840 u104 104),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3641⟩,⟨⟨(R Z613 u80 80),(R (R Z5014 u42 42) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z6258,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2613 113),Z7092,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z5122,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1735,(R (R Z6304 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u62 Z2742 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z174,Z4214,Z174,Z174⟩,⟨(R u93 Z1082 93),Z5554,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6442,Z1937,Z1937⟩,⟨(R u124 Z3090 124),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4604,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),Z5974,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,(R Z6612 u104 104),Z2239,Z2239⟩,⟨Z3465,Z7513,Z3465,Z3465⟩⟩,⟨⟨Z539,(R (R Z4883 u42 42) u106 106),Z539,Z539⟩,⟨Z1445,(R Z6138 u104 104),Z1445,Z1445⟩,⟨(R u49 Z2505 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4023 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5172 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1796 103),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7308,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4385,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u22 Z1120 22) u30 30),Z5619,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R Z1976 u104 104),Z6482,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4744 u42 42) u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1348,Z6012,Z1348,Z1348⟩,⟨(R Z2290 u106 106),Z6680,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3540,(R (R Z7556 u64 64) u116 116),Z3540,Z3540⟩⟩,⟨⟨Z559,Z4928,Z559,Z559⟩,⟨(R u93 Z1484 93),Z6184,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2523 49),Z6952,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3769⟩⟩,⟨⟨⟨Z88,(R (R Z4094 u42 42) u106 106),Z88,Z88⟩,⟨Z954,(R (R Z5251 u42 42) u106 106),Z954,Z954⟩,⟨Z1826,Z6358,Z1826,Z1826⟩,⟨(R u49 Z2908 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z286,Z4478,Z286,Z286⟩,⟨Z1190,(R (R Z5688 u42 42) u106 106),Z1190,Z1190⟩,⟨Z2045,Z6536,Z2045,Z2045⟩,⟨Z3328,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z434 65),Z4774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z6056,Z1368,Z1368⟩,⟨(R u109 Z2328 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3613,(R Z7757 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z585,Z4985,Z585,Z585⟩,⟨(R u93 Z1529 93),(R (R Z6233 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2575,(R (R (R Z7076 u16 16) u80 80) u116 116),Z2575,Z2575⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4151,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1020 84),Z5512,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1853,Z6410,Z1853,Z1853⟩,⟨(R u63 Z3017 63),(R (R Z7411 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R Z322 u39 39),Z4534,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z5797 u42 42) u106 106),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2205,(R Z6570 u104 104),Z2205,Z2205⟩,⟨Z3417,Z7489,Z3417,Z3417⟩⟩,⟨⟨Z499,Z4833,Z499,Z499⟩,⟨Z1408,Z6094,Z1408,Z1408⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6848 u104 104),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R Z617 u80 80),(R (R Z5037 u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1653 u80 80),Z6266,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2617 113),Z7100,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5066 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1658 u80 80),Z6280,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7174,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z141,(R (R Z4162 u42 42) u106 106),Z141,Z141⟩,⟨(R u84 Z1029 84),(R (R Z5525 u42 42) u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6420 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u124 Z3033 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4556,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5938,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2219,(R Z6580 u116 116),Z2219,Z2219⟩,⟨Z3433,(R Z7495 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z509 u106 106),Z4844,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1413,(R (R Z6112 u16 16) u80 80),Z1413,Z1413⟩,⟨(R Z2484 u80 80),(R Z6861 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z5133,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1754,(R (R Z6310 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u120 Z2763 120),Z7204,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4225 u42 42) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u22 Z1099 22),Z5589,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1949 u46 46),Z6458,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7434 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z354,(R (R Z4654 u42 42) u106 106),Z354,Z354⟩,⟨Z1311,Z5986,Z1311,Z1311⟩,⟨Z2249,(R Z6630 u116 116),Z2249,Z2249⟩,⟨Z3496,Z7522,Z3496,Z3496⟩⟩,⟨⟨Z545,Z4909,Z545,Z545⟩,⟨Z1451,Z6152,Z1451,Z1451⟩,⟨(R u113 Z2511 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5226,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1808 103),(R (R Z6338 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u120 Z2875 120),(R Z7314 u116 116),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z247,Z4402,Z247,Z247⟩,⟨Z1155,Z5654,Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z6496,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z391,Z4756,Z391,Z391⟩,⟨Z1353,Z6030,Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3574,Z7636,Z3574,Z3574⟩⟩,⟨⟨Z564,Z4968,Z564,Z564⟩,⟨(R u93 Z1490 93),Z6198,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),Z6957,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4123,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z967 84),Z5263,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1831,Z6368,Z1831,Z1831⟩,⟨Z2946,(R (R Z7400 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z296 u86 86),Z4514,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1197,(R (R Z5718 u42 42) u106 106),Z1197,Z1197⟩,⟨Z2083,Z6544,Z2083,Z2083⟩,⟨Z3352,(R (R Z7472 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z460,Z4814,Z460,Z460⟩,⟨Z1380,(R Z6070 u104 104),Z1380,Z1380⟩,⟨(R u109 Z2409 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3618,(R (R Z7806 u104 104) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z595,Z4996,Z595,Z595⟩,⟨(R u93 Z1590 93),Z6242,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z671,Z5106,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6293 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2693 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4170,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z5535 u42 42) u106 106),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6426 u116 116),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z3051 u127 127),(R (R Z7421 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z334,Z4568,Z334,Z334⟩,⟨(R u29 Z1255 29),Z5960,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,Z6592,Z2225,Z2225⟩,⟨Z3455,Z7502,Z3455,Z3455⟩⟩,⟨⟨Z513,Z4854,Z513,Z513⟩,⟨Z1425,Z6122,Z1425,Z1425⟩,⟨(R u49 Z2490 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),Z5142,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1761,(R (R Z6316 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u63 Z2802 63),(R (R Z7293 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u84 Z183 84),Z4230,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 Z1107 22),(R (R Z5601 u42 42) u106 106),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1968,Z6466,Z1968,Z1968⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z360,Z4734,Z360,Z360⟩,⟨Z1321,Z5994,Z1321,Z1321⟩,⟨(R (R Z2268 u42 42) u60 60),Z6644,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3503,(R Z7533 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z550,(R (R Z4914 u42 42) u106 106),Z550,Z550⟩,⟨(R u124 Z1455 124),Z6160,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2515 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),Z5237,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1819,(R (R Z6344 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u120 (R (R Z2889 u104 104) u116 116) 120),(R Z7354 u104 104),(R u120 (R (R Z2889 u104 104) u116 116) 120),(R u120 (R (R Z2889 u104 104) u116 116) 120)⟩⟩,⟨⟨Z262,Z4426,Z262,Z262⟩,⟨(R Z1169 u31 31),Z5663,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6508,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z3318,(R (R Z7459 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4761 u42 42) u106 106),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1357,(R (R Z6042 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u109 Z2320 109),Z6770,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3585,(R Z7689 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z569,Z4973,Z569,Z569⟩,⟨(R u93 Z1494 93),Z6208,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2553 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z971 84),Z5279,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1835,Z6384,Z1835,Z1835⟩,⟨(R u124 Z2976 124),(R (R Z7404 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z300,Z4519,Z300,Z300⟩,⟨Z1201,(R (R Z5733 u42 42) u106 106),Z1201,Z1201⟩,⟨(R u109 Z2128 109),Z6554,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3382,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z476,Z4820,Z476,Z476⟩,⟨Z1394,(R Z6078 u116 116),Z1394,Z1394⟩,⟨(R u109 Z2421 109),Z6829,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩,⟨⟨Z607,Z5006,Z607,Z607⟩,⟨Z1606,Z6252,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z7086,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3974,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z714,Z5117,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6300 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4203,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1042,(R (R Z5544 u42 42) u106 106),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6436,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3084 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4596 u42 42) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),(R (R Z5969 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,(R Z6604 u104 104),Z2236,Z2236⟩,⟨Z3462,Z7510,Z3462,Z3462⟩⟩,⟨⟨Z524,(R (R Z4869 u42 42) u106 106),Z524,Z524⟩,⟨Z1442,Z6132,Z1442,Z1442⟩,⟨(R u49 Z2497 49),Z6918,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4015,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R (R Z5158 u42 42) u106 106),Z776,Z776⟩,⟨(R Z1786 u39 39),(R (R Z6324 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u120 Z2817 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u84 Z187 84),Z4378,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u22 Z1116 22) u30 30),(R (R Z5610 u42 42) u106 106),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨(R Z1972 u104 104),Z6476,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z369,Z4740,Z369,Z369⟩,⟨Z1341,Z6004,Z1341,Z1341⟩,⟨(R u124 Z2285 124),(R Z6664 u116 116),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3528,(R Z7553 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z556,Z4925,Z556,Z556⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z6176 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u113 Z2519 113),Z6948,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4085,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z934 u86 86),Z5242,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1823,Z6352,Z1823,Z1823⟩,⟨(R u49 Z2895 49),(R Z7364 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z277,(R (R Z4443 u42 42) u106 106),Z277,Z277⟩,⟨Z1181,Z5674,Z1181,Z1181⟩,⟨(R u103 Z2029 103),Z6524,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3323,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z408 1),Z4771,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,Z6050,Z1362,Z1362⟩,⟨(R u109 Z2324 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3594,(R (R Z7742 u104 104) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z579,Z4981,Z579,Z579⟩,⟨(R u93 Z1498 93),Z6220,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2557 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1016 84),Z5298,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1840,Z6402,Z1840,Z1840⟩,⟨(R u63 Z3011 63),(R (R Z7408 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z308,(R (R Z4527 u42 42) u106 106),Z308,Z308⟩,⟨(R u22 Z1215 22),(R (R Z5768 u42 42) u106 106),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2197,Z6562,Z2197,Z2197⟩,⟨Z3393,(R (R Z7484 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z491,Z4828,Z491,Z491⟩,⟨Z1404,Z6088,Z1404,Z1404⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6841,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3642⟩,⟨⟨(R Z614 u80 80),(R (R Z5022 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z6260,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2614 113),Z7093,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z5127,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1736 u42 42),(R (R Z6305 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R Z7200 u16 16) u80 80),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u84 Z175 84),Z4215,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1083 93),(R (R Z5566 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z6444,Z1940,Z1940⟩,⟨(R u124 Z3091 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4650 u42 42) u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),Z5976,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R Z6614 u104 104),Z2240,Z2240⟩,⟨Z3467,Z7515,Z3467,Z3467⟩⟩,⟨⟨Z541,(R (R Z4884 u42 42) u106 106),Z541,Z541⟩,⟨(R u124 Z1446 124),(R Z6140 u104 104),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2506 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4027,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5173 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1797 103),(R (R Z6330 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u103 Z2829 103),Z7309,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4393 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u22 Z1121 22) u30 30),Z5620,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u103 Z2015 103),Z6484,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7446 u16 16) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4745,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1349,Z6016,Z1349,Z1349⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6692,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3553,Z7567,Z3553,Z3553⟩⟩,⟨⟨Z560,(R (R Z4930 u42 42) u106 106),Z560,Z560⟩,⟨(R u93 Z1485 93),Z6188,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2524 49),(R Z6953 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4095 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z957 u20 20),Z5253,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1827,Z6360,Z1827,Z1827⟩,⟨(R u113 Z2921 113),(R Z7377 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z288,(R (R Z4486 u42 42) u106 106),Z288,Z288⟩,⟨Z1191,Z5693,Z1191,Z1191⟩,⟨Z2048,(R Z6537 u104 104),Z2048,Z2048⟩,⟨Z3333,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z441 65),Z4775,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z6060,Z1369,Z1369⟩,⟨(R u109 Z2357 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3614,(R Z7769 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z586 u16 16),Z4986,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1021 84),(R (R Z5514 u42 42) u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1859,Z6412,Z1859,Z1859⟩,⟨(R u63 Z3018 63),(R (R Z7412 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z323 u39 39),Z4535,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1235,Z5802,Z1235,Z1235⟩,⟨Z2209,(R Z6572 u104 104),Z2209,Z2209⟩,⟨Z3418,Z7490,Z3418,Z3418⟩⟩,⟨⟨Z502,Z4838,Z502,Z502⟩,⟨Z1409,Z6096,Z1409,Z1409⟩,⟨Z2467,Z6849,Z2467,Z2467⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5042,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1654,Z6268,Z1654,Z1654⟩,⟨(R Z2626 u116 116),Z7107,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5068,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6282,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7188 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z148,(R (R Z4163 u42 42) u106 106),Z148,Z148⟩,⟨(R u84 Z1032 84),Z5526,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6422,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u124 Z3034 124),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z331,(R (R Z4562 u42 42) u106 106),Z331,Z331⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5946,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2220,Z6584,Z2220,Z2220⟩,⟨Z3434,Z7498,Z3434,Z3434⟩⟩,⟨⟨(R Z510 u106 106),Z4849,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1414,Z6116,Z1414,Z1414⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6862 u64 64) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z5138,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1757,(R (R Z6312 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u120 Z2772 120),Z7206,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z180,(R (R Z4226 u42 42) u106 106),Z180,Z180⟩,⟨(R u22 Z1101 22),Z5593,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1956,Z6460,Z1956,Z1956⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7435 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z356,(R (R Z4655 u42 42) u106 106),Z356,Z356⟩,⟨Z1315,Z5988,Z1315,Z1315⟩,⟨Z2251,(R Z6632 u116 116),Z2251,Z2251⟩,⟨Z3498,Z7524,Z3498,Z3498⟩⟩,⟨⟨Z546,Z4910,Z546,Z546⟩,⟨(R u124 Z1452 124),Z6154,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2512 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4065,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5228 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1809 103),(R (R Z6340 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u120 Z2881 120),Z7316,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u22 Z255 22),Z4404,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1158,(R (R Z5656 u42 42) u106 106),Z1158,Z1158⟩,⟨(R u103 Z2022 103),Z6498,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3309 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4757,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1354,Z6034,Z1354,Z1354⟩,⟨(R u109 Z2317 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3575,(R Z7637 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z565,Z4969,Z565,Z565⟩,⟨(R u93 Z1491 93),Z6200,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),Z7039,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4124,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z968 84),Z5268,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1832,Z6374,Z1832,Z1832⟩,⟨(R u62 Z2953 62),(R (R Z7401 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z297 u86 86),Z4515,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1198,Z5719,Z1198,Z1198⟩,⟨(R Z2107 u42 42),(R Z6546 u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3353,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z465,Z4816,Z465,Z465⟩,⟨(R Z1381 u31 31),(R Z6072 u104 104),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3619⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨(R u93 Z1591 93),Z6244,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),Z7082,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z5108 u42 42) u106 106),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6294 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4171,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1039 84) u116 116),Z5536,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u109 Z1905 109),(R Z6428 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z3079 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4593 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1266 29),Z5962,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2229,Z6596,Z2229,Z2229⟩,⟨Z3456,Z7503,Z3456,Z3456⟩⟩,⟨⟨Z518,Z4859,Z518,Z518⟩,⟨(R (R Z1437 u20 20) u60 60),Z6124,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u49 Z2491 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3691⟩⟩,⟨⟨⟨Z35,Z4007,Z35,Z35⟩,⟨(R Z772 u80 80),Z5143,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1762 u106 106),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2805 63),(R (R Z7296 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u84 Z184 84),Z4231,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u22 Z1108 22),Z5602,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1969,Z6468,Z1969,Z1969⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7439 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z363,Z4737,Z363,Z363⟩,⟨Z1322,Z5996,Z1322,Z1322⟩,⟨(R u124 Z2274 124),Z6648,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3505,(R Z7546 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z551,Z4915,Z551,Z551⟩,⟨(R u84 Z1456 84),Z6162,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2516 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z5238,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1820,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1820,Z1820⟩,⟨(R u120 (R Z2890 u104 104) 120),Z7355,(R u120 (R Z2890 u104 104) 120),(R u120 (R Z2890 u104 104) 120)⟩⟩,⟨⟨(R u22 Z263 22),Z4434,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1170 u31 31),(R (R Z5665 u42 42) u106 106),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6512 u116 116),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z3319,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4762,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1358,(R (R Z6044 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u109 Z2321 109),(R Z6771 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3589,(R Z7691 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z573,Z4974,Z573,Z573⟩,⟨(R u93 Z1495 93),(R Z6210 u116 116),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2554 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,Z5280,Z979,Z979⟩,⟨Z1836,Z6388,Z1836,Z1836⟩,⟨(R u124 Z2987 124),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z302,Z4520,Z302,Z302⟩,⟨(R u22 Z1203 22),Z5738,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z2133 u106 106),Z6556,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3384,(R (R Z7480 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z483 u42 42),Z4821,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1395,(R Z6080 u116 116),Z1395,Z1395⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6831 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3635⟩,⟨⟨Z611,Z5007,Z611,Z611⟩,⟨(R (R (R Z1627 u16 16) u30 30) u31 31),Z6254,(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R (R Z1627 u16 16) u30 30) u31 31)⟩,⟨(R u49 Z2591 49),Z7088,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3975,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z715,(R (R Z5120 u42 42) u106 106),Z715,Z715⟩,⟨Z1712,(R (R Z6301 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2731,(R (R (R Z7196 u16 16) u80 80) u116 116),Z2731,Z2731⟩⟩,⟨⟨Z172,Z4207,Z172,Z172⟩,⟨(R u29 (R u22 Z1044 22) 29),(R (R Z5552 u42 42) u106 106),(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1924,Z6438,Z1924,Z1924⟩,⟨(R u124 Z3085 124),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4597,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,(R (R Z6606 u104 104) u116 116),Z2237,Z2237⟩,⟨Z3463,(R Z7511 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z531,Z4870,Z531,Z531⟩,⟨(R u124 Z1443 124),Z6134,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2498 49),Z6925,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4016,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z830,Z5159,Z830,Z830⟩,⟨(R Z1788 u39 39),(R (R (R Z6325 u16 16) u80 80) u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7305 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z189,Z4381,Z189,Z189⟩,⟨(R (R u22 Z1117 22) u30 30),Z5611,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨(R Z1973 u104 104),Z6478,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z372,Z4741,Z372,Z372⟩,⟨Z1342,(R Z6005 u116 116),Z1342,Z1342⟩,⟨(R u124 Z2287 124),(R Z6668 u116 116),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3531,(R Z7554 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z557,Z4926,Z557,Z557⟩,⟨(R u29 Z1477 29),Z6180,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2521 113),Z6949,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z5247,Z936,Z936⟩,⟨Z1824,Z6354,Z1824,Z1824⟩,⟨(R u49 Z2902 49),(R Z7370 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z282,Z4471,Z282,Z282⟩,⟨Z1186,Z5675,Z1186,Z1186⟩,⟨Z2041,Z6528,Z2041,Z2041⟩,⟨Z3325,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z414 1),Z4772,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,Z6052,Z1363,Z1363⟩,⟨(R u109 Z2325 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3595,(R Z7746 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z580,Z4982,Z580,Z580⟩,⟨(R u93 Z1499 93),Z6224,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1017 84),Z5509,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1846,Z6404,Z1846,Z1846⟩,⟨(R u63 Z3012 63),(R (R Z7409 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z317,Z4529,Z317,Z317⟩,⟨(R u84 Z1232 84),(R (R Z5769 u42 42) u106 106),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,⟨Z3395,(R (R Z7486 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z496,Z4829,Z496,Z496⟩,⟨Z1406,Z6090,Z1406,Z1406⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6842 u116 116),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3644⟩,⟨⟨Z615,Z5023,Z615,Z615⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z6262 u104 104),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2615 113),(R Z7094 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z721 u80 80),Z5129,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1737 u42 42),(R (R Z6306 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u62 Z2751 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z176,Z4216,Z176,Z176⟩,⟨(R u93 Z1088 93),(R (R Z5567 u42 42) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,Z6452,Z1943,Z1943⟩,⟨(R u124 Z3094 124),(R (R Z7431 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4651 u42 42) u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1307,Z5978,Z1307,Z1307⟩,⟨Z2241,(R Z6616 u104 104),Z2241,Z2241⟩,⟨Z3488,(R Z7516 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z542,Z4904,Z542,Z542⟩,⟨(R u84 Z1447 84),Z6144,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2508 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5178,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1798 103),(R (R Z6332 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u103 Z2832 103),Z7310,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4394 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R (R Z5632 u42 42) u106 106),Z1148,Z1148⟩,⟨(R u103 Z2016 103),Z6486,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R (R Z7447 u16 16) u80 80) u116 116),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z380,Z4751,Z380,Z380⟩,⟨Z1350,Z6018,Z1350,Z1350⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3555,Z7571,Z3555,Z3555⟩⟩,⟨⟨Z561,Z4932,Z561,Z561⟩,⟨(R u93 Z1486 93),Z6192,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2525 49),Z6954,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4097,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z958 u20 20),Z5259,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1828,Z6362,Z1828,Z1828⟩,⟨(R u113 Z2927 113),(R (R Z7387 u64 64) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z291,(R (R Z4487 u42 42) u106 106),Z291,Z291⟩,⟨Z1193,Z5708,Z1193,Z1193⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6538 u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3337,(R (R (R Z7468 u16 16) u80 80) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4777 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z6062,Z1370,Z1370⟩,⟨(R u109 Z2359 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3615,(R (R Z7770 u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z590 u16 16),Z4991,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1023 84),Z5516,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6414,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z3023 u60 60),(R (R Z7413 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z325 u39 39),Z4536,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u120 Z1236 120),(R (R Z5838 u42 42) u106 106),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2210 u47 47),Z6574,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3422,Z7491,Z3422,Z3422⟩⟩,⟨⟨Z506,Z4840,Z506,Z506⟩,⟨Z1410,Z6106,Z1410,Z1410⟩,⟨Z2473,(R Z6850 u116 116),Z2473,Z2473⟩,Z3656⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5060,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1655 u80 80),(R Z6270 u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7111,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5102,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6284,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7189 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z152,Z4167,Z152,Z152⟩,⟨(R u84 Z1036 84),Z5527,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1871,Z6424,Z1871,Z1871⟩,⟨(R u124 Z3035 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z332,(R (R Z4563 u42 42) u106 106),Z332,Z332⟩,⟨(R u120 Z1247 120),Z5954,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2223,Z6588,Z2223,Z2223⟩,⟨Z3451,Z7499,Z3451,Z3451⟩⟩,⟨⟨(R Z511 u106 106),Z4850,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1416,Z6118,Z1416,Z1416⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6863 u116 116),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3999,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z5139,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R Z1759 u106 106),(R (R Z6313 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2785 u86 86) u126 126),Z7208,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4227 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u22 Z1102 22),Z5598,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1957,(R Z6462 u104 104),Z1957,Z1957⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z357,(R (R Z4656 u42 42) u106 106),Z357,Z357⟩,⟨Z1316,Z5990,Z1316,Z1316⟩,⟨Z2260,Z6636,Z2260,Z2260⟩,⟨Z3500,(R Z7525 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z547,Z4911,Z547,Z547⟩,⟨(R u84 Z1453 84),Z6156,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2513 113),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z5230,Z883,Z883⟩,⟨Z1815,(R (R Z6341 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u120 (R (R Z2887 u104 104) u116 116) 120),Z7318,(R u120 (R (R Z2887 u104 104) u116 116) 120),(R u120 (R (R Z2887 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u22 Z259 22),Z4422,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1161,Z5657,Z1161,Z1161⟩,⟨(R u103 Z2023 103),Z6500,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z3310 120),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4758,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1355,Z6036,Z1355,Z1355⟩,⟨(R u109 Z2318 109),Z6766,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3581,(R Z7644 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z567,Z4970,Z567,Z567⟩,⟨(R u93 Z1492 93),(R Z6202 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),Z7054,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z969 84),(R (R Z5270 u42 42) u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1833,Z6376,Z1833,Z1833⟩,⟨(R u62 Z2964 62),(R (R Z7402 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z298 u86 86),Z4517,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1199,Z5720,Z1199,Z1199⟩,⟨(R u109 Z2121 109),(R Z6548 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3357,(R (R (R Z7476 u16 16) u80 80) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z470,Z4817,Z470,Z470⟩,⟨(R Z1383 u31 31),Z6074,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2412 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩,⟨⟨Z600,Z5003,Z600,Z600⟩,⟨(R u93 Z1593 93),Z6246,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z7084,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3939,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z5110,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6296 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4172,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1040 84) u116 116),Z5537,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u109 Z1906 109),Z6432,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3081 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4594 u42 42) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1267 29),Z5964,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2230,(R Z6600 u64 64),Z2230,Z2230⟩,⟨Z3458,Z7505,Z3458,Z3458⟩⟩,⟨⟨Z519,(R (R Z4861 u42 42) u106 106),Z519,Z519⟩,⟨Z1440,Z6128,Z1440,Z1440⟩,⟨(R u49 Z2493 49),Z6903,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4011,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),Z5148,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1763 u106 106),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7297 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z185,Z4234,Z185,Z185⟩,⟨(R u22 Z1111 22),Z5603,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1970,(R Z6470 u116 116),Z1970,Z1970⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7440 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z365,Z4738,Z365,Z365⟩,⟨Z1323,(R Z5998 u104 104),Z1323,Z1323⟩,⟨(R u124 Z2276 124),(R Z6656 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3506,Z7548,Z3506,Z3506⟩⟩,⟨⟨Z554,Z4916,Z554,Z554⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6164,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u113 Z2517 113),Z6946,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z925 84),(R (R Z5240 u42 42) u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1821,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1821,Z1821⟩,⟨(R u120 (R (R Z2891 u104 104) u116 116) 120),(R Z7356 u116 116),(R u120 (R (R Z2891 u104 104) u116 116) 120),(R u120 (R (R Z2891 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4441 u42 42) u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1172 u31 31),Z5666,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6516,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3320,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4763,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1359,Z6046,Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R Z6773 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3591,(R (R Z7706 u104 104) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z574,Z4979,Z574,Z574⟩,⟨(R u93 Z1496 93),(R Z6212 u116 116),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2555 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R (R Z5292 u42 42) u106 106),Z980,Z980⟩,⟨Z1837,Z6392,Z1837,Z1837⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7406 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z303,(R (R Z4525 u42 42) u106 106),Z303,Z303⟩,⟨(R u22 Z1204 22),(R (R Z5754 u42 42) u106 106),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨Z3385,(R (R Z7481 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z486,Z4826,Z486,Z486⟩,⟨Z1401,Z6084,Z1401,Z1401⟩,⟨Z2435,(R Z6833 u116 116),Z2435,Z2435⟩,Z3639⟩,⟨⟨(R Z612 u80 80),Z5012,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1628 u30 30) u31 31) u64 64),Z6256,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R (R Z1628 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7089 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z5121,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1733 u42 42),(R (R Z6302 u16 16) u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2734,(R (R Z7197 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z173 84),Z4211,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u29 Z1057 29),Z5553,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z6440,Z1936,Z1936⟩,⟨(R u124 Z3088 124),(R (R Z7427 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z343,Z4602,Z343,Z343⟩,⟨(R u93 Z1287 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,(R (R Z6608 u104 104) u116 116),Z2238,Z2238⟩,⟨Z3464,Z7512,Z3464,Z3464⟩⟩,⟨⟨Z536,Z4871,Z536,Z536⟩,⟨(R u84 Z1444 84),Z6136,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2502 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4022 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5160,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1789,Z1789⟩,⟨(R u120 Z2820 120),Z7307,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4382,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z5618 u42 42) u106 106),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R Z1974 u104 104),Z6480,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z7444 u16 16) u80 80),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4742,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1347,(R Z6008 u116 116),Z1347,Z1347⟩,⟨(R u124 Z2288 124),Z6676,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3536,(R Z7555 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z558,Z4927,Z558,Z558⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),Z6182,(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩,⟨Z2522,Z6950,Z2522,Z2522⟩,Z3767⟩⟩,⟨⟨⟨Z87,(R (R Z4093 u42 42) u106 106),Z87,Z87⟩,⟨Z953,Z5249,Z953,Z953⟩,⟨Z1825,Z6356,Z1825,Z1825⟩,⟨(R u49 Z2907 49),(R (R Z7371 u104 104) u116 116),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z284,Z4474,Z284,Z284⟩,⟨Z1187,(R (R Z5687 u42 42) u106 106),Z1187,Z1187⟩,⟨Z2043,Z6534,Z2043,Z2043⟩,⟨Z3326,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z420 1),Z4773,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1364,Z6054,Z1364,Z1364⟩,⟨(R u109 Z2326 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3596,(R Z7748 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z581,(R (R Z4984 u42 42) u106 106),Z581,Z581⟩,⟨(R u93 Z1527 93),Z6228,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2574 u116 116),(R (R Z7075 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1018 84),Z5511,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,Z6408,Z1848,Z1848⟩,⟨(R u63 Z3016 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z321,Z4531,Z321,Z321⟩,⟨(R u84 Z1233 84),(R (R Z5796 u42 42) u106 106),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2199,(R Z6569 u104 104),Z2199,Z2199⟩,⟨Z3399,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z497,(R (R Z4831 u42 42) u106 106),Z497,Z497⟩,⟨Z1407,Z6092,Z1407,Z1407⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6846,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3645⟩,⟨⟨(R Z616 u80 80),(R (R Z5036 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1637,(R Z6264 u104 104),Z1637,Z1637⟩,⟨(R u113 Z2616 113),(R Z7099 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z722,(R (R Z5131 u42 42) u106 106),Z722,Z722⟩,⟨Z1750,(R (R Z6308 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u62 (R u22 Z2752 22) 62),Z7202,(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u84 Z177 84),Z4218,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1091 u86 86),Z5572,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1945 u46 46),Z6454,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u124 Z3097 124),(R (R Z7432 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z347,(R (R Z4652 u42 42) u106 106),Z347,Z347⟩,⟨Z1309,Z5980,Z1309,Z1309⟩,⟨Z2242,(R Z6620 u104 104),Z2242,Z2242⟩,⟨Z3489,Z7518,Z3489,Z3489⟩⟩,⟨⟨Z543,Z4907,Z543,Z543⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z6146 u116 116),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u113 Z2509 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5223,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R (R Z6334 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u120 Z2868 120),Z7311,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4397,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1152,(R (R Z5633 u42 42) u106 106),Z1152,Z1152⟩,⟨(R u103 Z2019 103),Z6488,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z7451 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z382,Z4754,Z382,Z382⟩,⟨Z1351,Z6020,Z1351,Z1351⟩,⟨(R u109 Z2314 109),Z6704,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3559,Z7614,Z3559,Z3559⟩⟩,⟨⟨Z562,Z4966,Z562,Z562⟩,⟨(R u93 Z1488 93),Z6194,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2526 49),Z6955,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4099,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z959 u20 20),(R (R Z5261 u42 42) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1829,Z6364,Z1829,Z1829⟩,⟨(R u113 Z2933 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4494,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1195,(R (R Z5710 u42 42) u106 106),Z1195,Z1195⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z6540 u104 104),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z3339,(R (R Z7469 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z455,Z4779,Z455,Z455⟩,⟨Z1375,Z6066,Z1375,Z1375⟩,⟨(R u109 Z2364 109),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3616,(R Z7776 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z593,Z4993,Z593,Z593⟩,⟨(R u93 Z1581 93),Z6238,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1026 84),Z5522,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6416,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u124 Z3028 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z328,Z4554,Z328,Z328⟩,⟨(R u120 Z1237 120),Z5906,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R Z2211 u47 47),Z6576,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3427,Z7492,Z3427,Z3427⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4842 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1411,Z6108,Z1411,Z1411⟩,⟨(R Z2482 u104 104),(R Z6856 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3663⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5062,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1656 u80 80),(R Z6272 u116 116),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7154,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32039 ok32039)
