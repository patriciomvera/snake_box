import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 10330573011789929414664) (lf 5756068777307456864272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864796144030826654) (lf 8265006135112823734324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942147) (lf 138001058168888) (lf 942147) (lf 942147))) (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 15369412773) (lf 5829873772398985314328) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 1130512367516958732) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 6789041405042750504968) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 1008913529116033048) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664260750) (lf 783720903631814684) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 137998642249748) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896665) (lf 107762072190996) (lf 16577896665) (lf 16577896665))) (node (node (lf 29139004497941) (lf 123156845822019) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 7896071241543333707806) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 1130494776941264932) (lf 14564384969) (lf 14564384969)) (node (lf 3490077) (lf 135253084520516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 7969822186296669536392) (lf 7084252365015470014480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1071964473856475204) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 783715955024183312) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503646887) (lf 7526983234382605828120) (lf 15503646887) (lf 15503646887)) (node (lf 118760746287240) (lf 1130485979371716622) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449927727) (lf 891787497708060680) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 878307490923020316) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 7084360458003596869660) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852466245) (lf 891797948437413910) (lf 7852466245) (lf 7852466245)) (node (lf 2056427) (lf 135249997512726) (lf 2056427) (lf 2056427))) (node (node (lf 810733704834072708) (lf 1008913530592428078) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 864790096044884020) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 1098968479434702884) (lf 1827027) (lf 1827027)) (node (lf 3195179) (lf 16375513192) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 846763051944411276) (lf 864785696119324688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 918844288368394372) (lf 738675560167014408) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1099008066820014244) (lf 1071965573368102982) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9597722763) (lf 963849490866397200) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 7895990173451506008088) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 137998239399950) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986896947) (lf 81373255860236) (lf 7986896947) (lf 7986896947))) (node (node (lf 26939175854093) (lf 878301993499017246) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460773) (lf 8265042150715703230492) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151174) (lf 16845668388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 135250937036836) (lf 3227907) (lf 3227907))) (node (node (lf 100615582834835) (lf 900819985864613942) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 1008916279237279816) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 1062940781927301158) (lf 794719) (lf 794719)) (node (lf 3359035) (lf 140753461166128) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3162487) (lf 1006706695) (lf 1006706695)) (node (lf 303139) (lf 8264952072126085890064) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 1107970729612066824) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 118757658525784) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 819738698689306648) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 738675560972320788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 134706416615604) (lf 101164599672846) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 79724123619464) (lf 98967589773364) (lf 79724123619464) (lf 79724123619464)) (node (lf 11437512781245968695334) (lf 7527055295275178770462) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076770979996205891734) (lf 2056272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244303) (lf 15972810800) (lf 3244303) (lf 3244303))) (node (node (lf 7895918115861830975622) (lf 1008911876090257472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 7896071250339426730030) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818512) (lf 10402725936) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227975) (lf 140751984590928) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 84122774184073) (lf 6641512492847125954576) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187618913452080) (lf 7896125296833490157620) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876163) (lf 1130538758749208632) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 6715317487938654404632) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1130522263121756172) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 1153003977105915912) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046286980976582788) (lf 94568940011548) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 167129056133136) (lf 900814493943660572) (lf 167129056133136) (lf 167129056133136)) (node (lf 1513254010118275088) (lf 1130538756333289492) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577667257) (lf 9932963860) (lf 16577667257) (lf 16577667257))) (node (node (lf 3557007381) (lf 878300895061114926) (lf 3557007381) (lf 3557007381)) (node (lf 106115288719541) (lf 8265042151815214858270) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272217) (lf 882795697320525860) (lf 15101272217) (lf 15101272217)) (node (lf 3440927) (lf 13288407110) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 253979) (lf 774706006990241808) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 7896125303430559924288) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1107993270875504708) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 878300893047848976) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416508069) (lf 810742501127651352) (lf 12416508069) (lf 12416508069)) (node (lf 12175328511995280900106) (lf 738675560569667598) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1958119) (lf 828737105206640648) (lf 1958119) (lf 1958119))) (node (node (lf 10671497359) (lf 918823944650850332) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864341) (lf 8264952078723155656732) (lf 64325255864341) (lf 64325255864341)) (node (lf 1531287650886631492) (lf 972862741730230294) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 25502253116) (lf 828744800177422358) (lf 25502253116) (lf 25502253116))) (node (node (lf 30238247673875) (lf 878307492533633076) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526425) (lf 1008905284121002036) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 91269867372582) (lf 1728715) (lf 1728715)) (node (lf 3244337) (lf 17181802604) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 9463472261) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 1008900884195442704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 882790748243132424) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1130538759688732742) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 702645109250031640) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 7379508360984463310872) (lf 15772016811) (lf 15772016811)) (node (lf 12249124497688531386436) (lf 137998239596558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577880275) (lf 118756651761676) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398543) (lf 900809546275553310) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 783720903766032414) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 2056240) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 107763280150566) (lf 3416479) (lf 3416479))) (node (node (lf 118208171548823) (lf 1008906378532118582) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 6715425586424339398702) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 1098969578946330662) (lf 778271) (lf 778271)) (node (lf 3408193) (lf 8707746009480191049784) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 3277175) (lf 1543626759) (lf 1543626759)) (node (lf 1351843) (lf 7896026197850478526480) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 698140415009931276) (lf 40136939708425) (lf 40136939708425)) (node (lf 197919140266084) (lf 1130537661385048152) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552835723) (lf 864780748853870616) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060967) (lf 7896125281440327368728) (lf 61026184060967) (lf 61026184060967)) (node (lf 13624729743) (lf 137998641790996) (lf 13624729743) (lf 13624729743)) (node (lf 7986798679) (lf 118756785979406) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 105564659515427) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 7084360459103108497438) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 851995) (lf 6510288983) (lf 6510288983)) (node (lf 3391763) (lf 108863999754296) (lf 3391763) (lf 3391763))) (node (node (lf 7896026205551422750854) (lf 918844288233209928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 8265042160611307880494) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 130852286480432) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375433)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 119307280507017) (lf 7526956208386795044880) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115624304824) (lf 7527136373262611120182) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 107762542051396) (lf 1892547) (lf 1892547))) (node (node (lf 9740205138888510980100) (lf 734172510832263184) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 7895909108658213191704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 1130533258238197772) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 108860778528776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 17043571204103) (lf 783712101566103580) (lf 17043571204103) (lf 17043571204103)) (node (lf 12148170899) (lf 6641611578635998052380) (lf 12148170899) (lf 12148170899)) (node (lf 679955) (lf 738675561106538518) (lf 679955) (lf 679955)) (node (lf 17248755897) (lf 1153029266679037972) (lf 17248755897) (lf 17248755897))) (node (node (lf 86321931657349) (lf 864786796906020910) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526455) (lf 810743601981456430) (lf 12953526455) (lf 12953526455)) (node (lf 778267) (lf 972867689868099620) (lf 778267) (lf 778267)) (node (lf 3195173) (lf 14496235600) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269907) (lf 7084261372214724771856) (lf 1269907) (lf 1269907)) (node (lf 6778626117) (lf 8265105225299742343240) (lf 6778626117) (lf 6778626117)) (node (lf 7852564517) (lf 138001997496390) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268844169) (lf 864770297789153296) (lf 10268844169) (lf 10268844169)) (node (lf 101166211170440) (lf 918828892184739864) (lf 101166211170440) (lf 101166211170440)) (node (lf 1925323) (lf 85221681004558) (lf 1925323) (lf 1925323)) (node (lf 17248936173) (lf 1153029265873731592) (lf 17248936173) (lf 17248936173))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 7896026204447548293148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650886516756) (lf 1130533258909286422) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 25636487262) (lf 972859988790345750) (lf 25636487262) (lf 25636487262))) (node (node (lf 47832447000599) (lf 963869282075697204) (lf 47832447000599) (lf 47832447000599)) (node (lf 499763) (lf 963870387358842934) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 891803996086911014) (lf 1663131) (lf 1663131)) (node (lf 3424565) (lf 17181868148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 1288081172555055126) (lf 7379481334988652527632) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 98531217821732469624815622) (lf 85221278613512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 10402725968) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 94568939978776) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812884133) (lf 7084369463003828371480) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1098963530759962638) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 963857187447529502) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 900814494077878302) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 13153894427) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 135251071254566) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 918839888039215168) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 7896017207143898185774) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 107762541953072) (lf 1827031) (lf 1827031)) (node (lf 3522881) (lf 891820483728162884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 7896071233846752313360) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1130493675819008012) (lf 57730333745223) (lf 57730333745223)) (node (lf 197919140249672) (lf 138004682096744) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 95118293082253) (lf 900803493190197272) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 6420178592157042720796) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 1130511268542185492) (lf 16040648847) (lf 16040648847)) (node (lf 16577880279) (lf 17181032462) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 109962706092067) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8264952079822667284510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 15973179502) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 130854232637496) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 1008916280780783688) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684992669) (lf 7084369478396991160372) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668568) (lf 138005219033136) (lf 140752589668568) (lf 140752589668568)) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 119309428007049) (lf 774704907478597648) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441922744) (lf 7896107283534492270646) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 107762542248004) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432583) (lf 94568939913232) (lf 84122371432583) (lf 84122371432583)) (node (lf 12282355879) (lf 6641539518842936737816) (lf 12282355879) (lf 12282355879)) (node (lf 972888033719779464) (lf 1130537656284774412) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307497500845) (lf 134149546344456) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750407) (lf 819740898585133084) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308920467) (lf 7527055294175667142684) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771729391762) (lf 137998776008726) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135256306548920) (lf 107762206408726) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 6641530511650192507012) (lf 918829992434565166) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515703) (lf 918829993038544942) (lf 1515703) (lf 1515703)) (node (lf 1810643) (lf 1062939682415673380) (lf 1810643) (lf 1810643)) (node (lf 3162407) (lf 2097232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 1279038238836817932) (lf 8264852992934283558928) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 698139315229851656) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 108862053875782) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 900827137522073616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12349390984) (lf 6715398552731947221016) (lf 12349390984) (lf 12349390984)) (node (lf 59928820162635) (lf 1130511268139532302) (lf 59928820162635) (lf 59928820162635)) (node (lf 2097390) (lf 972852292208951304) (lf 2097390) (lf 2097390))) (node (node (lf 11745353871) (lf 107213927727134) (lf 11745353871) (lf 11745353871)) (node (lf 101716973625493) (lf 7896071240443822080028) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1130537656955863062) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 11006246948) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 864791188308672547) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 963875884916981824) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 972868789379727398) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 891820483057057840) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 999886538786652302) (lf 7084360451406527102992) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118210990497927) (lf 1062934733338279944) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 130852286480464) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887580933094851559428) (lf 878297595049787416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062944631225090188) (lf 8264961083723387158552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 140747891392526) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852564533) (lf 82472901722126) (lf 7852564533) (lf 7852564533))) (node (node (lf 10035389090457605734408) (lf 95669054717987) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 65424767508503) (lf 6641611579735509680158) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 13288824902) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 13288128560) (lf 3326217) (lf 3326217))) (node (node (lf 118208171532423) (lf 963875884313002048) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 53332690018385) (lf 10402529328) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293509) (lf 972886377069412422) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 12148121765) (lf 8265042144118633463824) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 1130504670935449612) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 1130537662861443182) (lf 7449960491) (lf 7449960491))) (node (node (lf 112710479093893) (lf 963853888912646168) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 7379409283991684235292) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 137998642053140) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577650871) (lf 828740402130911246) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 112161730093132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7896026205547059920926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 16846340214) (lf 5973286937) (lf 5973286937)) (node (lf 3375389) (lf 13153992772) (lf 3375389) (lf 3375389))) (node (node (lf 31337759285257) (lf 1008918473160097859) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 8264961099116549947444) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 1130512370469748792) (lf 827459) (lf 827459)) (lf 3457357))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 10330573028832560988180) (lf 5829855753602429288464) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 7527172400960118521908) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130533261190987832) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 15369281669) (lf 774704908015468568) (lf 15369281669) (lf 15369281669)) (node (lf 57730333810761) (lf 85221547048972) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 81372987424776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 734173611149213724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664227982) (lf 810742501396086812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388905489) (lf 1130533258775068692) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896633) (lf 108861583835156) (lf 16577896633) (lf 16577896633))) (node (node (lf 1946361877) (lf 123158389948512) (lf 1946361877) (lf 1946361877)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 90170355744804) (lf 119311441666201) (lf 119311441666201)) (node (lf 3522845) (lf 17181474884) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 972878684850667656) (lf 7379400270195359711248) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 680003) (lf 7527172407557188288576) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1130534361507938372) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 810727101253836816) (lf 13490004103) (lf 13490004103)) (node (lf 100617059360903) (lf 7895918115857467949080) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 9529679886) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318318) (lf 74773770403848) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 87420906365063) (lf 900809546141335580) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412501) (lf 7379508363183486566428) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973254165) (lf 1130512368188047382) (lf 5973254165) (lf 5973254165)) (node (lf 25502318700) (lf 17181098006) (lf 25502318700) (lf 25502318700))) (node (node (lf 810733705035423876) (lf 878301994975412276) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416622745) (lf 900818893063913524) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 1130537657895387172) (lf 1827019) (lf 1827019)) (node (lf 3326251) (lf 16509747304) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 990878240020267148) (lf 900814493138354192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412634141899923931268) (lf 1130493675550572552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 1008885487811190800) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 8264925054926368129048) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 972862741193359374) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 7969669056758351577100) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898509) (lf 864780749256523806) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 7896125283639350624284) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 11141341222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3260675) (lf 17181212708) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 900827140072210486) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 963882481986748492) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1130533259983028262) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 882806687403638840) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3211639) (lf 1543577607) (lf 1543577607)) (node (lf 319523) (lf 7084369458605781860368) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 698136016963354636) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130533263338471512) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 819738699561877528) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189349415) (lf 7527172385566955733016) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 1130493676355878932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 107761669537806) (lf 2023543) (lf 2023543))) (node (node (lf 9731948684) (lf 107214464712756) (lf 9731948684) (lf 9731948684)) (node (lf 11437512781245968695318) (lf 7895990176750040891422) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798002144061472918) (lf 14496235547) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326223) (lf 16509747248) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551489900690) (lf 1008913531800387648) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499765) (lf 8265006131814288850990) (lf 499765) (lf 499765)) (node (lf 193520556769360) (lf 16845176880) (lf 193520556769360) (lf 193520556769360)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 101715094462613) (lf 6715299469142098378768) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223011896) (lf 8265060178308352278580) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 891820488761327684) (lf 1876131) (lf 1876131))) (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229436549) (lf 7084252369413516525592) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485877828) (lf 85221547245580) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1639370194860933196) (lf 9127198728) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1171471) (lf 94568469520412) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 918828892453175324) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791060496) (lf 10066550806) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 17248985305) (lf 134150351650836) (lf 17248985305) (lf 17248985305))) (node (node (lf 86321931657363) (lf 819750793317302307) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 7896125284738862252062) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 1130511269615927332) (lf 14564270233) (lf 14564270233)) (node (lf 3490079) (lf 134153707094086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 221203) (lf 6420178585559972954128) (lf 221203) (lf 221203)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778629) (lf 819734301515366416) (lf 10268778629) (lf 10268778629)) (node (lf 11208532105) (lf 819749700382408728) (lf 11208532105) (lf 11208532105)) (node (lf 1679563) (lf 1130493675953225742) (lf 1679563) (lf 1679563)) (node (lf 16040911023) (lf 882780299124572168) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 918820090991370268) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 7084369465202851627036) (lf 64324987297813) (lf 64324987297813)) (node (lf 1531272257321074708) (lf 1130522263792844822) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 208914994790460) (lf 7969876227838769135638) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 17044108140551) (lf 900818892459933748) (lf 17044108140551) (lf 17044108140551)) (node (lf 1581241) (lf 864791195556511798) (lf 1581241) (lf 1581241)) (node (lf 2056403) (lf 137999849750566) (lf 2056403) (lf 2056403)) (node (lf 3195187) (lf 135255903092846) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 1302559) (lf 6641611572038928285712) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858498) (lf 1130511267736879112) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 140754334302278) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 711652306357305368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 7527082313574408159256) (lf 15771984011) (lf 15771984011)) (node (lf 12248998395249496195084) (lf 1130533258372415502) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577880243) (lf 135249326424076) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 900806791725080606) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002839869819446395028) (lf 810742501530304542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 12348489755) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 11140726822) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834823) (lf 1008913531129298998) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 7084360467899201519662) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1130537658029604902) (lf 15101321431) (lf 15101321431)) (node (lf 3440961) (lf 972878680488017976) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 3342711) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 8264961079325340647440) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 10403020812) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 1130538760896692312) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321394720901) (lf 864774695835664408) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060943) (lf 8265060162915189489688) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040681615) (lf 828747553519894548) (lf 16040681615) (lf 16040681615)) (node (lf 7986798647) (lf 9530310670) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 105564660326464) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 7379508364282998194206) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 1269864) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 12348686392) (lf 3162391) (lf 3162391))) (node (node (lf 1253401) (lf 963880277192015939) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 7896125293534955274286) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 134150821412912) (lf 123709958095064) (lf 123709958095064)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101715094446217) (lf 7895891089861657165840) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 7896071254737473241142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 138001863278660) (lf 1892515) (lf 1892515))) (node (node (lf 9740205143286557491204) (lf 702640711203520528) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912193109418018) (lf 8264843990133075312664) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 119310502125705) (lf 1071941932861472780) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676941) (lf 9127460872) (lf 15906676941) (lf 15906676941))) (node (node (lf 25839664226311) (lf 810737553593761820) (lf 25839664226311) (lf 25839664226311)) (node (lf 16308936883) (lf 6715398554930970476572) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1130493676490096662) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134936) (lf 972858889278717972) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 99516339658901) (lf 900815587817930787) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288719513) (lf 819750801236213806) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 1130522264732368932) (lf 680011) (lf 680011)) (node (lf 3227941) (lf 852048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 1269899) (lf 7379409277394614468624) (lf 1269899) (lf 1269899)) (node (lf 5167947781) (lf 698134917183275016) (lf 5167947781) (lf 5167947781)) (node (lf 6778560549) (lf 972886377069330459) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 878307490117713936) (lf 110511187435657) (lf 110511187435657)) (node (lf 12349391012) (lf 963864888458526744) (lf 12349391012) (lf 12349391012)) (node (lf 1663115) (lf 137998239137806) (lf 1663115) (lf 1663115)) (node (lf 17181819116) (lf 891787498379329544) (lf 17181819116) (lf 17181819116))) (node (node (lf 96217938911367) (lf 1008892084880957468) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 8264961085922410414108) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1071941933532561430) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 140747555340310) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 30238650327059) (lf 1008905283517022260) (lf 30238650327059) (lf 30238650327059)) (node (lf 499739) (lf 1008906383632629814) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1130512369261789222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506485) (lf 140748628820006) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (node (lf 1288081172555055118) (lf 7895990169053459496976) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 14430052551) (lf 137997836746760) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 16845176912) (lf 7986798663) (lf 7986798663))) (node (node (lf 42332338626565) (lf 94568201084952) (lf 42332338626565) (lf 42332338626565)) (node (lf 130303739076749) (lf 7379517368183718068248) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 1130537656418992142) (lf 130306960629957) (lf 130306960629957)) (node (lf 958579) (lf 828739302619283468) (lf 958579) (lf 958579))) (node (node (lf 10035244958226898321416) (lf 963857187447791646) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 65424767508531) (lf 918828892587393054) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415255) (lf 13154607172) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 17181229094) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 918839882200670272) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 8264952088618760306734) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 138001863180336) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 972885277557784644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 1315106070263537698) (lf 8265006115321614434320) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 48933166964745) (lf 747682759690207244) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 138005219033192) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479126669) (lf 900827138058944536) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218744414351) (lf 6641539521041959993372) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845455) (lf 891797948303196180) (lf 16040845455) (lf 16040845455)) (node (lf 16577880247) (lf 747675608838094862) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 109962706837576) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 7084369466302363254814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 16846274670) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326231) (lf 135252279214136) (lf 3326231) (lf 3326231))) (node (node (lf 31337759301641) (lf 963882476215304227) (lf 31337759301641) (lf 31337759301641)) (node (lf 864795044384964764) (lf 7379517383576880857140) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589652184) (lf 882806692436803640) (lf 140752589652184) (lf 140752589652184)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 828746454143238280) (lf 6420169578360718196752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 8265042165009354391606) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990851) (lf 138001863475268) (lf 1990851) (lf 1990851))) (node (node (lf 9731907719) (lf 94567664214032) (lf 9731907719) (lf 9731907719)) (node (lf 11745419399) (lf 6715326495137909162008) (lf 11745419399) (lf 11745419399)) (node (lf 110514207752328) (lf 1107970729880502284) (lf 110514207752328) (lf 110514207752328)) (node (lf 1067481769849749676) (lf 135249057988616) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81604190059559036492267526) (lf 878301993364799516) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8929043885775664726162) (lf 7895990175650529263644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852466259) (lf 1130504671606538262) (lf 7852466259) (lf 7852466259)) (node (lf 140753998905528) (lf 108861718052886) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 702645114753925252) (lf 1008901980485435427) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416639129) (lf 963865989312331822) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 1130533259848810532) (lf 1810635) (lf 1810635)) (node (lf 3211559) (lf 14496366680) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 1279055281468424212) (lf 783720902826508304) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 125907571875973) (lf 9127026696) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 138001997692998) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 918813493921603600) (lf 1006739467) (lf 1006739467)) (node (lf 12349374600) (lf 7084333434206809341976) (lf 12349374600) (lf 12349374600)) (node (lf 44535388921869) (lf 891797947900542990) (lf 44535388921869) (lf 44535388921869)) (node (lf 2097388) (lf 74773770665992) (lf 2097388) (lf 2097388))) (node (node (lf 6420178585566483398790) (lf 783715955963707422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 8265006121918684200988) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 1130538756467507222) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248821441) (lf 108862657576996) (lf 17248821441) (lf 17248821441))) (node (node (lf 84022336846697872777953286) (lf 864791194952532022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548467) (lf 1008911881190768704) (lf 1548467) (lf 1548467)) (node (lf 123160135041180) (lf 1130522264866586662) (lf 123160135041180) (lf 123160135041180)) (node (lf 3178809) (lf 107759119401008) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 999903581552459926) (lf 7379508356586416799760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 1071941932593037320) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 138004682096720) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797105876965343236) (lf 810737553325326360) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877763674252) (lf 7379562404179991855128) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 698140415546802196) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958517) (lf 675618014800035854) (lf 958517) (lf 958517))) (node (node (lf 79724190736521) (lf 95669055676462) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258007) (lf 6715398556030482104350) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 16845946950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 655408) (lf 3195149) (lf 3195149))) (node (node (lf 118209782210711) (lf 963875879145463872) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 8264961095818015064110) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 16844980272) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342661) (lf 108858631127110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 11611185285) (lf 7896125277042280857616) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 882790748511567884) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535279146) (lf 1130538762373087342) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835717) (lf 963853888912908312) (lf 112711552835717) (lf 112711552835717)) (node (lf 855780147877691534) (lf 7526983236581629083676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130856783528078) (lf 972862741596012564) (lf 130856783528078) (lf 130856783528078)) (node (lf 135805995245751) (lf 82473304375316) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220629) (lf 112163273670732) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8264961087021922041886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 2097179) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391773) (lf 118760409858116) (lf 3391773) (lf 3391773))) (node (node (lf 48929945329673) (lf 1008918479804039244) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292335) (lf 7379562419573154644020) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 101165472284728) (lf 876647) (lf 876647)) (lf 3490125))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 548869) (lf 548869)) (node (lf 10330573028832560988168) (lf 774702708455309328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738222010417) (lf 7896107282434980642868) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 1130534360702631992) (lf 1892581) (lf 1892581))) (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 99517413499013) (lf 6420169582758764707864) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 137998105182220) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 82472499068936) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 711654507528044572) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622097) (lf 819749700650844188) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 1130534358286712852) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249001689) (lf 9932767252) (lf 17249001689) (lf 17249001689))) (node (node (lf 3556974613) (lf 810743593928343587) (lf 3556974613) (lf 3556974613)) (node (lf 35737953542169) (lf 7527172388865490616350) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384921) (lf 828752501791981604) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 13288210502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 972878684850651272) (lf 7895909104260166680592) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1614019) (lf 7896107289032050409536) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1098986071620747332) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 810737552788455440) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875364007) (lf 8264852997332330070040) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181279307) (lf 10403037198) (lf 7181279307) (lf 7181279307)) (node (lf 1958123) (lf 7231952413996934955016) (lf 1958123) (lf 1958123))) (node (node (lf 9731956871) (lf 900805692213452828) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 7527082315773431414812) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852466197) (lf 85222218137622) (lf 7852466197) (lf 7852466197)) (node (lf 208914994790460) (lf 828744798566744086) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1237015) (lf 864790095440904244) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 918833291573428276) (lf 1515701) (lf 1515701)) (node (lf 2056415) (lf 1107975678689460260) (lf 2056415) (lf 2056415)) (node (lf 3178801) (lf 2097256) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651873428) (lf 918828891647868944) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026930679425286276) (lf 747682759421771784) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 1098987171132375110) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 6715425574329711493144) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1130522263255973902) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 9395634188) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 864777994370547742) (lf 26939175854089) (lf 26939175854089)) (node (lf 6936804533563976614036) (lf 8265060165114212745244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 16845684774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 11140464678) (lf 3293443) (lf 3293443))) (node (node (lf 87421443301511) (lf 963870381587324982) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 1008918478260535372) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 1071947981182058534) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 7969876246530466807864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3228023) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 7379517363785671557136) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 698139315498287116) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720617126) (lf 1071975468972752984) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049483) (lf 878301993096364056) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060971) (lf 7896107267041817853976) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097415308) (lf 747682760227078164) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986896983) (lf 108861181181966) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731948680) (lf 100067101294627) (lf 9731948680) (lf 9731948680)) (node (lf 101717107859607) (lf 8264925058224903012382) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 14496784472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457297) (lf 2097200) (lf 3457297) (lf 3457297))) (node (node (lf 7896026202252887867526) (lf 918844286085726280) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499741) (lf 7527172397661583638574) (lf 499741) (lf 499741)) (node (lf 141302345490649) (lf 129752774836272) (lf 141302345490649) (lf 141302345490649)) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3539285) (lf 548875) (lf 548875)) (node (lf 119307280507029) (lf 7084234350616960499728) (lf 119307280507029) (lf 119307280507029)) (node (lf 175926223011888) (lf 8265105214304626065460) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925351) (lf 1130512371275055172) (lf 1925351) (lf 1925351))) (node (node (lf 9739988966106397196292) (lf 684626312694005776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 7379400274593406222360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 137998105378828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726093) (lf 101164197019656) (lf 15906726093) (lf 15906726093))) (node (node (lf 17043571204107) (lf 107213927710748) (lf 17043571204107) (lf 17043571204107)) (node (lf 92487031301390908245950482) (lf 963864888726962204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 10403102742) (lf 1728595) (lf 1728595)) (node (lf 17248985273) (lf 135249863294996) (lf 17248985273) (lf 17248985273))) (node (node (lf 99516071190675) (lf 819750800632234030) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 8265060166213724373022) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 891802896575283236) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3522847) (lf 135253218738246) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1286299) (lf 6641539514444890226704) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 108857020432411) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 864770297587589136) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416508041) (lf 864785696656195608) (lf 12416508041) (lf 12416508041)) (node (lf 15772262603) (lf 747682759824424974) (lf 15772262603) (lf 15772262603)) (node (lf 1958063) (lf 7969876220142187741192) (lf 1958063) (lf 1958063))) (node (node (lf 96217938911371) (lf 963856087935901724) (lf 96217938911371) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 7379517370382741323804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1531287650886631444) (lf 85222218334230) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 25636552814) (lf 1153029266813255702) (lf 25636552814) (lf 25636552814))) (node (node (lf 30238650343447) (lf 900818886352986164) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526425) (lf 900819992575541302) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 882796796832153638) (lf 1728667) (lf 1728667)) (node (lf 3277107) (lf 17181818990) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 1288046537603203086) (lf 6715398548333900709904) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12027664485213765386246) (lf 891797947497889800) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 118757658394704) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 711652308504789016) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 7896017195049270280216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531386380) (lf 1071941932995690510) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16309182643) (lf 17181016076) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 819749700785061918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 12349300792) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 118758396592166) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879239) (lf 900825483422752832) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 7379508373079091216430) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 1107976778201088038) (lf 1843423) (lf 1843423)) (node (lf 3473729) (lf 101162049732664) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 1400995) (lf 7379562399781945344016) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 16845471756) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059760200) (lf 129752774836328) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95117487743109) (lf 878307490654584856) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810471) (lf 8265105198911463276568) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845511) (lf 1130504671472320532) (lf 16040845511) (lf 16040845511)) (node (lf 7986667575) (lf 130851414065166) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 105564659540032) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322663) (lf 7527082316872943042590) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401625) (lf 2056296) (lf 5973401625) (lf 5973401625)) (node (lf 3211543) (lf 118759604551736) (lf 3211543) (lf 3211543))) (node (node (lf 13745439023113) (lf 963880284506996808) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 138005084799024) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 119307280490633) (lf 8264825971336519286800) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 972885282054144068) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143287027277830) (lf 878287698908119056) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 774706007527112728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502109321) (lf 1130534357749841932) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 118756383326216) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603766799) (lf 810733699330375708) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 7084333436405832597532) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 747682760361295894) (lf 14430134419) (lf 14430134419)) (node (lf 140753999134904) (lf 140747421122580) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 99516071190661) (lf 900815593925050414) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526455) (lf 864786797510000686) (lf 12953526455) (lf 12953526455)) (node (lf 1558297153620230170) (lf 90170356203556) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3309861) (lf 16375513168) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 1286173) (lf 7526983229984559317008) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 1130480481410842632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 972886381565771846) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490069641) (lf 900809545336029200) (lf 13490069641) (lf 13490069641)) (node (lf 11141415048) (lf 1008900884732313624) (lf 11141415048) (lf 11141415048)) (node (lf 1679437) (lf 1130504671069667342) (lf 1679437) (lf 1679437)) (node (lf 17181819116) (lf 7969885227341442498568) (lf 17181819116) (lf 17181819116))) (node (node (lf 10671480967) (lf 1008913529384468508) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 7379562406379015110684) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254355) (lf 1130534358420930582) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105569) (lf 972859989864153110) (lf 2105569) (lf 2105569))) (node (node (lf 47830836371475) (lf 1008905279020490804) (lf 47830836371475) (lf 47830836371475)) (node (lf 417835) (lf 900825490133680192) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 91269867634726) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 101160438923312) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 105014031999119) (lf 8264925050528321617936) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503794375) (lf 1130522262853320712) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 129752774836304) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143965709) (lf 107213927677976) (lf 42333143965709) (lf 42333143965709)) (node (lf 846771849111306380) (lf 7527091320773662916632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 1107970730014720014) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679221) (lf 8707691942095406694412) (lf 7852679221) (lf 7852679221))) (node (node (lf 10035389073414974177288) (lf 1008893184392585246) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 963864888861179934) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 16845930564) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227913) (lf 12348489776) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 918841539252813888) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 7084369475098456277038) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 108862053597232) (lf 1826975) (lf 1826975)) (node (lf 3195205) (lf 107759119499332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 1315106069256880132) (lf 7527172381168909221904) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259986953) (lf 85221546786828) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 1130534364192292972) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552868493) (lf 918817891968114712) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 6715326497336932417564) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783528134) (lf 1130512368053829652) (lf 130856783528134) (lf 130856783528134)) (node (lf 16577781975) (lf 1153012773601722382) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 109962706092099) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 7379517371482252951582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 16846323828) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 17181376568) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 963882476215304259) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575607) (lf 7527091336166825705524) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1130511270958104632) (lf 843877) (lf 843877)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 972861642219094152) (lf 6641530507245635469328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 7896125297933001785398) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1062957274601717828) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499207) (lf 107213927612432) (lf 110510650499207) (lf 110510650499207)) (node (lf 15503581351) (lf 7084261376612771282968) (lf 15503581351) (lf 15503581351)) (node (lf 972888033719779464) (lf 1130538755796418572) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 17180983304) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 864780749122306076) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 8264925057125391384604) (lf 1482805) (lf 1482805)) (node (lf 5973368853) (lf 882790749182656534) (lf 5973368853) (lf 5973368853)) (node (lf 140753864687800) (lf 10066984982) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 810733705035423890) (lf 1008901984982138926) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526453) (lf 1008901985586118702) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 1071946881670430756) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 135254426697816) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 1279055281468424204) (lf 810742500590780432) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 125907840311429) (lf 10402988040) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 1062958374113345606) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 918841536031588368) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 7379481339386699038744) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1130512367651176462) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 972852293282758664) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187857) (lf 810734798842003486) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 7527172387765978988572) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 11006148635) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162371) (lf 11006509092) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 864791188510081078) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 918844286689706056) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 91269867831334) (lf 1826911) (lf 1826911)) (node (lf 3211577) (lf 108858631045168) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999903581552459918) (lf 7527082309176361648144) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430036103) (lf 1098963530357309448) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 138005084799056) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474035109892) (lf 810731500307120152) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707709974640019669132) (lf 7527136356769936703512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 9932333076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662517) (lf 91268994875406) (lf 16443662517) (lf 16443662517))) (node (node (lf 79724123619464) (lf 107214062059566) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 655387) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 14496235568) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145159) (lf 963877535526600768) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575901) (lf 7379562416274619760686) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315920) (lf 118757658394672) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162439) (lf 972886378143219782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 15369347237) (lf 8265060158517142978576) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 1130511268005314572) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 76974940848136) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 1008889885857439768) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664260774) (lf 7895918118056491204636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783495310) (lf 1130522263658627092) (lf 130856783495310) (lf 130856783495310)) (node (lf 1112522164304265398) (lf 9932505108) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15944596496403) (lf 117659287601219) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 7379562407478526738462) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 2097403) (lf 15101272279) (lf 15101272279)) (node (lf 3440925) (lf 13154189380) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846101) (lf 1008923970718318659) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819292319) (lf 7527136372163099492404) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 138001057972280) (lf 843843) (lf 843843)) (lf 3178833))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 10330573028832560971784) (lf 6420151563962208682000) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187618913452080) (lf 8265042163909842763828) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990885) (lf 1130537659237564472) (lf 1990885) (lf 1990885))) (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 125906229502117) (lf 6641530511643681980440) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 972862741059141644) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 675614716265152520) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980775231620) (lf 878288799225069596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 167130062790702) (lf 864785696924631068) (lf 167130062790702) (lf 167130062790702)) (node (lf 53331750363153) (lf 1130537656821645332) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001657) (lf 118757188632596) (lf 17249001657) (lf 17249001657))) (node (node (lf 1946329093) (lf 810743601377476654) (lf 1946329093) (lf 1946329093)) (node (lf 1405154423445291032) (lf 7896107270340352737310) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101272265) (lf 1130504672546062372) (lf 15101272265) (lf 15101272265)) (node (lf 3408159) (lf 118760544075846) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 237595) (lf 8264843985735028801552) (lf 237595) (lf 237595)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907717) (lf 810727102260609040) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 783720903363379224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996939) (lf 16845488142) (lf 5167996939) (lf 5167996939)) (node (lf 16040943791) (lf 828737103596027912) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938927759) (lf 900827138327379996) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 7896017197248293535772) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852302357) (lf 137998776270870) (lf 7852302357) (lf 7852302357)) (node (lf 25502318652) (lf 140747555078166) (lf 25502318652) (lf 25502318652))) (node (node (lf 17044108140563) (lf 864790088998453300) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416622745) (lf 963869287847215156) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 1130538757407031332) (lf 1826971) (lf 1826971)) (node (lf 3211569) (lf 135255768875116) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 990895282651873420) (lf 963864887921655824) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026932878448541828) (lf 828747552714588168) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 1130537660177088582) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 734172511369134104) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 7084360455804573614104) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 85221681463310) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 9395896332) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 878307491057238046) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759972) (lf 8265105201110486532124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1269808) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3350935) (lf 101166210285606) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 1008906378532012067) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 1008923975818674262) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1130534359494672422) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 882806689014251576) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 7527091316375616405520) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 1130484879725854732) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059760200) (lf 1130534362850115672) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112710479093899) (lf 864774695634100248) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189316623) (lf 8265042148516679974936) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040681671) (lf 1130494775867523092) (lf 16040681671) (lf 16040681671)) (node (lf 7986896951) (lf 9530114062) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731932296) (lf 107214598930486) (lf 9731932296) (lf 9731932296)) (node (lf 135802102669479) (lf 6715425577628246376478) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 16846094424) (lf 1777753) (lf 1777753)) (node (lf 3522833) (lf 107764488110136) (lf 3522833) (lf 3522833))) (node (node (lf 7896026205551489900678) (lf 918844280247222339) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559221) (lf 7896107279136445759534) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 138004547862576) (lf 141302345474265) (lf 141302345474265)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 101715094462601) (lf 7379382255796850196496) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926222979120) (lf 7379562420672666271798) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990887) (lf 107757508788251) (lf 1990887) (lf 1990887))) (node (node (lf 79791760533807327459983364) (lf 878285499884830736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 7526974227183351070744) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 1062934733606715404) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726061) (lf 107761266884616) (lf 15906726061) (lf 15906726061))) (node (node (lf 25839664226315) (lf 783715955829489692) (lf 25839664226315) (lf 25839664226315)) (node (lf 12282405043) (lf 1008900885000749084) (lf 12282405043) (lf 12282405043)) (node (lf 712787) (lf 16845553686) (lf 712787) (lf 712787)) (node (lf 16443449529) (lf 17181081620) (lf 16443449529) (lf 16443449529))) (node (node (lf 99516339626131) (lf 864786790262095907) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 8265105202209998159902) (lf 12416639157) (lf 12416639157)) (node (lf 778323) (lf 1130512369127571492) (lf 778323) (lf 778323)) (node (lf 3178789) (lf 17181491270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 1302683) (lf 6715326490739862650896) (lf 1302683) (lf 1302683)) (node (lf 5167980613) (lf 7896125307828606435400) (lf 5167980613) (lf 5167980613)) (node (lf 7315693605) (lf 108862053679174) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 864780748316999696) (lf 13490004101) (lf 13490004101)) (node (lf 12416491657) (lf 900814493675225112) (lf 12416491657) (lf 12416491657)) (node (lf 13758980235) (lf 1130494775464869902) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 882780300735184904) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480971) (lf 963856087936163868) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 7527091322972686172188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531287650483863572) (lf 137998776467478) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 25636552798) (lf 1153030366324899862) (lf 25636552798) (lf 25636552798))) (node (node (lf 47830836387863) (lf 900827139937992756) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515673) (lf 918834391085056054) (lf 1515673) (lf 1515673)) (node (lf 2056395) (lf 1130511269750145062) (lf 2056395) (lf 2056395)) (node (lf 3391797) (lf 135256305746036) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 7084333429808762830864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027736542807803314182) (lf 1130512367248523272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 138003205521488) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944059559947) (lf 878288798956634136) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119232770189) (lf 8264952076524132401176) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 1130534357884059662) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9224480056519836713138) (lf 738667310071709708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 918821190502998046) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424645268) (lf 864785697058848798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 16845832248) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 900827140743299136) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 7527082325669036064814) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 138001057775664) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 1062950674377605176) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 1466531) (lf 7527136352371890192400) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 738675560435449868) (lf 44535120453641) (lf 44535120453641)) (node (lf 197919140266056) (lf 138004547862632) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 112709673787525) (lf 900809545872900120) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049810447) (lf 774706007795548188) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966907023) (lf 882790749048438804) (lf 14966907023) (lf 14966907023)) (node (lf 13798700558169410289718) (lf 135249460641806) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 82814444134824463330082835) (lf 107215270019136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 7896017198347805163550) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 15838961772) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 12348883000) (lf 3227927) (lf 3227927))) (node (node (lf 31337759301653) (lf 1008916274136809539) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 8265105211006091182126) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 135250333057072) (lf 140752589668572) (lf 140752589668572)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 119309428007061) (lf 5829873768000938803216) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441922748) (lf 7527172402059630149686) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 1130522266879852612) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143287027277828) (lf 711647910458277904) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10847144912192639614982) (lf 6420178589958019465240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118760746303684) (lf 1098963530625744908) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906480301) (lf 9127657480) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603750411) (lf 819744752848519196) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 7379481341585722294300) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 85222217875478) (lf 16309182611) (lf 16309182611)) (node (lf 1153056760913395896) (lf 101165136543766) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 99516339626117) (lf 918829986595848227) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639129) (lf 900815594529030190) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 137999715991588) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 16509747280) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1409359877) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 7895918111459421437968) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840344261) (lf 698136016694919176) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1130522267014070342) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490135177) (lf 900799095143686160) (lf 13490135177) (lf 13490135177)) (node (lf 101166211170440) (lf 6641611576436974796824) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921925) (lf 882790748645785614) (lf 44535388921925) (lf 44535388921925)) (node (lf 1949932) (lf 891787499989942280) (lf 1949932) (lf 1949932))) (node (node (lf 11745222791) (lf 94568603738142) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 7527136358968959959068) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 1098963531296833558) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105537) (lf 140747555536918) (lf 2105537) (lf 2105537))) (node (node (lf 47830836371463) (lf 1008913530995081268) (lf 47830836371463) (lf 47830836371463)) (node (lf 1414163271698956314) (lf 918839888643194944) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 15101304989) (lf 137999850012710) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 972878680487821360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 11074183301) (lf 11074183301)) (node (lf 855771350710796430) (lf 6715425569931664982032) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490512007) (lf 137997836943368) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 138004547862608) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932933) (lf 783709901133471768) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062952877763674276) (lf 7896026202248525037592) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 1130538755930636302) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 81373390077966) (lf 958565) (lf 958565))) (node (node (lf 10035389090457605750792) (lf 1008913529518686238) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 65424767508519) (lf 1008900885134966814) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 13288128539) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 13153894448) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488007) (lf 963875879145439267) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 7379517380278345973806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 138001997414448) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 972885278631592004) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 7896107262643771342864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852101) (lf 828747552983023628) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960523) (lf 1130537662727225452) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 918841536568459288) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105872015) (lf 7084261378811794538524) (lf 105015105872015) (lf 105015105872015)) (node (lf 122059348295822) (lf 85222083919892) (lf 122059348295822) (lf 122059348295822)) (node (lf 16577781943) (lf 140747018207246) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 109964250415176) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 7527091324072197799966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 16510050422) (lf 6510288921) (lf 6510288921)) (node (lf 3424537) (lf 108864805060676) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846103) (lf 1008918477656555596) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575599) (lf 7896026217641687826484) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 891813891691561016) (lf 942181) (lf 942181)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 972878684850667668) (lf 6715317483540607893520) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1130533261996294212) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 783705503086960656) (lf 10268778631) (lf 10268778631)) (node (lf 12282290311) (lf 7379409281792660979736) (lf 12282290311) (lf 12282290311)) (node (lf 118760746303624) (lf 698140415144149006) (lf 118760746303624) (lf 118760746303624)) (node (lf 7449960495) (lf 882780298319101960) (lf 7449960495) (lf 7449960495))) (node (node (lf 87420906365067) (lf 864776894858919964) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579221) (lf 6715425576528734748700) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852417045) (lf 1130511268676403222) (lf 7852417045) (lf 7852417045)) (node (lf 2056435) (lf 118757322850326) (lf 2056435) (lf 2056435))) (node (node (lf 810731505810817156) (lf 1008901980485607470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 819754099771097140) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 1130534359360454692) (lf 1810587) (lf 1810587)) (node (lf 3326247) (lf 17181638744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 121506572181645) (lf 819749699845537808) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649893058) (lf 16845438984) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 1130533262130511942) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033287691) (lf 963849490866135056) (lf 5033287691) (lf 5033287691)) (node (lf 10994736874783047434250) (lf 7527055291976643887128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551710733) (lf 85221681266702) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896979) (lf 78074720927756) (lf 7986896979) (lf 7986896979))) (node (node (lf 9346855575561) (lf 819741998096760862) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 7896107269240841109532) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 11007123492) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 118758262374436) (lf 3187075) (lf 3187075))) (node (node (lf 87421443301523) (lf 900819991971561526) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 963880282963492936) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 137999850209318) (lf 6510338135) (lf 6510338135)) (node (lf 3326265) (lf 17180524592) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 8191210140077751713934) (lf 7896017190651223769104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 1130537656016338952) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 138005219033168) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 878300893584719896) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763625100) (lf 7896071238244798824472) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 16845537300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443547829) (lf 9529851918) (lf 16443547829) (lf 16443547829))) (node (node (lf 79724123619464) (lf 98967590559796) (lf 79724123619464) (lf 79724123619464)) (node (lf 11437233557518980268054) (lf 7379481342685233922078) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9076798002144061571222) (lf 1269840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 852016) (lf 3162383) (lf 3162383))) (node (node (lf 6715326495144419672198) (lf 1008911880586788928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532541) (lf 7527136368864564609070) (lf 532541) (lf 532541)) (node (lf 193520556818520) (lf 138003205521456) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211591) (lf 118754235842640) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 12148056197) (lf 8265105194513416765456) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 891797947766325260) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 78074452492296) (lf 15906726059) (lf 15906726059))) (node (node (lf 6346382602072256233604) (lf 1008889885857701912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071952929991475342) (lf 8264852999531353325596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978770662473870) (lf 85222084116500) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17249001717) (lf 101165002326036) (lf 17249001717) (lf 17249001717))) (node (node (lf 1677893651) (lf 123156846370912) (lf 1677893651) (lf 1677893651)) (node (lf 35737953558581) (lf 7527136360068471586846) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509721) (lf 747687708499165220) (lf 123709622509721) (lf 123709622509721)) (node (lf 3473693) (lf 134153572876356) (lf 3473693) (lf 3473693))) (node (node (lf 48932092846089) (lf 1008923977362178134) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819226783) (lf 7896071253637961613364) (lf 12819226783) (lf 12819226783)) (node (lf 876611) (lf 1130522266074546232) (lf 876611) (lf 876611)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p39348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11128b1c5a90b46156a866d0cd0f311dae437876aa2c30d64377515f86aa0a5a8aac5a90ab54526212805522a945168a49145012d457625584fa812f098c04b515b8ce61a2a8acc33d0339096e12d9102a2af18443098030a28b45143f2515589ae110a268c4d509a216ca1b6c64f089d0da61b4836d07ad43a63e2886a90c321c441986028cab21bc43040038006047204bc65521d1025604a8001012d454e32b90caa2a31dec3c3514f85920f5a86ac4f102c91f5686a87d4a29b098c32b8296a2970b9c14a5149883e194c29b8450a28f21143364847908e1e7a43ac8750f3d4516411879ca287188c33651418cda44fe859883ca27b0ba414a48758f8a1f9c2274563884e124443a45618ac216842b1513b8d8618ec30f51398c7642ea804c42520111dc61ae8770908f1f1442386689d9f00e401a8ecea26f4464033884501261d5e411875686f3197c03d845e86ef0ddc1e18378a26b01240ad90fea14f0984853477184c61dc2899c1e503c6006409480b88ec3219c3b05131803200540ef47718c9601bc14b434f90b21dc21a5c34f07760d2a897c2290b821cbc7fa8250a25b1744229855aa25707242e9855ea25317342f7512787be2e820f3c1e71dfe07ec7b641e783f207fc78341e383ce00840f14fb19f623d0c1958f0ea24b170c84d5123895613da78fd1231e0e3db40f78f1ea247448c77f81f71df5448e0fe81f11e2d44860b88198a23f161c88ec7350be1446e01380e7201d032627e84f5019204ea88cc6490cd9445e31f828ca22b030407f5113825e00c2153c3fd07fe0a9a888c4250c7e0a340c7803101ce111a887c3fb06e144360b881e0a2171f1442351098cda1cfe39f883c84eb098401f8274a20f05c40cf47978cda098401f8796a20b1cdc35d5103818204ea880c5d10b6543fe0608102a04308bc81085b2a1fb09ac87dc661054d43e62cb859b09e943de21285b5088d17ce1d5841884b7175412d45f18be6165c2f8436386c6221c3dcc86d0f7143d6212863b088d43ce16b82df0586040282dc3ff20b5091e1168246a1e30eac20850ef8b9e17aa876c0c1020143ae13682c30061432e03390caa1d30d5c14b50e787ee104239fc73f0fba113a872c0230c3d438e32b844f883e113a870c5a709ed437e20f807308a1437618783d6a1b709ac32e861ea1b3401c3a850d781221e463c890d590e21d4a869c8410f53219c3d450d18cd60a54867d007107920064118800a19b21bc3d250cb883e113c04890c98fba21bc3a850c7890e11b462750c585820bea861ce07064a341a860c07509ed42fe29490bd90f220264368808a177109424a8875809e1112364c61f0e3e1b242d9474990ea1d2441385dea1730f742054435883a10d285bc41f089542d63c790b390de1f72858c26104e942be03b80b88d8b1c7c36250ad883a189c23c8434a1571d743c950a98b9a17aa362c6c50b65429e1928629008609da852c2c1018e04ea851d0a3029e050477350a39d7e052476350a182e2066a084c1c90ba6097a082c105002e0422805c3fd2015426e84d85dea13f08a40d68250a13b178484dc40d213320ac41687cea12f08bc12d50958aea176a20dc54504bb1d2c3c4423b8b3e165c12e41a3844e177c292823a833b067400c81a28833106c1dc8418a127016422050918bc2423e398908d910220923bbc86d0eed422e3148274a113052c0a68f5aa10f191433742f3818e0bcc09d5085862e0f5a841c30f06e5420602c819ea0ff0f7c206507da0de1ef283dc86f107941e6212826900b600c2269c63709a610fa83bc63709a6111a83ad0730cd921464378850999b333c66685b2a0e741bc41f50718c7e016c22147d990461f62837c8710f2141b60b8906b80ae0d0c0cf4797908e09d43a3c7470f2d032e11980caa0d316d4833c4ab09b9417613d80308e9f1e342f0874f105d1e1682e8784a0cb1a74180506384d60a9a830c17103bd1e062db8780a0bf04e4180505d9106209282dc5d5045e04e412e5051845a414282cc26b0cc60a9a3aec8670eb9415e2c58fe4a09f08b4827484f90ce213a3dac74f0f69415643887d4901f220c40750538ef6209a40acffb104d204e41688148e971d2c40950518b72413e1f58246a09b1f6441187949fd716e47f5504b8f6221b43be5049801200043138435208f19b4822c7d510e220fa418c6031062212a821c7b110da21e2820c2c105f940fe3a6887ca07b0334342902ea0772204439503987d2104281bc3a9082140d61cf8ff0a06703e4123503184da09bc1eb502f85820b6a816d015081540ae3e4877b90ee1dea814d0150811409e13c902587da0b52811c13304b940860bb825a8f5f0cc43e488770f5d407e214842b0b6540762878544a0370c3c80cc2c107da0f5a80bc227047540567fd87c8a0270fbc808c1930489403e123824307de067a806c3970445402e11781c704b5402631d8444a00f21bc3cc5005860a1032801c88b08121f463a787d0a00305c40184fff845e09727fec27f056d3fee43b88749ff31f1c7fbc8830f093fd6444878b905a1e2a440c88311013fce06682da873b0e747f8c3e708213fbe1f682d6906321bc4184fed9102220c3e34feb845a03f43c0c3f1048d1d363a68780848b08b41224fe9844e0f7411d4fe78452170c1284fe5816e08927f1c4b109e9) (ReplayFast.packedGroup 6 0x40ba915c1c302f148a61fb839ca44f41bc41f9118a44b069c39e522394ee283c0d78a32a4430f1416d521fa14e41d63149074a43b17448ae521ba14e4866837883f0cd1485e2e8855aa42b175484b521386fa087a908c19307de16e4122520f808e18a4906c66b107e41bc858520b8c5219b2900c64b23591e7e023879f04ed433e32590ce89cb0d94900905889bf137c2cd84e4a4131a5c35b51cba0ce12ac2cb84f48fc31924236844f0fc242cc3ff883d2395481e17c92058cba418a901c03103a204ea900c2990272078a822d045227547fe1fe8374a30301c48c051fd872610428fdc67f0185104e1fa8412a3f3177c8dcc7ab104d45ce187834491f300f40b581f122e623e447d91b8a3ef291c2b88a0485930b2430f51f58b4216a427d51f38dfe1ac432051f18b4e16c427b51ef85d61a8a8f6c44909f1030e06182cca38744ec26191c2a3d712dc3e151e987f2105a8f3c4c12159470e8e18508a3cb1dec7f4515f80de457a867d0cf22fd19c6338917ea3c707dc1ac853b15ad478641e91dfa166438a8eec4610cdd476e87190b3107a46b28ecc83f0cdd19c68038670a3af211433751d58c4a19b289dc0412275474e8e98b87035a30628e9c1b1035e2dd28e5c5090cd612d48e551d187fa097a3a0c7410239473e35684f8a39b0fac12251cb8c42110a8e4c3fd04ad471e0628100a38b0c440bc4761862a05e23a0c7610e81470e3ff87d6a3831e342ca4671907a19be33885f50cdd46fe31b919ea37b12bc06551bb9b1a363c2d951b9869e004a8dbc5d504b1411682291aca19f433c8d6517f80d645fa8dac64b052946b6313866aa2ef196c22f516d907a19a289dc4c3215944de38e86c30e351e663cc90e2a26718dc221511182e221b2868c5a10b5213da845c0df006140ce39d8418a047173c7ff500f8b6e090a3f3d0e30cae0b9c3ccc7e70f320a52441c06d0c9211b48d6844e90ef1cdc20c48718c4619a2437c5cd224521b60f081e510d30ff42ea8ffe90cf2154351485f8cc6117a42cc07d2265212623a9136907709a48884839845a403a41bc64b21a120d6325866e905b11c48bb482b80c245fa411c42522752086039916c903f0984845424d84520932129c22904a520762dc903284e70984139427784c209da11ec227047908de11382368473089c11c425184520942127c229049d0a46131829088a3107c228429584c60a52149c26305251f4e1ff90228f1b1f4c3c647838fa61e0a3b3c7d30ecd1eb641687ac901720b441547fb905a202a3e2c82d0ff51d0e3e287428f7f1f143df47638f8a1d8a3acc7c50eb11e8641187a08e8b208c3a247e590461f923fcc85f0ff11fae42f87ea8ecb217c3b247b190da1ec23d5c8770f550ede43b83b682df21dc0b747f590ee1fd23e1c8830f851ede44187b68ed321643b4481b90b221a2254c86709511ffe43387fe861b21c418642bf90e20afa3adc8710eb51e8e43787a28e7b21bc39e467b909219ea301c83b0c05206641c8602902f20dc30147f1906a180a2cac8210b291fbe40d85948fdb20742ca47c3902e16523d6c81f0b291eae40c859489531fbc25447a38fda12a23d0c7f109510ede3e183b6861b1eac18647698f5a0c3215fc7a1057d1d0e3d182be82df1da40b740138e86004a3a0c74100251cf639e80128e8b1d14009436d80da0db2877c5b721dd4536039914c86f3109c1bc42a784d60a9a88bc269222d46ce3178274a1c701cc8714109845e0422849c425212540e61fb903889a710942695077884a41da179c07f05e51e06116878082f308c40bc46cf8e3e1b3a166c26d059909061168240848708b41214249845a0922146c269051911062128440888f109422346838e421a0a22fc42708bd0c6e137831a8a3310ac28c4259845e096212fc22f04bd095e1178256a3630f943934443884a110a21fc425087d424632f9090a0b3021c82c5071884a41c28d7c3cb078a0dca8d6c7e51046211433751418c92112e20f914108950b7e0df803085b30b641de82dea357166c27d51a98c76158a8d3c6ad0d6d469635686b8a34704ac0b151a18926109c2a78378a293013c24b507b8b2e166c27b42978c920a5c83d9118a03718dc8a447dd87f6406a3cfc31d033d1e663e2879e852f098c20f87990fba0a5c22883510a6607928cfc4ab09c1434613182e921a143a633e8fe290eb192443a473f8c921cfa3b9d0e90ee54676867866ca337189c3249108a33316a42b251978baa465625584f4a23716e488d51938c4a19a28c8c529231f209c403c877100d463613582b6a31740ac2035181883e46028c4c263052d457e131864b22bd461e09f8090a1f7020c135836f21f54616324844ea30704c401851818a72114289ec263227945fe325914aa2fb189c8bdc6450cd545e60a58090a2ef189488c510b8eb2442c3355175a2161d628b9c16b03e206f28b8c4ef0b65424621380850ab2117a419c6730d46180c42988711065002e005811c90d721a442c8856909b1704848400f8c9a19cc377886310d621c43e288330ee6180c00781bc89fb21c442644f989f2168c27e475f90de1d7a42ac86710a943368668308a2df1e7c3e2885c8f83220c3e083b6a297098c8a5444d883e11328b6c355229945ae10a9169809602e28b3c6f906ed45160399144a2cb1be42b04445884a)) (q (ReplayFast.packedGroup 6 0x38f61df83d105b6316470e8c770c1616c42d3859f09c213dc4bd9399191d387662c83bf07a20b6c63b85b10b3e13841188233045e25ec64784250062187430586130c32110c356938f016a04ea6e0c0b50935366686c809092f708c4119897912f600c2647cc8f098a130463d4c8f9906131c7084c59877e0f4416d8c77046208cc6e08e6d006209a43058e551c3a4e6471e8657191e09a46cc822d121200fc305939b12f2110c06a84611132432c05a8c58a73716c42cf84e0a73316c42cf939909c2110a9ccc491056939561df83d105b6323c2d8859f085a138c72a8978a72b02d415a4e6d877e0f4416d8c8f0b62167c21284e31c3a25ec72ac4c31ca931de2d882310b3e08cc1358031084a109c2718c77191e387471e8041272a36641558c591cda052c24093978c92432a9cac4251c3a0104116897b121a0354736889d084e38f42128e1d08ce207c4bb8795016a1d5c62c8067012131de2cf85b1084a138c2138c770c5e25ec9ca8c7b18fe011c645864908ce48329cac425007e131c70c8427084a382c31786492727486440f4c77884e109463b897b098e13147084c77846208b463d8c7f18de18b415482ab18ee30cc645803b0902019c324866b108a1d5c04981eb03f2066c6325391846208cc4ae895b00614e3e15a826900620a0c30f538d875e088402b82baa7171a34349861ea71310ac213855ca70f40b439453858ba61be40ed855ea39f114c09c91cea7070d7c20593818f721f2a9bfc26d04d60bea9bec1d303b200c29bdc5c1044e1eaa9bcc343096d4dde1638300a6eb109421484daa6e70ff42e981db212d4dc61fe81c704ad4dbe2e981c904b14db62e981c9212d4dae1fe81d704ad4da682985e08ecf1d9c41753678c764934222936581f209229b1c5a90b46157a9b0c25326bf1e142ef535d91023fdc99782530d3a042c27f51998ba2466427f512f8dc60694897535b9faa3aec2348fdaa6b30a6417f5357824a117427c53558db61cac85e93538a1e15b4296530781624c1a9a8c19306954d3e2cb859b261112de31e828c8607164c25b852a85ff0c0c1e282fea69b17440e185850abd4cae1f7932aa69704ac3568300a6930a641bb53258b124c929a3c299268b46bc17e53438fa216529a0c8870e5d4cfe7f6872ea67b03cc121533b819a090299cc51502f14cde1fb9036a66b11748915319875a4c62999c3e7073e1052998d09110be0dca982d30510f14cbe2e48730a65b12cc065532b83260902963c17b258d4ca61fb9034a64f0fd420853258b6e42a2991c36501064182832c10b20c94c861d08414a63f0f9c1c950438e6e4aaa197d043065d4c762c485f0a63716dc894531987d61052828c0f320a14c5e0bd852ca62b1a74989c44909fd4c462db92fca61f12ac26d530d86164c2e36d92a4a6131ab409584faa60f0ebc15d5305901214b2976c4b325d94c0e3a28818a6031a54347861ea5ff1b448d852fd8e6a44a297dc0f125f302c40b352f78b1244728fec3f523f940ce1d69032a5671cdc95952f587c61b6c393454590261512979c27906220d12977c0ed25dd4bc613c8344a5df038401852ed8242032a975c27905614ba61878348a5cf168c27052e5a02a1c9a971c637088920363d6887c8f6b1ed440652e18dc606941bb52df853e0dc296ed0150e514b6e07a8166a54b0f8c9528726a5ab0fc496a52d98d5a0bf296bc78310194b562db9290a5a70f94968c6850e514b3e0c98348a59b09e41a352cb87d24a62964c45b0c3d4b1e3688348a58b03c412052c38e6e0ea2960c17b06954afe03f8030a57b027c15d52bb8b6e4aba95cc87d1016176a95bc69701ea0b6a95ac7390be54ace1d08418a563021483052af8e7644a2956c5cf20154aae1fa839508294aa63978ff504a54a9e0c09016a54b410c19852a3869a4a861e582d6a53f1eb4444529d901214a294dc5cb0afa17b294cc3f7082d4a5e376872ea52b0c2c3e04237831208da1d4c3a908314a4e11b87f90efd204e4098888a52303c4123528f87ea0e247f8528d834a1b8c1ba528b85320bea944c5b7209d4a1e2db824687270fd41c98414a50b18cc13a52838c620c9c83e479180c20514046404583f201143c88094a00301f4800528182a2025293fc17120f105ce0b9831aa4fb0a3407e819ca4f701fc90352798072052c86b9260a113422404a52778c96482a93ac05302cd49ce3ab884524e3192c336526f8ea649b6837881ea4d7121c33752518c7e49423cfc6330f3d49a62e98ffea4cf1b1c18d526590221502931c055088149863148274a4bf18fc02d8446a4bb475c048525b8f92102a92cc64908ea00e492bc629249d1a0634082cca4ab00ec04951d78eae475a8bdc62922f51e5e31486450f2d461e01a8061230d494e2a8848f10bd494602d8444a49f442c048454d8a9a15242d951098c8a4422926c0592011492e3fc87eca2e313a48b8513d8ca244f2318c3270c61492643f872a8c6318c413b52478c9e00d40a690ca895b12b43415245861e0dd283ed07d070d490e3288065028e0bc404890d905294906236866aa47f0844857523da08e10d291dc07502b6084405c4045808a0c9413b523980de0d548c4523790121fba91ac277246741cc3375227808e119c9138276a4630c3c1fd8374a1a70c24869866ea45f165c2af522d87da) (q (ReplayFast.packedGroup 6 0x31446a38c6b046608c4134804d006241e46a9814f0986118c45e8c5b816a27a2628c4271ab13136134804d0061311e1e883c7046608bc09d84f105f9036e3ad80da988304ac0b04c378df20dd2619ccfb03fe33aa10bc231045a015c19c82170331017602e8d6a9137193c8654791a156036a130c05726f101760be8c470cfa01746a383d104620efc1198c490c6e41e416a826118663104628803f24c211b43c98c4d0eba13c461b84e3096a1a6a130c3bf07a208cc118805d189241e416a8c4708c2351c1178489090e11d49c78e4d19063b3c79e8e2f04c2498427891770f1e1e540b08cbf0aa21d5c44d8a290176018469292250f21311e02e82310466311c83c8c49989212046664c4998a211e46244c4780ba351c119822f188e30cc62d8c4118a249840a787930f5237941848c3705c2059c09d4c47846208cc2448481090e11d49c78e111c9a320c7678e591e7a38bc21292610f261e543d4875706120ba46da826b24a600c46928059011a33da02ecd47187a01740be938f188e00d462e8c61272e16c42d3859f0b5a46ec93c879700ca01840318e411b6232ec690920706ca0aea632ce0b188a3622630c035271e16c4118859f046641e426e849b18c24e5c7054c61806a3184717864918ed31861348231045a08cc89d84c3208a1f6c4f48b3d0c921d64018827f2112015c601818119e5317661e817d1a8e017462385b1046208b42cf8233084e31747268c611b2209a483c80311c2a137425080572276130c67d87db167a060c9cf4c61a4f21e5c0308e6509e2330a62ec17d1a8e017461e8c4718c234fc0be8d47187a01746238c5d271e31842138231046609a483c803100ae31a47108cef210e00d441f884520aa1d5c844808d03d607846324c69884e00d4649883f108a41543ab8c692276422404681eb03c23492649d17d2386396262ed38f23ae3172634c231046609a483c803100ae33dc89d8cee98cb08c41198d111a4a41e489d8d1c98bb00d48449187012207ac03181e118b9318693092790f2e1e5403080630eae42240f581e11a6631762788c9e988f4e3c6438c4718ba31bc01c91d7276602440f5806318c131766238427046208cc134863920f200c463d803300ae319462e93b3011a07ac630c1e118d131763ab88450a4e45f48d68c971926191c325867d193631cc36190da988f08c41198c7f188e1924033907918f600ec62c4c4798de31fc622c06724b130e604880671ab10d9e2d885a709e90cf6278816080bb08c4119805d06ce30cc6249079067a31021b3cd4706ce31ec337814b006a20fc422906f0eae498484480911b1207fc0328df3055236b21b3cd47046208b4119907906ce31bc31480390cde20fc422906f0eae09dc9d9831d03d607d40fd8c6918ca01648904367867a052c119823120f2475c01a8231045e422404881eb03fe07d40328d851a2238f46bf433da466498202ec05d1a8d024e033845080bb475c1b393b5007610b429185211a9a024c0a59089012207ac02e8065045a37248ac8ce480bb024c0a5809100ce42240fa81eb046208cc13582a9067a33cc02e93b6867b08b41178c38812708b46328c97067a06740f5820b0126018c6344c39a646067419e8d3686cf4ed46198c471872190c32286470c96316c6308c4506ce418c93d82e1186e05048694c398c4e08c4116866d0a4620fc61c906f0a424a1462e8c41067a015c0d053b58c4e08c411693b90cda148c41f884520de1d5c9da8c3318724a142908c4118ba015c1a181a0a77347643258649046208cc83785230cde21143ab93b5186631346228c39250a09ac6208057276f109c01853b583fe4ece04a908902a2320a9d8c67d21b54ebe134826b05654eb6212842709390786118822f0aa207829d5c6270c52374402d8d82a753191c33653a788f241129d2c067274707fc0495157846208cc8ab53a18c1a1a6a9cfc759211105f60be8d46a737053c2618a4482fb05f46b7408d80c607b404647e787460d12271c0bb0282036a0bec3bf07a20b6c3f3817d187a4e6c0278d530b3e16c402784e3098e4e760538a45029e357a9cdc0331866013c0268c7b18de322c40f87950fb2479c641417d82fa31aa647c0670c4611d4324924e82fb052c04486b70fce00cc1df83d105b616c42cf84e127364e742628c8f1ca238bc02d8f3d04c249843c787950eae13c40b08cbf00c205f43c8539d8b62167c270814b01120efc1e882db27394e6e2d8859f09c2052c04487e7077e0f4416d939b273b059c522539b80ce052c2628c8f1ca2016c92c8f3c82fb00cc1168a451432226c2628c8f01a2016439e817d19ed1f5621a87d501214e6683787a6a71f05440a58c82a1b30d948984e55846208bc0f581f903da36146888e3d86ca077a70ec5c326c137961758141061133362438e1098ef019c62cc09122ea46b23f3c7e70d6d25ee4bd82eb05ce37124bdc5b10b4e167c2d68cad05d233323f3c3bf07a20b6c2d8859f0fce379463a84e112f613146ec47e7877e0f4416d85b104620f1c2cf823318ee316470e82fb1c7a09a483c803109c6109c72a8c7318c631ec63f806b0fce119c6454e55a1b24e4271ec3c7077e0f4416d8c771c3a0bec62c85b10462167c1198e551c7a4e44018842509c643664bd84c71cdb36b41738cb69cab31cc63182e72721) (ReplayFast.packedGroup 6 0x135c33887470fb602443a9875120aa401c66a90ad1b1236b4134882b0062020463a47db846208cc02f8065006209a46bf4747808a109c67b808904e20ad2338cd6f045a08cc09e815101fe33448268cd4889f01142138cf7023602246b7822d0466041c16982b486cf0114213811b011235bc1168233000200cc01d8039006e31ac67b815106ce135c08382d31afe3144631867109e231d21b3cd8919de18e4169828d06720ae2022c11b1ade0d9c2278045006600ec01c874709ae354a3a3c22d0466041c1698d890c6e111a022cd6f045a08cc02287df18ca04f408080ff18720b4c3ed87471e7931963ef93971c5d30e625a8c8b18fd1f7e02281510fbe1d4c61c47df82a235bc2d8822d0b4e167c2d6823320aa41bc3ef8d53215a12d408382d3103e4e5c8dd47df9ade18dc26b8446808b35bc00a805500a6319402284b501de1f7c82a8c8b1c1631fc6c48cbb82a23112632c053002a03b43ef906f103e34fa3efcc650fbe46146ac4c65846608bc033806500c236c465d82f902750116029805100aa08b4082813d18ca189c9cb8cf31b1a011429385231bee39143878e34889f35bc11682331baa019c2278c6b01221d4c3ab905520de21146688cd5020e4eac88c4cd5896a135c6ec90ad1ba133466b782d3103e360a635c22d046631aa227c0671ade08b4119813d089e00cc01d810109ae3742227c13d1ade08b4119844f020203fc25a84d71bb20b4c6e890ad1b061f6c3a3c747103d113e32480531b06207c85a844e998f41cc40f4ca985a63cf263fc4d71c21318e11682331c42318c6ce4c75845a08cc65b8c63195131ae019803b007237446c18c6389ae0b4c083411b823600d4635411b84ea017402f811b18ea01fc63f8cc718c6454c6de4c7f9c7231fc7178035090e4972663c64908ea09d48654c8b8c4e10d263ac11b23e1318e2378e5082370174044808702360ad210bcdbd1b8a45f46d6411b8112017404382b90102021402f801504ea31d4631811b198e121c65f411b88c202246b7811b25c6312208dcc8b1a5a36f463d8e51006a02ec242811b1cc21d4410b808d19fd318e0408085010e017c6318c8b1a5a331c6de8c7b1a21318e04085b10b4e13ec0118d6f0cfa18e4012865b0c3e0204042808700be34dc6568c9f18c6192c01a80910ea21d5c80388450ee219ac66a86250d86334269bc0871a6e1d44803917f1a8534de8c38c6a98eb01740408087010a008c6b78da91962378463a8d171bb2192c01a84872486461c6f487530ea21d5c33e865b20aa401c422913b0ee237446f7882323aa37aa699c8150e5134a66da82e7197d002e00581bc9a4b056c02e4d2180ea47c2688c035230e02ec08d875099f70f441df822d04660404082805305ad33de118823304d6021c0184ceba1ae42c266cc5b1045a167c119810501fe015426d4ccd83e60252626c06501211cf611882331899046e131875f200e0a54148811b0bfa06cc39e4cc3890e192c92b4c9b8b92094a62ccc4918b2384264bc3e50e51324e7fc840a990715cc0d78d2898ef49849cc830898e745d48a14c5d88de491a628c2e9219a44f213ac05d1a8e31ac0a0814b194a01d461e417d808e18cc62e9284815f05f4057846708fa38d20bece0b1c3211c470a40af9c721194730405d815e394402e817d04d631cc0578e110c4e320c2d8859f09ba351c1e88231077e08cc15682ab05aa3cf413a906f107e314401884271c5e31be23386492359314679e8dfb077e08b41e6804b014e33dc1a2939d064a2c0c06a8a3c815f16c42cf805d02fa09ac63984dd1a8e0f4411883bf045a0f341198c6b029e0ab415582d518a2109c018804b014e02bc0558345148631bc23c8cef143228140c08a3c98df4e6c70c4c5198a238646ca8e390986010431990b108c63176826843498a316c42d3859f0b5a314462e913b208a1f6c324874724c246ea62ece0b1b12192462dd07524c1314623684791c15256e018842709ed068602581a09133109c27a47d98736073c61b44e3830a4d520bec05d07a20efc1e38233045e317416a817d0fb2138c17e813b027a31dc9c844e382fa316c27147d982fa316c6a384e31a860ba46b844e389e235620bec3bf07a2317416a8d5f00ba351c0be8c6f12b625ec628803f18f649843c987950eba1f64271913b1cd9138e0a78637009e31cc44c80b5088612d427186b119b131ee66382e71b7931466bf82e71951256e1e383d105f60efc62e82d512b6357c6a38c6f029e0f1c1e882fb18b60efc62e82d500ba08c41198c51006231de0538a3a98e708c41198425009e00c2637cc5b1abe01746a38231046631fc6398c63084e31dc018804f18f631bc8678c8a98ef357c1e383d105f6351c6398c6302920b9c0b188a098df31ec23c8c8a98b716c42d3844909ee316c22483bf07a2317416a8d5f00ba351c0be8c6f06ce31dc649846d08c63862649c14f192602bc0538a42992708c41198c93006131de1188233009e00c463b8c9392e608cc11780b50d5a04ea63bc46125c531be6398c6f191611b4634d1e124ed318630c869a98b7357c2128c5b18f631cc231865723b6322a62dcc6107a216c42cf842509ba357c02e83c725b21094119822f0276354c261846318b531862d8844921c131766af8233046241e42d8859f09ba09a402e804d0062)))) (q (q (ReplayFast.packedGroup 6 0x4e8a6d6c473274936a623691089b4b18cc9134da18c9249026cec479219d3666233919a9b2b005c88d483b80b220ea677c63b19dd33462558cd098c716fc63144e387c6138a6c8c5152699023601b808c9b1b17249544d8987de4b3a6c2c3e1254d360e1f692cc845701ac8a5416f845605ba3b4c2670ed10c36133830c8e8709943a142bf84ca0afa254c42109511e8621087a08f4710843d14d7f8b921cba6b7c5cd22b935ae2da919e9a9b082c9914d4387e24a4269fc08524a534de1fc9022903b08b440e47d3845e1f4a66dc5d519b51e6631c8798879b18ec1e64cf7884e33da42fc08710bd34b602d91169a4b3fdc4408d249a530fe49b64d258b92348639782510dc606942af4d1d8b9221cc43f8ff711021f44129932f05d641fa68bc3e50ef63fec80b92c7236134560c18d1187ca405a686c299221d33fe2e2929699e71bcc37b938a99df10fc2dc936699cb17247fb888119c309441ac872e99b70ffc09c825e99ab17042ef4cd1a37e1372661c2c107e20b5407b80e500620a6c1594cb7996e187c38f8313203132fe078932a996f0a7435590408d8f064c1d1834b068a1b1c188861f0d5630e2658c1ad1fcd32262df85de990f322464385b2995b076c8e445e98b6a17a220dc41b04a132a61e28c9f87720b5a641c5c7035e094263fc12902bd31ee2ea8c7582523ffa635c5df18cb42343974c638ad2407262cc3fb2515312684c85e0988f071c1fe8370987b0f2c1dd827905ad30e617e830101824afa528c3ed14a130ce1f683a504f2294695092cc94570f141dc869705b526fe59a80d518451f6e3ed84fa932b0164971495b8b72091a4a4c3e5047921261f287df81aa08f23edd103010213d23cfc0f107e209e41d2902705760f2c04d80a7068a063c875479980a60b4c14647538076189c42486490c4e446441e90b30ada024a39ec2a7212d19c603291b48b4f41bc3cf43cd80b2111a119c07702e208240f241e1846208cc0f043c78c52446213ad19d0529028e03e81e8808b011461e80a304ea01d469242759ade0f3405182750136118402e901b1abe354c23c84771cc109d605187db0b6208c42d38233013602d44ad8d47194a0f1c135937f132a0b9c6a140a39ade1f6c051867100b9028e05183cd07a2169c1e385ad0e7a017413a807b00f201d403b82fb0aba1d4c3ef8de11baa345c6ee87990a7229da3efc3cd0e7a017413a83c700f20f4403a82fb0ea601ec2d385ad00ee15741178c7b0f321f7c04f92228fbf34541738c9e8f331e6423684831c691d4e03d85a70b5a01dc2ae822f14a2294c515809f1906281a39ec7db0ce235ba1b3c63306cd0f363a987df00f6124c21387db19ee08cc11880310e7a01746b7901b22ae117c2a891a1079a0f1c1bd8d6b0fb625ec6a98d5f045e02c423c8949137e23bc0d68d0c92f702e410c82b29057014c15d47df808a30f469087df0b62169c35684f48fbf08bc2d885a7046613dc692813a8fb70054024805c842f01cc10b4367808e0d9a3cccd291bb11d4e0228c3c8d87011c31990b08ce308b411980ff0d2e040217cc233045e0be403f813a889f00948724367886a413485842178cae1e6208dc11b1412060c50e411b831206145004045811235bc08d804508c2406c6248045023635bc230901b1c3211ec72841e184d2014c01840459ad6046c6b7822d04660d9c0228033007600e463f8ca9020d01161b380450236078410b87db084e113a10bc11b008a0d9c0f08427042e113e67b80551c21085e022836703c21b0c1188233042e41e479e8e591bb236d43148670842f36b422780651ba232dc0a280911ba225ec10b46c380be021c3a941e186ce01140f086c300be1d4e0408dd90ea636d2361c1e106ce011436187db9b6a01946ec84f10ea732fc0a28d9910551b0e0f08627085a0d9c0228dd9089e25ec3618061042e1d1e0a28090842f1d443ab9007108a46d410b46c3995a3964338c065106d113e0448c471cb204f43228db500ca31620f0c367008a046c0f086c3084e33dc0298671089e20fa361c4f11bb2051465f41e1808a109c67b811b00a60d9c0f08753089f41bc40f8f3c83c3109c67b805100a6189c0f08091089e13c4338d17d1cb1113e0308cbe86cf011408d8367089e015402880530ce21d1c36184f10fb6189c33781e1802a08bc41f884520de1d5c048809500c607ac3ef8cdb21b2078461947df8fbe39523edc22f1b1233bc3148e210c8a19ac41f884520de1d5c8538095011a37cc0f590d91a391b0e02a874700a601442138d6f0fb636246778cb70c52018404887530eae41bc42282770cd60cac32386451c4a38a43618e208fb701543a3805300a2109c6b78c390ea61d5c8378845103e45f48d68ce10c8e149c3ed4c398122018465247df830a09da3edcd9d1b4a3684361c67d0d8618d486d47479ade08b409e8151028e374465884f11bd219148d6883f20aa41bc66a8cd1020919c62278015008a19c409e8151028e311c65846718236113c028801506ce01143388091012a019403181eb19ca34540f081fb1b7119c608d844f00a6014402a801b06ce01143ab88450ce21d1c0328cc28e8f1d5c42284271ade36b410b8ce50cfa196c29391ad1b92191c31a8dcd0d86187a338cd89240235fa227c367008a109c08d8d6f046208cc67b844f096a) (q (ReplayFast.packedGroup 6 0xd129edc40f081a0f749ecca9307062cca9ebc3cb06994f561ef87268b23164439753d396ae4d345ce53d18dc6363282fc6ad20bd4f3e3718d7ea79b0f0c18891131ffd37160d28dc485631a7415843b5876a1cb29e5c30f0fba0fec3908e10a78f16149e353c981ca409a9e3c1c9043d4f162e8885ea7871a743594deba6021b746f54e0b87da382c1a253c184f20b629dfc1bf22254ef636f828106954eee34b82d8a7731b7438c45b18b621572923d2470fbd4ede13f8344a76b09fc1a550118d2e0b5a256c3dd0fbd04261d381088563042c8ae423b80ea01f410e4109856212b409e8109045a0fbc0c9823b061e0fec1a2827f2656484480881030b3a0b1c1eb423b82120ac4256813d04761ab41ef898312fe2ecc5ab92a70e4e1b446c4935107860f2c188827f23060c029d9ce5111154eae22984f8847708ec05593a584fe0aea9d1c6dd1b1108ee1f783ff24224cac80890ff0475311e0e684590ac1133e281842f099d042615884ad02120c3c1fd82991a1a0dcc62381a50dc62d5c2e4939f9afe4a367fa82509be735fc946825082130ac425683df1be62ecc0848b57273e1de43bd8ce524b54e7e58783df17662d5c95391b10da217244a4814119361e2c444939e82130ac42568bb307fe4e8c3bc888119fe04245e353a3895a0ac458783df0fbe2f149cdc5d50d5a4e6a6f9c3df081a1f1c3e488811ff62ecc6f98cff178e4e8c2e4939916ad4e8e1ef840d0f8e22045d9939f99fe2f1c39786e30b0a1c629cec7c908194e6e09c915c8d8f09bc8ce410982720422158c3ed095a0ac40c986c7061e4bc2363c19305820fb41ef8279204e1c949a882d7068a03dc439887f0c6a1a3c13783c311021f44363840b1396339467f895726da27fa3e9c3ed07fe4cac80880e501ee165c2ce87d3203200c2158c3ed250a0c3c13c82991a1a0d1410482b0a0cb4cbc8328c9aa50b0b041f683df04f2409c16b80cd0d0a1a5c3478695008a1ca4439887d10fe1d343e88949250a102c49a893119ca32dc1ff8afea733072466d5397898e3f0a9c8d03f12914d567fd877b12921ca4066868524594b9e2cb92e690f721f43a687de895b21ec9aa8b9d22360f7c20687c91ff60c3c2568df31b1112b688d83df081a1f1c7fb934d16ae446c1ef840d0f8e220418783fd188e071c1ba86e30cc21cbc39685c50d3a2f1c37d84aca6ab21ec18783ed26aa4dfe0c992f0a6ab21ec18783df26fe2c749aa8d83251705ec368928aa6ff4dfc43d538f8e420b141eb538787da0a1c36f8346a6ff0c149bcc3df081a1f247fd9367861e4afc393534d8b9242aa43dc87b22364d345d95365a22645729a6c3df081a1f247fd8df30f8e220467f8729178e1a142c287190dc61cb4967c69d0d6d4a9e439887f1bb3339472842df838a0b7a43dc3ed07be4a9c0c99211265603349678bed04f23764392834517d221ec61e8503085e1fe434284cea59f064c96752a787be4d3458e8279254e0aec9aa817b042a405c38c878310fe37ca9aac27907da1c941a2887d187a1d3434b927ca69b0f7c182907f0f923fec6f9872926471a1461952cf860a41fc3e48ffb07be1c961f682790e49455e07e9156a59b09e49a852c7a48e405a872c2870dbe0d2a256d11b07be41fc58787c90ef63fec68b90e5202e1c9c39483bd178a05ec3688685095a0d2c14091bea57f1b446c15113826a444a954c2790d0a1b445284725868a0d2c61e86d10d0a1c92953c27925464af487e52a384f20aca1dac3b505da0d828c1c13723054066118831120314a861f2928ba516405a8f8c13323e14a5e142819506954a460cb9364a51740fc8d8528596661f7c60f527d963a1f7c5f65277a206005487f525d886e137a92cc3ed0d2a0a1c16e52579a2e1e1a929c18f032e00c2923d02b0819490e7fc840ca4833fe41295233a6fa425a913c5811b89489613c834a85930f2c1de83d10591488e57681b91549481e1e583bd068d47c60968030a3b72b6461081af16f5472618986cea37f25fc4c1861ea36b2ecc1c18ab4a35b162c38c468389621a0a8cec3110061466e36f8714a2b319149d351578b7209228a5c6d1069933660c780308b6316a427a459f8b3e16c466c84e0a21f09148878246a243064c1a642c9a0620b241eb511b860a2e7288bc0532229443e0288102a2130fbc123824500a243fa872c77b0fbe2c3a870c4470941428e8518ec51eb6050c76f50d9a14a440c81350d7829a3b12869c0c1204d433e18983d6a16b10942138496a157045412950898372093283ace0b069922662148898a09b0a1c16c50459926427a767cff9080d39b602a84469ccb009c0f24e61829a3a72166c0c705990cce19982dc9cb30c1483f4e55858a12b2728c7d1081539362e382529c8b102c34292dc9c833fec3944e3d87e203f416d4e3987fa0f5a71ac1b91c5f171c1284e2987da09e49514e258b52136a710c2810575386637187189c2b0c3c14c83729c23187c6f782a506e5382e1e582dc9bf7162c38e4df78da621826f9c6d10e4d37be37986f70c3d37ae6c183c3196d37a635286a90c3d379618791fe9bc30e9c6ec4ddd87de09126ecc0b71bab09e415d4dd18ba213ea6e6c3ed050e372616082d69b8b114c2b046a78d4e1aac30f4dbd80a249f23a9c4670ea536e632591429b6b0f7c9c34db180ca) (ReplayFast.packedGroup 6 0x4d4a964c4fb09f212c496449fb87fa4f224fbc9f713f600c298ac5c50dda33fc2b6850f036215124bfd3d3287e50ec1f78411130625fc9b2830f07fa1cdc88d8bbb2886042483f8349156a1f1c0cb818f1102203c2ea8eeb222606940eb81db00622f1c25985c50ada143c2a193150e614d96208897f13064f4ca1f943b17661cdc88d8bbb288604241ef907f236a1f1c3e488811ff633fc5e385d326ca2f14394942d289650e2a16c3ef07860d1c92f8f6709823daa9b2d40b0ba612ac9b286b128594d962e985b907de467c07c80e726fa4d940c7911304b14f4e208945327a55156085869d243937ce2e48ff7110237caa29c737287d51461a2863d0691513e368871ca8931b8c2b25445896613faa1fc419287e5114208911b28920f7c83f87c70f9222047fd87150dc61cb4a26c69d0e521a1435954498832277c4f1943b2896104409e9449279b17549e6544b87de065c1a58053048151262ea89df13c60fbc6c483470692015c0c791131ffe09641fe87150e3a154c4369447003e41ec891910ea6cb17541a58349277a09fc18983111bd24d92a23c08503c9511620884192236510e3688bbb25cb0f7c972514b87fa452a71cc30f1c7150fe208841927a74f4c88dd11b287e2f8a9e9cbbb07be10347fc93d2a5cb4b94206441b8b8e15b420d54418d3a1ae23e2c2b3057601e483144cd8f8a1332a1fc305177550eea1d8411161d4ed60ca93b4a87750ec084841122362ad4a1ec3dd081a1f243bd9418a877104443b8bba8f6f01f40ef43b591021edc1da87c0a8733ffc84b812f26f950de2e9825ea86b40548d8543387f23ffaa18c6df0dba37a2a17c5d522b93fc61fc8ff0a85b4e2c22d84f4a857175480554298e9a2222924c7832491509e3bc8ff726995096112821b0b0a07a2a11d02b08155086881801521d9507e0e291b6a83b14542b2541b87ba50660c19016a82f3fe49a65415889e418aa07c18326a5500e223925f00aa0b529f5c3ed050a06a29cfc3ed050a4faa661c01d005e066a20ac3f9082921ee2e4830f06e6500c392c6e3034a4e7a208c3a5082221ec1fb872507f630541ff8b8313be278c1e283c307da09e46c1834505aa1b44066940f15c24f6c3c3877b12922cec0c78cc28b47168ca09c0e501954f9635682fe90f70e949f283ed08220f0c13c8345078a409c02882d71b061b4495187252566277c4f1887b1676063c072803100fe504a9f2c3ed08220f0c13c8345078a409c02882d71b061b4495187252566277c4f18401053e21ec59d818f27c9503e13c83ed0326503c59d878307ca21fc395868505ad504e04191b6a823444c8db540f82f6064c6888b3aa81b115427c52a3874a4a8aa05c5130de240e636e91c8996f4c04341c6830c3d104620887252072277c4f18cb68837143c20d528d8b924a349974cb785820fb413c82d70d0a011465b54098b0a1582a03c22106861c62a02c4671d6540e61d09038a6ab0f949aa5039a0721042a01c30f06e150062cc824888230e9420853fd885e3a3a9f0d09700fa3ffa96fc3ed032e03dc120521590e643664408cfe9e8b3d1476f82f11ec13bae88982569dcb165c2cd84fe9db3114c652c5d109e9104639283ed1db24a8c14f841117c6277c4f1813d1dca2e0c86c8115194a4b7a772c3ed0e4a10444ef89e3045e4b7a76cc27905760fb42088c1504f24a8c5f189df13c604f403c8ee515c23bac5c190d9022a06b476c93dd03bd3bae90a93df04f20fb49ee93ed0ba63bac7ff53df84f2434e1f6804b00924f7a775d37d21d6434a772d2a300f24f8482c83ed082230545f1813d015602dc61393fd1706436408a8ee51dde3bac770835908e23b641088ee8a7ff012405c53fd93be278c9df45b18ba216c29fdc88519fd4fe600b813aa7ef171c67f81b925194fd619a83d6a7e705ec110487b87ca1a1434b872b10f630aa9dfc5d5212e4efc7ff53f187da0a140cb8344a7df161411153ed80ee07929f5c04905a94fa616082fb2082042c34e8ff59fea326a3bac8070ee94f9e15282fca7cb039401852df861e360c1f693870dba4b7a65bcdcd0d1e32da9f1c2bb05664f8603c90fca40b01e49024ff59fea4cba96fd38f0c3e37bc968c2a106e5452e0eb92dea0bf15e41034deb858240726e6c6951b991c9639282c1229608b41f6810907be09e494582d70d2a1a3c1d292a304d60a7482f887310fe1f4420592d1139637aa968c2c107da09e416b868f0d2a0e0c6728901154a0ffc65b505f84f20fb496882d6a03b0ffc82f41a981ee0b520bfc56d203905be0d4817f02dd4f2637c81db06e94d9e428884a8e4b452c1f6810907be09e41d292a3057609ac03c872510fe1f4472c840b158626841c18bdb061e0a846c183450dba065c0c7930121d60b5a392c26b26ce1c948318197031e184401890eb27914f7e81383cb06894d9e1c59366a7b7172484f53d9898a1ca29bcc5b9233d4a16868855ca2974de48a5928b25094f2e34e915c8fbb0c3c9c387dd0e3e4f2a945c27907160a641595285861e0c141f68b1d04f20e2c1ef834725160d128a5d285229549f61c1840aa2974de4182810915862f6c1c183df04f22c741f6840b0f921dec7fd927d22961a5c61e514ba02e46c40bd914aa6f30e949bc810927b61f247fd877b07be1c947aa817b202e4f629eec31102e2))) (q (ReplayFast.packedGroup 6 0x43ec2ad4f57860a2572762c269231931767628f57091e3172a37c0d515dd456634286b69ec304147ae8e951f223e6caa48f5f890e290a7adc4430036187a7abcf5f1d8a3d6c7b091591ead4e86a37810681df03bc0184c618c163182915c311245543ce30293a09eb30b6416b90f3079651ba745cedf028a05247494c5d9eb63d847458c5d1eb1005e00b8015027555662828c22aaaf0fb41a45555844a088c0c681e8a72f4e5c7e75553820e059aa9ed53d0942127c82c925f07160aea7eccfd91fbe11d475c5155a2aa13d2aa8cf9b0c923e1aaa7c637087d39b631b8e6ca36b0df42054e7d828a050473e414d829a46d4763813f1d2546d60a181471cf91e163c28250829b3b9c75f814d1cfd3b7e76f91b51eb54d7e2e1935f04a155360ca818d222541d61f6805500b241d2aa5d537169d5526aa48ec702963a4aaa4c14f02a239f286bcf5b21ae3a2a28cc45f0c1e1462aa3c18d032a460a2aac55522e1551631b869aaa870fbc116919da06246741eb4f4f85d60b9c7a7554190161782a9fc3df0815256e079895aaa7b0ad492f84a0aa7714145a95539860a2f92a9bcb49060a28a2a9ac5c32a6717843c28252aa630fbc1168615059a433aa97c78b04a52f96283850517c954b62828c28aa570924018859902f154a62d484feaa4f15ec0458507091954961828aa6aa4716fc2a04e65803e3992832c8811fee0b041fd9064aa430e6c0589512aa3f51d48a88e34aa3b04a49b7551b87fa31eaa65c3e50ef63fec4a48729019a532aa8cc5d507f231d2a8bd03b0e5154560e582a306ed544e15082b8a44713ac362844ea3b7488c8ed444f8052113c30f53f980ea4fe405c551187320a648d78c58a8cb18e414640a3aa12028a3dbd5090f6d488ea329222a77b0e949de41a984f606a2a87c0f72a1b0644120550b841e425aa84c027004204ea227c44f005604eaa83c4f1092d1b2e31d86e086371b2c18d5505834a093aa81c13705fd08de1f08236aa030ebc11154ff8b3244b2a7ec6350dc153c62dc819129e11a060e08680a007400c67f54fb87be0dfc814d02925e90d8e0dc8362a9f3073403a8222a467174c91954f78092086a8abc3f122ad520e1f483f7290553d61fd94849f670bc47d954f387b60cc2a78c0f9048553be1ed8ba89a1b0c54686459197a60dfc5ed43b5910216441da54ed87be1ca2a75c5130b6553a637885130ab5539e37886f52601539685793fea83f444ca0f8030a9c714540bc83cf0b651b2632f86c8a9c310bc2945353830a4d4aa6fc3eb23d138f634b8e3ca9bb0f8c39554db8c0a18e43e24d0d87323432a6cc017004e067a9c0c0f704911c961fd82990b923434392837286c30c2c205938106c1535e34e94bca9ab09f416c54d3887a137aa68c27d0565533e1d782b8a99b06040cc8efca93f0f84a4f9474805300a4011813aa9971a1416c54c98d5a52f2a63d03d0f911b3636685150635531618b8372a9870a641fd93e8a9831ab435a54bf8db61caa8d5c597235552f614c83fb208152ee28b86cea9731c14a5c538386164e0aa5cc70b0d9d52dea518730a7070dfc9c154b58e3e0c641eb54b39fee220483252a58db6061495254b187ee5262a2bc5c528ad52be3ed919ea64f0e641f49326a48f0f7492354ada8ea40fc97a54ab8d2e1aeaa51c3e5294552a61c294231b09529e13d80ab0575529681f8848a947221444594791ca152862c5885ea93f0624825549d84f603ec16c4eff833a060c77f503787f240daa4dc3f929330fa48785497862a0dd21aec35d1afd52560248220896f0acc25b82b8a9270eec1ba549198b20f2c686548f8d5a4d621c8c39110ed4f4e9e9877ca91b071c9a4547987ca51e2340c3151a190bd617a8680a9170e4420c44b7809a12daa44c7370be50d8e376836319fd521e1de901ca90b3fdc4408df307964192a41c2c1207a22143c39064a9031a1435d547f9fee2204128853b0e5d51f6371871aa8f71a1426f54798ef63fec80b9477865246c2a3ac3e10312405a985c189261540f61f2877b1ff6252481e8728865b1df43d8832ca097412c198547387ca49244a454718052006c080546f80a601441a2546d9f223a540a38ee8a36b051c74551318baa407a793c1ad1e4d439e1a48057068d42be00f8015020525fe672877890f71724128410992fe416c08444118b161282084c109071e04242088b5712fe0fec14c887a82130e940845035a26242ba084c41116ae10445d98109206a10445dd91b5156a0f7c7fcc40b1ff24f6a81ac97f07ce439a084c411021240d44bf841107ee04260848bbaa8d71ab48ae5469858e039c8de52c18da24b02a33c453250b174494253e582724f92a32c1b1035a2e3aa31c69d02160bfa145c19705160d2aa30d3b30e61517e163932ca8bb09b413582fca877460ca1d545b853a0bfaa2cc58b093d515e3768732a8a70c3c36f86dd1c21453e390914ea88750e488a42bd91020af434e932e857b08a47fb888119360d6c08587c1057a0c02a1fc1d703a200c2a1dc2ff26ee0a8c018435b8b9235fc1ad8250a19f1c7c867543980a2014c1a5510f8b3612cc887497f874a25fa340c0c70d014a462dc83ef252150b628a85b2a76f0fbc0cb93b6a36b46d45dd53d38eee080a66cc3ef045a16e4908881d1b2a33646ee53c9810a448a9b2c6d102f6) (q (ReplayFast.packedGroup 6 0x3e447af8f9a866b1284a9e84371d8a0cd2303c2f30c0e210476f883b9d2a3e447cd84871075210630382f309f20da439b846108a620ec764884122ba16f41ef86b71d161a14ab195610e5221cc43e92a71fee22043a6825104a61cbc4a490170a7601a405d88f8908304140a691f6907751b474a8ee91f223e6c3378841108a1ffc3ab8509230e12d462e460785e613e41d28607107612ac6e8885f05713b7e74588bc90770e9417983ef0c0e3b7c87986b68c0f46ac1f782471bba014411684f9084e5034250845308ae20ec3038d951d8a5642303c447079a181c38c8347061e1bf276fd1ab048e13e488790af1d47374422f4e6d89ae39b2341c3cb06261a0a45ec57511793a2e76f8e8b1cfe05447734ea19f7611a47de4369874a37541b442878dbe0a1a74fd07508810a1e1438640996f187c1628cb68e7b3a8c74f84671d41167e302845e866b0cd415c43698baa0bcc1b486b109f64574258859f0e221cf22cfc2f306d2442435885d509f612c48ae84f9074a1a6c36f86390e32167c8488256a2131ac42ea84fb09624574884954509421cf6385869b0c721cf2884c6b10baa13ec258915d0e221a6c31b84a086d30e942ea82f3057609fc88483690e163ffc8db83c307720d2410690a0a82b47fc2e095411111319663285e0a4470f7c8e4c5c121390da61d28ec50572388419a85d505e61adc8d3836909ee10a4a1892230e310cd624f93ad0d6e469ca1886a521b60cd482c5109874a388415c85d505e6175c8e4870b221250e42c6940b195a1adc8d386a90d4a5052a1cd1c9074a0aec13f8e210572175417986b7287212ac891848f2ab550e635485d505e6111c24d8457054e3ffa9dcc5c1211f423c66a51c9874a388415d8ec5239249449dc84ab2ab54ee61d282bb1d8a38848e483ef0572175417986b70d5a0da488784f6a44743ec12c51ff8b821cba8e4c5d5045e128424f93ad0d6e497c27386a5286216e43648718a21336241e18ffe9ec312cc27b473d9ffe167e1e183b9068d113e0c9822486d34164656885e85f3009c00c810285e74ee417942f584d250e2179c3a505e61a9435484eb0d5a1ac439e82f52392167c9088d95027601fc15c42f589e6042c2eb927721ae0bd42dd956f0ace0ae471082f924f6488c22783358de61c6217ad27705ea08b41f79109048216642ce82b90576388493d83350686113c1b494b90e311cf61d282f309e213ac358812f026a1cf47b091c9a39255b415d51c989e21ac424f849b086e1c1438584252886467c2cc91c91d8a37a27b0d5a12522556c24f84250e16557239ec135025e0e9417984f30d521ab435885d72b4a16ec08290d723fe3b1415c82bb04fe49ec39e9373201650fc2c6888f2b363d828ffc4f1093e126ca2c87050e1647faad2c3a505e60bd41f791090b3a38e493d82b8ab4714dc8a055a187de16e4948955b26ea11143059590ab3f16942d784f4ab1709acac5559d857201fcac2559b8ae2291aaccc5050a0e2cf27e9c4811fa538e61178e38ab2f03ec83a84de917b15dc50742f3a7720bca45cc8bd0a0222e2ac8d2530489563e1ee823ca87309b416b4455a1221c62179c2f3074e115408594390d6e563c90895970ace1c2ca219590ab2f48441d3822504460654971911523964244acac7192b270d0c15d558f89560e9c2ea813909ea402cabad059057150e617983a708aa042c35b95752b1e159c38594392b23435cab7558f98c20e9c111822505720aec14083430d361c6430b954721f555d663090f3074e175409a9575044a1614385845f06963f8c31c869a916b15d445a556da4a2556c88b84de946b494426f42f388aa28d4255956d074a1adc34286930d1a011476282b9057601fc179827f24a2562c87c84f523961694881911505ee0fbc9fa8ddcab17109c331885f2816187aab6ca350956175427a83a51d8a0ae415d866304fe55b251ac455074a55cc0858ec505720aec35b827f05021a1487990ff0d36435cac58a351f263dac7498f790902283c51981ff1c3928d60858a350ace558c64d8d8d0f0e1b8c7fd87192b1b1b443914a35946a140470e8a32ab171754ab68fe2ab13019c6cc5439a87243faac3c577141954ae1f792530d8e54aaac2c2b92b071adcac0d0f320c555fe3428044a4571454915557d948a1404521557b960e0c145804a359c3a28d2abcd251069555de331938aaaeb175444c954caae741c421f90930c760d2aab8d54f0d6d55ae2e08c48aad35524220445588aa4ee613c83a5057547fe9dc9115233e497c223834b056e18140cd90a100fe418c18891ff2a114ee613f805906953b262bb856915bd31760828ec888ab042c35b83a50e6e3b1415c82bb08aa126c24f842524be159c382870b0956135c27a90d70b42175462e91c927160a7470e956888ab0e9415d828104fe0ae403f8ec50e6e1adc34280450216109c27484ef08aa4ee42b3870b2ad6445486b956d2adf17042ef88251fee326c514556d89de109c03f813922261cf40e89058aad7159c085955d018204bc0988c5d1c3a552a9dcc427094241dc92f868d27161b249dc5569aa6e28c2ab3c5c12acb0f7c84d507580b641d2ab1c577140555862bb8a0098d71704635554987de065c02a8240a1af552486b555f8e1a0d32aaec3ef0d8e0d241a3826924a5556e2dc84daa31b) (ReplayFast.packedGroup 6 0x45fc1748ccf0cb6554c30f8cb90c72412466584c1198132be21387210e3e09a465782eb1b8e196caa9861f1b5e18e48248dc3098236da42cc29317ae32bc05a8db702922932051c2ab2aaa401c05182931a89028e1558d4505560abcaaa8cb305d20f3c1e483732afa16ac0518491225a13c41198e671c46148c68240a385560abc17083cf07920dccabe8427009a1c8438f82690e3218f430f842708b6216405893bf014532ce80383c9079e36ac6e7915f1a3255841b98df106ae025c8a6806b1bae32ccab7957d892615441088858aadf377cab78dd32aef18fc2b1556f809a148c2908ce91bda0d0cab6c209220d558685987210b5e0f542d2859d04d255846ef90e31bae109c32f86c92aa618f46e985211bd9558685991a121c6375aaaac83d0cde35b2aa9c7210e3e09a4212863f0c3d551617384f1199155068a191d51ced54f6324864b1b65389e31386251c4d09d603582e704e954a61f58240aa43197415a54bb8a6e194c37742758c9609d2a5accd52943426420553d383064f4ca0c547b8b6a44a2a36c3e9082d517e0588164a887170c84e54398f921f3ca18c77b1ff6202c9dac1a323614e860c18d1120a64e328b7c5cf07f2425a14ac2eb0ca20a548b791eea2f303cc26f50df806a45e232bc65721bd4e362b48c88a67f171499f907ea4670fe4919535d835a4d7a998c5b704910cce1f683cb066548ae413877b1ff6252464b80cd28f54546688915104a1480e2e083df0bc22094413882f11023fec3e8872f0e4e102c37186d106fa1c62204c37f081147ee97a86db26093ee61f090169d473a8c27c4ea19d42120423a8fb8a3d3218c3774dad807236b26cac22d1b291a061cb8680a2ab0e8c9da441587d61052847c3e923d10f46098945e86330c64a5d43bf87a2011434283bf05b50a5e03982969873517461c4fe38b924d727afc07d24053c7e055938c98c3021499848cf87de494c363834c905715d42bb8ada8d1b0f7484742cd874a0b321b5c23129690bce0948164859b37541668ec50572388415d827f245649ec27984f1029a0484092869d05e6127c1b5842b277247dc37c855a86d70c3c35294311bde37a4a5d80308683154476f43378ba24552166c14d02ca0484092812b02ce0b342138fe3066e0fbc07580f32aba1b1c36f90f50d6e12848fd90f318c24e8434d845f00621c8428a8179057256141b59542866f05340b2812102ce0b347f186b71056041c346869309ae1284ac582b8859b05340b380cd09f20484092812b0252042cacf87371fc60b3424f86b70d0a47ec0229443095603cc27a85a10b7a174415d82b90d0a09ac19b87190cc243f47af830f23ee50e219bc26b066e0d0c1a083d708020dac1508f1f1ebe233c8fb8e1ca88743e463094431bba494c30486170d35510e4158106a743318492993a0a853109c13595769d5b3ab423c8ebca81b0d1c8c3d24d06893f8e0a6922b024a048435b8ec505720aec13f8fe3084e198c36380310e161c14a5d955d2716554a7f1c5d7029a0b3435b8e2102ce39b424d858d0ba23f8c27a84ab0d350b361d39187059a1ab415c940d05754d860e79164a39750a47f45187859a1a94358814d0ace48ac085812902420e8c15c8dd51c420aec93d827f061e1c2c382858b1b1211142e08167019a041c98785990d9e436c2ef9361104a209c1dc83d91fee1dec922823d034a3f9c483510987be4492166c3a7029a442425592091d8a533c98386b70d1a461c08581290256049409082cd239650361d3822504460d0c87d8718a3971adc3428045260e09fc25583a70e6e159c385858b0b0a217c92885c121f2567c27a91cb20261684066940d061e54847af94398bbe209c7fd936107b21ca29b0c5df104e1dec1a4817b26c208e4483540d8b8210048318611233a0f6469953ad99fe2dca699cd330bbd461e27c8dd12942461a915c165029944261d38dd5221147de2ba856913d939061ef8e40a2130e9c0a68ec5299e388498386b70d3609fc879861709624424043910f230e04ac090803120ea54f442f518782c2374473684a110bd443e2c5858508bd442635b8e210d36185c76284f91fc604ac09281210b42567401886c7031a07040bc508fa84608f283ac18d245540e6247858c85e7170434e8567211d0536179869d029a3fce2b393b886d3045470e42f3829a0bcc1b487371d161adc38885670d0a375451485c30bbe209c7fd94ed14813ef63bd8949019a0fb416d83cb1a2d3eee68b894907963fca45ac2eb193520ee5ea93f717c1115e42f84f8829b0e946ea814c866b16942d784fa856f17442ae414d829a1ac434e8335074a08940c9819504460bcc74582b7107622d422b907b1f7612ac26d8e2108893eeeabe884c88af109c84894310e310ade19a83a5044a0da40a686a50d5a127c9d684a108a6115ca9e9555086e56547628dee829b0bcc27c8427066a0e94112819304460da47dd90910e3220ec36e86df06860adc2e8915d259204140a688b4856f217c15b4fbb844613e4042842723ea08940ca940d0942114caaa86b70c6e111c7628f5fa71633cc81c4ee98b4254a276fc08508bd03fe00f801501fd3176331861e91f32eac9fb8bb89083170c3bc877b1fee209c12981490bc11a0e6f988728c0f09bc3414335874a0bcc30386b10d5a3a2c19a88bd1d2a))))) (q (q (q (ReplayFast.packedGroup 6 0xc43eb84a108a91f5e2d283c90aa20834886812f1ffd1cfe19d8d5a8d9300ec8f345f58676098c13485f50caf18fc33d8d5a8beb17d421a829104c60aa432b863905060a047018e1f1bce39dcaa08151108a1d5c2938ccd012a340c6658d308caf17d421a82910676098c39082690cf6391c70691d500764e9c41f8c8120aa42b425a86571c7d19ee390871f084e31722fac33b04c61c8438f82691c7639bc21386630cf510d6148833b04c60aa4390871f04d2190caa984350bea38ec73784270cf718e430f45f584c60aa419d82910c86554c13484350bea1c8438f86470c8a19ec0a886c90c72187c2138e430d62392a364ce031f4e39dc33788450eae14846668e6306ae34c233dc33b0e4216bc1ea85a50b3a09a46eb8df11bce109c31c86c8886b10d42facdf51c36374c706864702a238ac33788450eae333468f855905c510d62fa803b098210d43eb90550ffe20fc3378de306e70544284433b80e60cec61f43578aa60b8a19dccb51ad90b8e38f866106de1bf2131cd4504c60a460398c3e84c735b4131829108ea019443a429184c6401c41e8d6d05220b8c19d842d0cf6393c1b98487210d0cee19d83568cf7122441a42e384c6401c41e879d0eae35b432582910e1e19ec33480650c4618941718ded1c8e39dc24390df091e406c64c467b85221c3c1319007107a35b41abc64b06ad195e169869a84c701946b68263090e11d4266cddb22fe44f472d8e3109e23302171c6251cb9098e148833b1ada195c39f82e304c635d2171c0651ada195c6a4883d227a45fc7118cb909e2477c70642639ada195c39f883f1c4e192c131841d1bee35b432b8d490e7e21143ab803b189a054441f905500ca322c86f867105c644f434384a5099a19ea39fce2724e10cee38f833b0c7a1b8232bcd4900ca35b43258291227a1cfc72d81510cae0cec19c8e791a0a189401b87718cd645d4626465780ca44f48bf8ccf0c7e109432591890e4216bc1ea85a50b3a09a43b88e7b0d92390c8eb90df012a32543cc8e751b7220f48598657036234d403e8cbc8ee3019489e917f199e554c37187710cca34d40408cbd192a475c86f4cbd80ca1e640608e7520f236e40b888451a0a1d5c01b80908e7f35b43378d6d00ca1cfcaa986590cb645fc65e8e491c621dc40a88d2323ae01f403290df0122320401b80c124fe33d266bc65b1c75334e0fc8d00999707ac8834cb588ea19bc23a80670e7d32ce2438e129943192c8ea4859898e10d232fc47b1ca50dce71b8e171cce196caa9435588c24942149c48124a90a4615c807385560abc0398d6d05220d5414983730cbe554c410c8211c2e11e4727437385260dcc71b84831c610dce238846d1c9d0dc66ff84711bf10a4e23091a124a254f414984671a3e36bc6fa915f200e20f438083579c4e19a2149d53d05250d561488d6d00e6118415782ab06aa54f49288357052737e46d98d231c1a0a4c8af435788ce35521aac2ab055e0a4403984610b4a16ac03d83550abe45dc1e983c905fa16942d5855f079e0dc46b38d491a9e35e46878d451ae60d5c29d82e917b10d561488d6d00e60abc1558d611a9e35e46878d4508f2191c8af8d55200e44e441e91931ae90a4e803862722d90a460398461055e0aac1e483cf00ee0a44848837305261544abe917706690a4e1aa807308c20a4484884271ada0abc15587210e3e09a438c863d0c3e190c32d8293104311f46aa42939b76377c6ff8e6b1cce385c1ab82e90c4e211c1494355aaee0a460398d6d08c24944051c0a308da11e470640a39c62119c7094097812e119c2388e16812f38dc23e8e0c80e701cc05180971c75028e03995550556477c6df409780e6555480382af1c020aac6df8de3014634bc38f835519920b9c035822b0522025c321835119ce39ca1aac2ab055e01cc6f184272aaa401c7008dbf0e4216bc1ea85a50b3a09a42788e710ca20ba4149835506ae1b2473943558c721ada051c06f10420d5489e8e3b052255147384073aaaa42cc80382af05560f241e78cb301460dc4665864b22fe2164039806f247244f465a8e051bfe46042788df880e71c7c2d285ab1a3632846958cd31a76335c691855d00e61bf489e86591a69335e39085af07aa16942ce8269084e197c36495530c7a347c2908d3899a734ac1ab914519ad21668bf864b10b2346c6508cd31a760d5c8a68cd78526348c17484f11a69334e8d090e31a45216632592390ee238248d090e31bf1028e15580a30c86192c42c953c81470aac15795551966401c38f80a3199645fc8c4835119a6335c32f8ce78ab21bf266bd0b3200e44f48c483510e3e335c37e865921c6390a66bc53308a2356a669d555200e44f41578cd3196a381427891df1bf1334eaaa9007227a42cc04b8cd71cf613c48718e4899970aac6a248598556109c02687210e3e09a4aa9861f1b5e18f41408dcb0a4e55b467340a385560abcaaa8cb3200e1c842d7871f07aa16942ce826901462164213865f2342156484886c92aa61bf431e8351199636ec6d785211b95332e8bf829305d2332c6628cb90a42334a665d5071ae52166155885881470aac0518858995f16042ad48599ab601cc6a240a385560abc0518d451a9e0d5c6bc40a3884e0f3c1e482ab055e0dccaaa8cb3200e1c841e9871f04d2028c17d8859195e) (ReplayFast.packedGroup 6 0x16e4079824888270e242094dd79bba26da6d5c3e71b55373e2dc933c9ab302c410d49af9b9e02c44d7858b13e2109c2128d591b873ddc74784751ef935664d7858b13e2149c6e1870b1ab1374e2348e969b87109c2128e991b863e2a6e7c8c51b9726bc2c589f10c12186c18e86e10db6109c2128f7f1f16119c7d04dc388d23dfa6e0c3e3205136e680a92f49b6740ac80b4dab861e0e241a44d6787be49f26b2c3f9264135662138f8f08ce3e924e1c3a5244925de82985e288570694371856083d333ac0f48d1f2586273a0f4c1e9085633ac4bb442b9a3e447467589f10856270c6a9c827199f3fec97a49419aa6177a0f4c1e9093233ac68f892683d30e9c215802f004a00741f781931282333c36893511b120f0c1878245044a484410f932b0b2e07a47ff815b04f243fa6a9d0b523ed250618e911d19d627c44a088c4999f10ac67593d510fa202c68f89c393da47dc644442b99d6109c9b0842b1a3e270a215c42b223a26be6758d1f13e12506059844e885733ac215894106fe25de68f89ae928317041ef8cce88570f7c24c842b27aa1b441d38ceb1a3e249c9a8827912ed246e28285e0885721cc43f87d10816246c440842708561704672872f0dc6156c89585972026241a48dc8811fee109c9b083a71236064c2e0872f278e1b8c4a08561034a3f9a667c40b0f8e2204667449d816a127269dcceb216a273a69ac5b5215121761fc92688ec70fdc862411d90ba1d8c08e4d2f8c9219a24eac42f13a934ae2cb82449a3719144384c8ba31e14aa4ffc1af1df517961ff8ffe815f02bc24c92fd0b6e447c49340af884e10944ff8c8b0bca02bc6ac84631a55322e2138d5b08ce35b22f2cc8b085210ac67585e50bce16ca675c4270eb1322e4ff84271f1e322c2328d2b1f3d27fe4ff8427084a35547c18f771aa611ac68d8f7a893312642128cc31ef1126624c8cc319d6349e2338f9299d7109c7c28cc3893232ce213842519663ddc2368f7c9967118c23c8f889917109c2128f8308c63e3a14ac06b052923de240940490eb322c68845d984ca099c1db44998bb223dc6758cb31a4e52b443a88c5198608d4213802f003a109424c80b31202066c0c18f12998732cc69388f70bb208d46978f050b16330a697c1830b162402693c8f71a4e34ae6af8d611a363e62693d0b50bb1348e2b390b4996723dc6658ceb1966209a68fc427084a02dc24e4d19884e10946e04ceb91ee27fe2128f7891ef17641f290b519d623dc2b385810b0e162c4ff89010a1e346268dc5e70bca407a680c427085217546804d19a832060c67cc77d101214aa47bd0b50ace23dc6748cf89a0304a427b48f7a16a159c47b8cf9904e335247bd0b5084a1dec7fd8949192e033434284df11ed33c61f3841691ef34542c588f699d7176485a8567084e1094a568cb3104e33ac66a8dc1118933ae2c390b4918b231408489b699d30f943bd8ffb27b22522673c69d19a717043984ccb8b82178265ac4c30982312a645d03f192d176666589f1196a08d421285d91ef6359c6b28cb3104e177c2de8c8b0b76407a659c77b1ff6344429391b08bb3332c4f88cb510ce47dc65988850bb2333e213842b0e5e1b8c90b4ccb996a447265ec6d102f64a8265acccb0ace32d44f48cbd046a089c017801d084a333c287858911e6066c68a81830e6a1de478891eb1e29333e6658567196a27a465e822713e2177c413877b1ff6252464b84bf0a1e1eaa665c567196a27a465e822713da15f44f885df104e1dec7fd8d11129246c464b84bf0a3e1eaa65ec5c513da15f465e4cb5996a322e64585b5197b17044f84cb5884a322c2da89f12456177a659c8670aee47dc41388f30bc216f42e1938903922532645c429084a4dd426e8c5d8d0a0334625d391192d21d629085232541219e7fd877b236221662928d10908f44ec23c9046845708ac2fd868a906b01840a384870121200e033803919d51f5e1f592988bdb173c2f6473d9d421cf20bec4c302f9010631680408eb31d647cd8f9108da3e1a3eac7d51e02148478547d58a4a148c7bf47718c5e42c23acc7591f2611c47c24759890611ac7c4473f8c523682364c3e5205a325a338ce6d0d6d197e32581510ee117d62d785a5218111561748670886b01b48c240418082216219dd0c718a611d471842918b4a16bc27f42838dde19cc433886484c7211c8bf407380e6098c141873f0cc6554c148833b0cbe315a19dc48108f2314a148cc4b1966386a141c73f067610d4148826304d219ec31c827d050617d422a463d80c607cc14945f5827a16bc2ce8ddb0296051426d8c8521fe330222ac26904c619ec141863d010e17d419d843505220aa403984551ca637f469391d71999115672e84550a4e33e232bd1d7012917d66aa833b8676098c1348656886b0a4419d8263055209a421a863d0cf637e471d8dd702a219bc4228757199a025469181eb03f241b467a44358522098c154807304d210d42fa873f0cc619ecaa9862105061d643ea866b107e211482a87570d9237d46e98d1f02a233323eacde31c3634bc0a8803b0982018c3ea47598cf6188404384550eb237d4703852719d91d6641a81510eb214243eb84c10eae451c70d4759900620043ac8845012a450c66948359ba637b42938ce88faf142404a84c103f233c222ac42702e2)) (q (ReplayFast.packedGroup 6 0x241c25a869b0c6a39742908966814701cc79e8e13008e0f4c1e082d5103e1e4c83787a9107e45f405188210902314c024807b04320ab405c8db7027a0ba418449738e0e397a4b3c7111c9d17d603d85f492c71c44643494d8e2231524a0c62d1aaa25044a3c0731a8125066be84790d6235cc490d17d11db20fc472d06f0d851c361cc90628c5b35f4039862d11ca1c3432048e59c36236400e8e1b00e6362c70f862f1c2616742d784db07a60f0416b87210e3e2ef44b984c50d6e187ca908c7d21b644d46d782751971236638888208c5b16742d784db1afa01cc46c862d11da1904472892112823cf4023939292832484039847911be368c29089398e22364a490c01d00e60f4c1e082d70e421c7c72984c1177a25e423186b719ae187a472c01d0b3a16bc26d807307a60f0416b87210e3e190c30f88e51ca613044bc48e584d6191c32588e51b6e13044f248ed8e1a35f2472c47910421c2472f48df8c5a011c90648d98e1a39dc29087111cc520b689f882c91ab050463b48b980e60aca459c04b00ee082405c489d803a16dc2e6812f113a0f241e09097103a4004122489d803a12ac2db822d0b9a16cc44e80f9222605d60ba902111530ee4122489d8b6e138426e8995201d22661ee823d0ef621049ce4895870a272a11cc1830471223e270899520cd1826a0b8e588933007416d82d701824172214c45b233103be1e583bd0689038e00e80e301dd109e00e80eb2115078606f819880573b2401540af803a18e49d8405d803a078402e402b985a15b45704025871a48c200ec01d104a02bc01585c11ce6250200ec0af00563fdc01289af19d6007468f894c884b083c38d41e9873653d2012c5c11c4e094a00ec939003a348c45c401d893218246738025003a109421488ed124222cc2138825104e3fdc7fd81e91a7616e497a89a9111e160405c89cf112a022c0a68eb0911f33ac4a341e999ce10a421388251fee1264490822d1ce6251c89885a503d22262214c6090852223c1ef8cd5104e20bc7fd87d127aa1ca420586d10d0a0e144548c33113910a621488d52ace3d5c1ef8cd518d620bc37187d11ace102c4b3837d070a0a641fd908312c510a6ab3830519aa209c4178ffb0fa210a446c83df27aa1ca420586d10d0a0e146198988885307a4a5e8827105e3fec3e8842911ca0f7c9ea872908161b44342837f1866237a214c82f0fa2209c7fd8d6707be4f54394840b0da21a141c28c331345109e0f484270852388a73accd5213242e2711c5df0b7a13d26f3d1e5104d3406160830093bb0f6c680442b9fee22047f3842b0e5d251e67388ed128e320c4ee4d01870a102a4f8c7d107f6102c1be94849343387489282eb277117962e985e48c1326bc304461781120aea304c9391a0218244a681e9084e10a471184f5021617444d08e1c8c1307a421390f90c12379c4f8460983d2185c30489f11a861a6c35b49f1884e07a427c810b13e2348c70e49418bbe159c4a04e7383d2109c2148ca49c03042c7004e6b87d240da1c4c3f50711399e77b8fb31f81392e1fb90409c570fa499b4e278216388e0f4842709f138067a78f449bfb03c416a491b8b82246a675c1e9084e10a42ea84f49173159c67588b887130e249224df18e6e1c6a6e5c12b05fd339e0f487370d71330e1f591fc99671cdc35949e987a632ca4eac7350bdd07a60f48939815e00aa486c50f030a47ea479c3fd212d0c0e287818306061f0a45cc57711e51f5e39b87d683d307a4486489593aa273a0f4c8b91a02225434e893903d227a47f98cea83d324e42e0869d084e14044a6932f277222242b3878b04a6094408581a5250a07a44d049398d3a24e245cc8950d3a24e445c496f87d60fe487848b99172141428389e892bb067c12449279d9e320a209c3e70825225644a890d8d3a2132483c627008e48f244ac429084a243426d955b112a126434e84271a0241ec483810b1fe9179609385e4912b1a7444a8507093224e449348958932225249ccd23277124364b78cc30d2e24346f38ce711121e2c49c889d269a1ab44ae4d27aa2e4cba4b7c6850d2e330c48686b129be349c4b787289a4f21cc4408ce692df0f7c4b74d19819a058a659c07305ad27de059816493e3126448349ed80e60f4c1e082d693c70fac99b49cb9926320a4dbc399269126864d088f2935f32cc21384251ef2349c7c249a18ae227b24c1c3dd2885255e25e91f8926b11d475548c5a372177230dc7f9105118460d893d28a5b1c2c24b449d87fa071c922420781e2058a017d47525ae14b2015cdcb118a34644f88207126a23144db89af005e009400e84250056379c0c989f7085e3c02103cdcb118a3464a4489e3093a26dc1d283df0c2e1844304861b040e26848df82790f8a0c3c6c186d10b1a27ec4ab89019a3a1c9a103d48913c6372c4db88c5074a34644808983093a081c1c189cb05320fec2c686f92105081e04489010ace52244f183df135e081c3bb87cb0815260e6ea8982893b109c2128ceb093a27c26e5cdcb063a26bc304802f003a186c370819f1bdb1b6c7854de7885210946f1c5b901e613726efc42f1ef1347e2c58d1e8fab1f547834dd7a0764cba4d7c9af126b126449a49af9bae26bc4808185118a165c213889920f6340434e810b1fea255a6ebc9af120205ec0c28dd69bb7) (q (ReplayFast.packedGroup 6 0x1cc1e983c905760c04095916b19be35d42938d54806701cc1e983c90c82443c15d8301009e04ac05c4007812e13341358003006619ec31d87190006025c266826b006619ec31d8073079e0f041a3863710be001c2fa826b0cf618ec06d89468067007419a8097000e13341358d6d000601cc39085af0e3e16942ce85ab006646ec32481e105c60c7429b86610c3e208c31080a32232016441e90b32302024c2288d131886017c03690fb06de05c41048cab23e2418229bc71f0d961c62171c4cd066a00cc2d585af00e616942ce91bb03c2000c04b800707820f3c17186e30ab630148c3871885c700742668335006616ac2d780730b4a16748dd81e11ada001c13587210e3e369c330861f04c718848a041e180e614cc29b85391b4e0b8c6894033803a000c6b684cd012e001c13580730e421c7c1e085a5079e16ac31481e10c76493430f83450c861984336855b107e41bc0198c0504ee0a840218bf30dda3422019c01d1ada18a400184cd000e1c7c390826b012e078431d861f249a198419a80332b4637e41928cf4806700cc70441e1803a000c266809704d61c8438f81e10c6e187c330871883c3000c6b68629099a0cd400381e11c0638fc73b864922320c9c41f883d20de42cc38c82772302000469884510a660b8a0f0c073079e0f0400183471ada18a42668335012e001c31682630146192488c8059107e20f4422906f21661d5c8d991811a9e007413583271b5a326469c8c5f010605c4104803103c202e2316c073079e0f040018347000e27a45d14335812e001c6b6800300e6364c6ff86290c5a38dc88c883f20de429c67e924d066a09ca316c0731b26000c04b8007099a09ac1e083cf0cf6217c31b863b068e0cd438c85f58df241646e48ba2812f001c6b680971c2e476403988e51b25025e0038d6d1afa025c4a38d550c5214842fa86470ea6391c472862c8c8f18a462788ed223117d62fa8d5a8c5b20fc9d486ff1c9117d629185210c521c7c3248da522320c7441f883d216646043168d070dfe1b8431a85f48c5b343c2d3c1710412012c2d34097812e251a1b8c01d07aa0f24060815b2002096a04bc00300e60aec6b684cd04d619ec31080071aaa011c91a8d6d000e1334135867b012e355442f8d7d063a35d429186350b4a16ac37f855f06e217d402591068beb340c684864711bd0dc62d585a50abe082466f40978a423552003cd6d104235f40018d6d099a025c3688073079e0f041a380071b260cd431687190e6a1b8c6358ba8800f11c42418e310906025c368885f000e396c38c86f90d5a4162003c69d04d6001c33d409784d6025c6ff83711c0e11f433d863b1be9025e13585f508e2120c23e80970e1a3974317867b1c6118be31d86351c3d025e241847104d618bc00e87210e3e025c7238e430c76436a386c5f508e201cc322870d012e391c6c7924d19ea21c483990a68e1b17d4241826b0c5f19ec72e863b104117d67348821003a01cc6c9862904d61c8438f863b249a187c67e86432435133600188b8867b0dfc20543359bfe0c9c73440db81b6353a131ce47064e37e206ec3831ff1036e1938d74814701cc0518d871b460ca467140a3a1860c9c1958cec806701cc6d383251a11000e0018d48800f18dc35b40039afa028c019804f00061a1480d9133096a1ac413182ad0b5e16942ce85ab000e3234642848312c5001e0398335000e3cf419e8d96800f00fc06e8e531b7e053c1748c510612001c06d87a681bb0df46a292610f261ea43ae878f200e00fc174913d060e001c36480dc866b01cc7388d9f1b8e18a4930864b2431098e0518003203635f4358822b80e635046b98d6d0f2e31b2001c0a30066133411582ad000508ae02785a50792542c63a80b8800735f405180330456098c31685f506760cd4001869d0c522d4499788890f16326c13a8d448beb098c051862d0b5e169427a84f70d3a042c7fa8b50899b17d401942639afa00cc388875904560ab4131833b0007394c737862f1b7e3324173806b02920c243d387a520de1d7c00190b084c70ab41318db709061c446dd4263845618a419d82631982120c3888cc484c7192c131422b80e63cf46cb822b067b120c49c422b8b5616bc03985a50b3a365c11591bb1b36188c1568d8104ea32ac19dc4f10d6d08ae0398f3d08da366c3118da1107a0ab48ef8d808067028c6be807304560cf419d8f3d1b2e366c6218d8f02a2019c64780330fc10cee266833b0cde20fc41e906f2166207c0008039230a313a266ce531cde315c71d81510c5e11bc401433d8d62567a115c0a31afa01cc115833d1e7a314c3148039103e41bc41f86690c8e25ca19ec22b11b218b461f848702a2290c86a86b684570cf446c80731b2e394c7378c570c5e054401c90b10f1e1e4c803884f0f520c241709263096a456c73884f10cb633241158dbf010e1c3219ec8d90c5a16bc2ce84e1099a394c7378c57191a13140a88a45067a1ada266c8d90c5a133448389411869241e2438151120d25060a78907090e120c4a649078d6e0cf452144cd889201cc79e8c53190a052c9308c770f1e0b8480384cd1b6e021c331870c899b019426648d98c5a01cc390871f0c6e1a6ca1482b48c5b01cc1e983c105aa406c4f440a39ada18b46be80730e42250479e8e130d62396c32280a311b2) (ReplayFast.packedGroup 6 0x248e65a8f82921f0f7472849098a1e00ba448c0cd1ad51f861c58e14881f0664207837d114a336413782690c3b0d1c65e8344881f22941d288a503320f741348cab258225320ccccc1118e066420789310aee0f7c136826919aa001c4178cc50d0a1f447f789dd1225182e371912c881f103c2da860b003642a42c3844520d203d466246198f8e3fdc4408c9e881f24a439a86190c26182c30e911f12461f842178f8283333304448826b04d24ebc1be8199060a243c4848db50d0a1ab43a34199a75e0df400d802d04d2103c3e48ffb27aa0e9479c891303320cac77e4ced84d609a415a4ceb8da20ebc38c4ce786fe338e1ef902d0e4d337e1d3871a99b30fb46624cd78d620b62664c68529d933164688cc1875e4eba468c8d1074a4eba65cd4ed10fe1f444afcc8d081523464af8c7d11a132de18592a4995750d42054ca787ba508ca0d4c9f9936518c9974c9d834a150a63cc26b04da0ffc63c4c998aee177a64ac8810f820b943984c938b8642aa648c69d1cce0bac1748ef498f3049c17d49ab84da09bc1f482f52afe0f5a477c3ab275d236e47489a50c16006c016861d0dc2067c64848a5a5ee182c00d802d0c3a23bc2db88a50dc2067c12283f11bda061446848a591de236c45292d512bd23be97b860b003600b430e81990dc231e4648891303061cd478748dba23e182c00d92f7088a00b40cf861d0dc204f401180b90e6a09a447789ab01163ec446d49ab9d1e3a0c2938e9891df006c016819f0c16187437088ef135632460c28dec991f16dc2f74c79a5ee31e2643c3af190d32361be93ae990f02c47624c85a996496a45cc77b1ff622e2640d04b1a2118462b6861098fb4bd480a89dc98f3236ca5688c698eb022c82f4c718a1a14aa636c1cf22cd066e00d802d04de09a40cd834498cf09ac13692d8864b0c9485381fd20f9317e11683f507d640c2057c3fb05820c0411683f107ae0c5418b80af01ca03dc0184c5780fa021483d4c55821229e2629c30128ba0f52080c01f002a0402628c5d108a6448a627cc9304a1164e187838d069108e60c18239085e1dfc3be87f91012132c2c9852a98870c1492190aa987f0f74442888911161dec3c587d1047a326c0a0840c98731414a214c35835e15c49af4c05825246da4f4c69d09f1279694284f9034a1a7494649cf8a06377a3b3c76702ad26561f585b7250e265412249af8a2a074c2af49a9804e00843e949a38ae232224cad16f00a234da4c4c3df25ba10324bcc5c112eb1d2497a497388a60ada057c2c105f640bc05782d492e30b0407281312659259e1d3821e92c70474351494d87ba36cc85c49478d0a3fba3c7cff71fcd19561ed94a8805f0624017441b835e106a318c6310d7a1e3c32a86ee814302b405080309283434489649398df2073ca0442938c4e0194939829280a30304028801c920f3ffc306c3b9048d0a46306838f061e183c30282908e8f0b0464f904080d701ac89e406180c21d1a476c67d0cb6017a472cf971dde051c74d48df8cea02fc0a484b90a121e8c3fe48d98b0e1c4a467c7350d7121c62e4887089bb1de443988b8887310e407c84dc913b43bc11684ab0b9a16d42c3857d0b12000c44e85b32046448c8db817707fa511a45cc949192e03343428d6a90e33fdc4408c9b0e62042c34e8d6e9047143c2df85428f0b170c3c285dc904311bc940401d803a4002401c01d24651f8600e8f5a8fbb0074ac847d3803a55723cfc01d119d1e5e00e8cb68c0f007430346c7803a1b1a3aec01d2a551d4e00e954c8e7f0074aa3470d803a467237fc01d2a851a9e00e92528cf70074a1f466d803a507a16fc01d05bd195e00e94e68c8f0074a08462f803a50ea316c01d28a5187e00e8cd88beb007496445a5803a37a22a7c01d1dd514e600e93be8a6f00749e644cd803a460a228c01d22250f5600e91f08593007416443cf803a1f4a1b8c01d0fb90dbe00e8c3886db00746794357803a4ec219ac01d0f3d0b8e00e930085230074708425b803a1a9a115c01d1bdd078600e937c81b700749c540a3803a4bba04bc01d1ebd024e00e90ea80bf007430f4031803a00c2019c1510cad001e2e08d328007000c45c800300e60aec049805f1afa000c003803307aa0f2403c8097042202c4051822b04b60a4204bc09300be35f40018d6d000e00cc04b80a300e6356c6a08d731ac2343c31480711b51028e1e485a500f2017c6be8003000e00cc2d783d509ee028c0ad825a8147007403983d3078235f439086b105ae1c7c86d8093000635b400380330b3a467c5de80a318d9025e00e803300e61c841e985af0e3e0f042d2859d06ae025c86d86210d620b5c27b80db233e2ef44ba8971014631c46408c91190a327439f86490d0e20fc43086e52281028e03980a31e7a38c472b92610c9241cc8a140a380e60f041e784c3098a18bc7018d9b068e39dc1938ba2812f01e4019826b012e028c337883f128e41bc06d83c10b3a1e5c63c90a718ce012c12390a081b7012491d40a380e6390c6cf8e050c52446441f906f24c2429c64a8d0500920dc204bcd730cde356c41e90b306da329a049cd7d000635b400380331ab611b46b0405f8d5a35f400180072b3e00ce1e483cf0cc6217c1a0854f06ea4164356870b079e217c2a783c90cc60d041ba9059010e09ac33d80330c6e)))) (q (q (ReplayFast.packedGroup 6 0x3e32328cfa71f4613c43cd43258c5218dc7cb8da10ac63e3201fcfa30ca23d04314803f064a3a6c2488f8d1f2e10d489f8da0864b00fc23086511e823e8c786804324de0182046d17b1f5500fe3288f4100de3d447d18f0d00861e7417082eb1f5600fc7d3877120de20fc1928e9b028a0232192cf0d00863e8c15692051ee60d4432e8f8d064a46a47908faf03de4a0a32ec6291a5d0c967b98fa31e1a34fc1928f9c811b3e8c3288f411e1a010c3b887950eae01bc7a88061011a31142448f211f1a34fc7ce403f8ca23d040378f511f463c34021879d05d63eac32e82e10c5218dc80d8ecb028202ec930803f0f2a12d43ab8443002a013c8318e9b057602341b28f208f3b2354765901b1f4e1dc43c987a9061205247cb479b9a363eaa328cfa31e1a194401b8e9b05561e6a328c6511d360aac3288e9b1f461e6e7a8917f0f3a1f94abb8f8d086a3e5a328c63f00b63e8c78681450c6607e47b982a91ea245fc3ce8757189a11842224633a4a211840198f96841f3d8c037c9311f1a18cc74d8fa305ce3bbc2788fab05d201bc09e815b18ee3b2a037c20f1f0218cc74d89311f1a0b9c77784f11f563e5c7d1804f092201ec138828f12f601bc2418f9c85cf3e8c7cb82e722fe0524866420f9f2e1e6c77789311f1a250c328820f08f23e8a4a1c4f11f551e6e7cb8d9d1f4518ce7d1879b1f0218cc01c84811137197c7cb479b80ca24c47c68fa30c961e6c89e917f1f5613c4777479b80721e6c803906f113649843b884611d96406c7d3493b82a2454a498cfa318d23e8c2368f96913718a441e866a89cb47846d0420fa41e3e8a037c07b04e20a3c2488fa3017218a441b82b3041e01bc79041fb8c8a09ac0a884871136493c3358f8d00c62114790875700a2025478681eb03f613942a88f9c80d70aac1698f631ea244d40358eee92533c342d3883e922f1bcc18b83748c1b096412b85970c19079600c801503c9244e0b5835903de06f2481c23101460efa47bc571277123666558d84918f1704a5b48af87ba426a452c14920fd07c61ee87c70f923fdc3bd8fe703e2405a450cffb27a90d861ed83608a6f0fec29b44d7871e135a44ac73511b1208e2b48822887316e421c47dd87b622523cbc3e71ac91e4623c88f68ec7019486f4747873631b2317c5d3135d18b600c89a8886b11b421a4217878a085a2fac6911ca90d861bf83608a6f517431744d787f618b2207c5d10be90f4eaa78e9e86e30fbc3ee435d8b4a1e5a17ac3db27050b261c7837084df09bc29b421787a60b220cdc3170d9d06662e8946a805b0b0471e4029a942177a011c0f52775006e68f802d00360fa417a868504da09a416a819901e203f4959802918be16740118987114226641f1872910fa202c957891b1339008e01483f5004500a6342826b0052261c4c683e30e5221cc7fb88810e6e3d4ca6f893b06ba21ea014c26b00460fe4014819b0d623804687419b9ea60b9c778419983320fa496183a103350666136826907d20b5406682f50d0a312c48983e30e5221cc7fb83e925861cdc45288c72556423c49889171962240a00dcd1f04da09a400d82f51fde0fc466c840f295a247200dc01b0d0a0f7c65c401b8d0a00b468f8199019a33046258763123a2744078801a80471a14022903104d635146be82e90d6224a200dc01b004622bc4c88ced017209ac88f89df0a0a3d2c174884c83331a1468f826d04d20b541f883ed123a269464b887d0e9a3614474869713a21e4464388ae805b347c0cc802d09ae085c135801b04da09a44d5874705ea0b641dc83f1019a0bec876891d12921de409c84ab09e613c47f18942935722bc135826d04d21a1434b89d10f220b54a3889ab10e63fdc4408c9f203a250a4d5c26f04d21ca439183e30da244844d2479187b20fc439494a512391d8e06680fd1896247226bcd1f04d6392c4d58d3713d900b60cc8d1f04d609b4134802d042e392c4d583e90ec627b416a86b10f21085e134826d1a6231e448e894304d609a4a6588850f0e327a016c1991a3e09b4134802d046a085c47483670f0621fc64b86851fde52b44d2436784da09a44a48d85019a40944d2421785c209ac00d826d04d2392c4d583e90ec627b400182d521da118425a84d709e209ac13489bb042e36041b38dae9377363c1b38e0c805b347c135802d0d5a392a016c1991a3e09ac00d826d004624741f882f519da02e48d286b105fe0bf4a5e810b07fe26ec4a193f71b1a276437185d10059066668f8c8d0332319c1dc82f50d0a1b2269bc6b11af906660cc8d3387e20bd43428db49a630fc46fe46198c32102a68fd4891a3d348e64d82eb265d1e461358f5304d23d0c0ad8f991d3a3e9401c86290f22197a68fccc512d51e462438f98807f00fc3c890b0805b008c01684531db216a42b2912d0b06077a689ce011e8a343e77682e91db9342648e89a5003600b4a6688e89a0f0dfc18594f293070f742e18983081a050c92049ab87ee26aa682c3dd258d340e166810899fb0f843ef494188a6250267ac3dd081a1f243bd823c99e7066448e4cd9881e269265ac6d90daa180a655c77b104e268a4d9c53b1afd257e2b78c88881f066420783dd13663fa43bd87c912bd26ce1ee8c8d1956149473a440f881e0664a5689b2925309b41378d711ae60f5a11bc0cd046d) (q (ReplayFast.packedGroup 6 0x96a115c01b0455078600d81e081b7006c06d40a38036028a04bc01b012d017e00d805e8063006c01842618d0a4b3a107c24104860ee4106c597212d006e00d93af075e23bc1d2837d11b634cc468401ba91233cc10683dd04d2006c20687c929963312106ccc111d22474136826912d60d9c3c1887f0036325c4a38d0883f70fbc4ad417d81e616e42ea8129120d05c6079937882973fdc26e40bb8a0a472204ac5c31885024695c92f4811b0694a24406f8b9e2752035c685131101967fb888110f64b846bf406383ee07cc74a40618536540a023c6b90cfa1aea01dc735253500e6099812d006219ec686403785720134159403380d202ec3a040019f4600cc7c0800108f23e5a000cf6300023a6c0198f8100760194422875700c23bbc41f905500723d4413580371f46189c7cb849b02a244ec2788091012a3b2c7d5806303f63c847b98051008d019e6959096807300cc7c080011d3600ec7d18627113500067cb80011f4e3d8c0338f5100de3d0402682691f46192c0198f81274e00e46ce8ecb1f1a3bbc0ad80c10f320b4c03d9135222a13641b840019f46019c7a8864b1ec600cc7c086270cd609d441f883d1dde41548ef8f8d1f2e479c00088371285019e7d180331f0219bc41f906f05561b0c7a040379f4619bc0358f8d00ce00cc7c080371d3600ec7d18627108a1d5c0468ecb1f2e20d477784f11f563d8c32f81fb1ea102367d180331f0220fc82a913b1f2d01ae0198f81006e3a6cac48fa280cf00dc74d8fa300663e0403580672b123e32035d1d71f45019e7cb8f7300663e0401b8e9b00763e8c31388350c7a3bbc79084f11f5619144238ecb00ce3e742918db11e1a3d44135805080cf00dc74d8fa300663e042a8834110be184c7a880510526011e0fc8f0c806f3e8c0238f8d0c9200dc7a880331f020aac1568f411ee6019c637921f1251019e79080711f4600cc6cc8f80808f019c01b8f5110be3e8c6bb8d7905560ab47a08f7300d63b2c0468fab09ce15348ec80331f02011c7d1862720de429c13b8f0d063a085411f819c811b3e8c01989211f0101ae0198f8102fa3e5a033cf9d00663e0401b8f5105563d042918f0d1f464f1442f80670b4e4762033c0331f023e741558f410a423ebc7d180470c4e157c2898065107e41bc3b882771f4e0c74a7e40658cde3e8a020c315267100de01b8f8d1f2e00e67d180331f02189c27240379ec60b9c77780371e8200e47d38f631f46192c0198f810c4e13c47d5883722fa000441e923d200e12d40358ecb274e3e5a01cc0371e8201341348fa30c9600cc7c086270cd620fc41e9055200e010476582af1ec63dcc8bf915f1dde3c840ad8051247e3c342918f9c806f3e8c01c883f006d00e67d180331f02011c9364037806648047c040339f46019c7a080331d3600e47cb84951f3a11840328f8d0c9200dc046883d2166460421a8f211dde083c7a8826b00a2316c765408d80ce3d04314803908c2019488c8f8c80cf00e40198e9b006e019c7d783cd04c20d0c7f580b70339019e01c846100ca3e3432480331d3612547ce80671e4220b48c0406780663a6c03382ab1ea1019e0198e9b007200dc0b8820920d63ebc312807708c2019414b8f8c80cb00cc74d849100723e8a019cfa300ce3d440198f8d007211840448f97011a3d0403282a900fe020c7b98eef11ca3c8421a90c9199902360338f5100663e3465d8f6280cf00e404684b500ce1d543ff84611f2e0dcc7b1408d80ce1d5c422803908c200dc1e68ca11f5d019e033820f1e81019e033803908c200dc31f83391ec61d8c765925f1b7a3e5c0f5928080cf3d8c7b98089011a3b2c15c803908c200cc7c6806724f23d0403280831e4207cc319408d82960234019c0870065052e04482b8811b3e347b9861700ca020c04640659ec600cc7c6864904d600e423082a91ee6019476580350296432a032cf8d00ca023679081f30c9200e42308e6d1f2e3e9c639882080cb00dc02c8171006201947ce820d011a497a032c089007200fe2b3849e80673d8c01c8f97007e123c7ce866308c200cc135803700b207fc0fa8f731e4205c46a6836500620a9c83183d526ed00fe01c8f97091e3e743318461006e00fc7b98f63006607d47908d4d06ca13b4153927b1ffd00fe01c8f97091e3e7423081ff00663d8a01cc037249a3ebc01c862500b2424c92892e3096a3d047d3832704e61e4c837884f107e1a2c2fd8668807300fc7b98037249a3ebc312805900ca083c7a882ad1d3600e484992e3096a3e9c3b8879320de213c41f868b0bf619aa046cd9521410196032820f1ea1019615686511d3500fe9288f40806f3d8c01f8f8d1f463e5c2368fa3006e0c9489c8faf0c4a00fc7c686490cd620f401b808d1e8200fc0328f8c864b00dc01f8f8d011a3d047d18f9d08e219bc41e80658556477c7a8403f806e0234abb8f40806f02347a0803f1dde3c3474d8037064a0f1c7c683551d363d440328fa31f2e05440488751200e11544a143c79d360c947a88fa31e1a00dc23a893b1f2d0c967d183250eae21149358f96864b3e8c0468f411e1a3e5c2438151012a07e41548f72811b00fc7778fa31e1a010c1928cc71d363e8c04683c71f19023674d8fa30ca213c40464651890e3e5a1e3c475078d0c967d1881f20de20fc19286510cba) (ReplayFast.packedGroup 6 0xa561c982af0b8a089c29c8787190620d440287e9046a0a54309841d0846107c2b5848d104215fc2958089034a06e4371817b07120eb410d43938a8251ec15785c50a82184c88f865f13ce24ac2b585b7086a0e4c4a7865111e9197e15785c50c26447c20e84230cbe08a43a987f30fee203c40487ed0b6e10d48e6894b02f615ac29547ed8c26447c211841f124a24142b58c9d22dd1d4e2a082950c26107421084cb019a4a24485908f1209197e1578541052a184c20e8421106a1fcc26484cb0d0a0334944890b07d24884a3642af8c26200c157892f106e200c309843512a608a494480cd0a820a5420e842308421fb43fc84cb28f627d2157c753044e108421187ed0ff2150414a861310061074a3d89f50cbe132c26488c1019a1a140b3897d08320abc16c475390060f942a082950c2617244a995190f2e51ec46089b113ea03540c49293103d150639c8612852b184c39c8803223e0a544f587531006447c4f585c50be2159c30985b7124a40cc3f74295852a44a21c9c613083a108c20f91cd07d605ec1c985408ea717bc2e785bd0be2159c309841d0846107c81987ef0ea647341f5817b255615062958805101e20d42a082290dda24fa3a9c9050ea623223f7c613044e1fbc2bf866f07ea0e5495586e3034a524a3f7c41d0846108411387ef0afe2024376852b0306238a14ac5f10ace0a521c4c6131192238c0c4838911b90a5614a85b70b6a1ffc3098803108e17142e489f512a6140c41648478c26200c20e842308421fbc404852b108e06948b7889b125e241481981af1191226e211841d08421fbc40485290da214ac0bd86130306062444d857f0dda40cc46e8dab11c5226e3098803206623ea423c613100620844979033030623ea3ffc2271256140c3ff483d8dda1504336c74b2681184e39a82950c264c744754613852a200c4ed8613123e447c4e6856b0cd920d621184210b8a1f0a309c803052a276c88f89cd0ad61074211883d0c262044403852a8c27200c14a89db0b8a447c4e6856b0846107c3098543128a06940d885cf106920f62db829502f606146ee89a68aff108c20f857e906f200c2e285c9125e10d44a9483591e626f2416d519118120862e2866e903f107421080d50995200e2be911c8cbf10742118421044e035432f47ff844e08a43d4c893123e5464482466f8846107c337479f8b9208a421184210f861de4a0d425d837238d412e85428f3b39044424295852a44742b3879b0e6a162447a86c3263624aa3cdc73528f51e564d9865c8d5f12ac2da822f0b9a336c09c8d6f22461abc76f8557000616ca3c9d09324c64cc23c0c41d08464bd436d90be852b0a5488e4771a4c61e023aac7d11cb115fe29c9264852b162414a44d9a46e14aa14ac2950ace1cd425a911f083a136446686c318fa241449e95691f05136625a85cf1f3217bc7c184d324c63ea42628ecc852b17241148567096a447c20e84230bfe107c210875509b216dc3e185390f8e201443988850f0e4cbc64d85290a561b440bd87710afe403c122926307b23ddc206829510be3d223b8c17b0afa23ec9fb92f52a7e238c46e837d0ec70fbc97444d98eaa17241148567083a108c21087c30ef21f1c40285890afa232447d94750a5214ac85c93f711ba1b440bd88d306fa136447147558afa159c3aa85c90452107421184210d861f0c32e892f0f8e20140d689dd0a5214ac4e289b10da205ec1f7875d871e4ba23abd3432a7d1d562e387538c260974641475183160d923a0c4230842171494f8cfe8e7f0e0c65346c3883a108c0c18cf928351a9e06a9481189519f618789fa8cf7114c15b85b1250a144c28a950705c610ec13b466f8a7220442a1466d883a108c0c18cf91a2919ae39d946c8cd3173c647465fa496132a328c5c70452108c210856d0f5619422a3c423083e1bb42a3465d8452108c21085950f1a094232bc45322c63b62328c8110c25192e2db85ea8c8f0c1492346458dc61b4444a463d8c0217f444287870f9235fc1289161081518ce059815e8c5308a421184210b9227943d5810b0f0e326a312c453125d187e22989e48c2f4a743f746138846107c0d785428bf709f415d45ed861e0e3ca28822b2489169e187838b276e452c018405385820eec18a82d7205e014c01842fd87f60a6417e861907960df439245a59fee2204691454f9236414c67e45398842108c3d5452387f64d1a290c57725ea47ec43e858f0783202c64c417587e203c4817401d8baa12ac2dc827702ea0f241e09097003a09120bac22d02ea16ca276cd150aee25da272cc55180d1366187955689af0fc412344cd8dda31aa24cc5890bd900e601c818503122a3201ccb2303062b2200dc01b0071125600d890280a3006c02840a18036028222ac01b11d902be00d80ae8523006c14844518036227221ac01b1329109e00d8498881f006c21340e38036038a00ec01b00390f5600d880286e3006c1b843cf80361e7a1aec01b06b90f3600d875c878f006c3a9437380361cfa1b6c01b0d4d0d9e00d867a86cb006c33642df80360b7a1aac01b0cad0d0600d86468673006c26b43258036187a173c01b081d0b8e00d85a48593006c2a74297803614e2149c01b099909de00d845084eb006c1ea427380360f3a136c01b059109ae00d836c84d3006c171425b8036))) (q (ReplayFast.packedGroup 6 0x209c7fd87270da220a43f5841d083e10542cf88972a4e252c3c0893d0742160438c441582f61052300c7810cbe170420e8423083e10848fc85df082a20a40bd87eb0c02269c1f786251162549c4e6858108a638ca312c41d083e256c6a88d631aae090424792628c03108c20e85c10bbe209c40385290da220bc3e8842123f231ac9dc841502f607ac30080050bfa19446b3837d0c621bbc43288550dfe19bc31246ff8bbe20bc3e885fd0bfe396435146258c4a1d8c455466f9b9e354492f8d3c8cbf197c2e08423084247e42ef83b3104e001c7fd86850e4e25f4368841502f638a232fc7811361189645389dd1119105620e84231916177a091c25d03760a544fe81230c4a10544aa85c9258623fc32f866d1391197e11484230842470484f441586fa1cdc20a4625852a27f409189e10c4a25542e9865f136a4dcc4e48383075a23fa32fc295070a0dfc47f900b139118961ef829513fa048c10187c7081a172411486010bfa17fc29c865d110a1e1c397873119360d648f784d990d61bba101c5c90452108c21087c282470a5410189550b92048c26c89e08c37172426cc229084610843ab4123852a080c4aa85c90452136447f8123073e16147b644d9852a080c4aa861b09b206144da81091186226ca94461b852a080c4aa817b09b3172411484d884070a542e9861b02f6197c4f08d2907f223fc84b81a50c4a1dd4101465f8c3605ec1ef840b0f92201c312c41d084614aa30dc2950f0226d41f781090482185e44d88c28b3f174c20e841f10ba0fe4a9480c1212e0f5402a8f7b0aa23dda2bfc051212d15064698435a5be09da1d6c1c90b0a064c4b342af8a2a074c0c791c484bb0a5449985c10846108412e82af075a1d4c48243ad84961ea2157c25d123e0a5449985c1037624bc20e8423083e10848fc85df045220a49dc89050fd61a7469488c92a4e249431291971c5a1414495425d852a24cc2e087e9120a06ec4978423084231ac8fc865106fa0974464861b0706245433e891884bb174c0e4900b1a160d6448c41ed8b861fa20ddc1bb04ba24140f682af2856246212ec1bb04ba247c14a89330b7e07b411488210afe0eb40d281b90dc624641fa83750776410a12ec1bb052a24cc2df87e9052a06ec499825d0f9e202c66a425d8376241414a893303da197c15786e31232071c1cd83fd248a24541ed825d1126103418289b7122109764828919038e04f42a041bb83da1ffc30b86ff04ba10d42df81bb0fd2225ca1582af115506ee2df81eb083a10840dd89d30a0a176c413896d0fea0fc499d84ca837716fc0088009084617f42fc85ff083e0f7c3f485df0ca22094413882f101e3fec3e895230a861ca472c835903761db43b784fd10aa1a2c28286a3109910d614a88c3052a1e0408489b4855f1714211841f1079097637f82952a520abc4c080f701ca20d466185c512aa09744e442af8dfe54a4066841d084216fc15788bb086a140433788b6855f167c157850713ce19be32f86e3075a162c6f842af8b7e108c21082af103e253a157d1cd0b2e54a420e82af07f23ffc9f081a5037e0304337803100aa383a2cfc5bf2a5203342cf46ff83260a5437f8191083a108c20f84210b7e47e46b18d51105a355a40fc2291189072e0e081cb081d185e0f68617108e05ec20e84230a562014407883703260a5437f8193031606440bd841f1046069440f860d823e1832423c847113a0a5446ac24111a30fc44c0489d852a226e0788980908f16fc211841f106e4cac12083f1108e20442a181a5041e1e0449e4847883a108c40385290db6258241bc0eb01be03c449b82df180920d616f82ae8c2f185c0f6482d891e110230bc5c7052a185c65f87e91301185e2e382290fd2048e14a86171369047e091811f0061207e21191fb12791ffe0f68feb24221e044b047f787f20a5a12ec423083e09723f7c3ff04ea095a30bc41d0846108436d861689b31074211842109b107b60f688c9052a23fc3f786e30cbd1fbe14a88ff0cbe0a5447f85bf083a108c20f86ed11c61e0446e83ef071e1fbc0d288231022201c295852902f61b4497447ef861e0a5447f837507fa1fa446647ed82464daa3f4c42308421d4e11491f88cdb0fac821465f8b7e108c20f866d2a4519461ef80288c370f6c309c3850051167e20e84210a0a10d62ef861b09950e4e1f590f083db0a543288393126625540f684350b3e230a21ac2950c26197c2cb859d086a1bfe3c089b4886b497c20e842307de552487a8435100a14ac0bd834d04820f0c1e580df27c21bfa21ac533086a20d232fc2951a862602309c2950b3e230c4ad83ef121a26d22cfc533052a10742118435021220d44da8805030a14aa0f6c1ed0a660a5420e841f1ef63ddc74784930b1907b629984350b8a107421188350cde20140f64393872614cc21a41ed83da14aa2a3c07b0b3e158a2a0c905112624642ea812923a110d614a841d083e358c6ab90391aa10e4e41a882519110e2639b8796855f0fe410691cc852b184c20e8423055e17141c98227106a201414a83890ad620842bf852b0a520694376817b03121b448b7893f1b5624f21c4c5c50a722044309911f129645bc0d288210a8e15b44e092ad11e10a5615785c50726089c29c8787106a1de42a08613223e320c14a88f11c6a51d44e0931f1359) (q (ReplayFast.packedGroup 6 0x25540a389e1083a0014113842108461eb4444872f0dc60dfca4689c884070a540a389e1083a0014113842108461eb4444872f0dc616543c687c30f8e42e4101887b1936267c1ac810b2a22272221cc41d052a00140a389e107ba089c21184210f861de43e3887323621ca434289810872255485c8203047a405c4cf80cd065248b44da4439852a051c4f08005083a108421182270f861de425688c32a3654744e4874113f9107614a85c90b8a25544fe951d2732230c4cf8295028e27840028109136a0c141eac3dd081a1f243bd94748407001414a814713c20f74113842308421f0c3d685950f8e22243c6840d116a1cc20a3c295000a107421192c311fe060c10188c3021226d4a3a877d1012051a101c005052a4b0c47f82030ef23452101c295040654644aa412388a612ac652401183160d02002c295000a24cc091856708461084008895504520f544fe856b0ada171c4f788ff0f8621cc3a092f5139226d41cd81931fc909562dc825487ab001414a81230c2e23fc1ea801112aa10e42bf4617852a001400889551266048c2b3820310e64bd44da85410212230a2bfc73713c10f5614a800507aa23fc14a80050022255411481230ace108c21085c904061eac4398885075227841ef92f50e4e35fc4da86d10dc60e9c38b43d5800a0a54008895502460f544da843913c210842118295000a00444aa82290b921eac3c3893307de4f6c95589c88873108421182290b921eac3c3887b03ee186a1eac41d0846061436d852f0406201212ac22d0956174462884390b660484092823f8a2a00c2008c295000a24cc11f88d5052a0014499823f024605ec1ea83b9078a091c2cd8011136a064c0c7819711fe0d042b6825513fa032c0f043d582f60a5400283d513c224cc11f8011136a0fbc0c9818f032e091c47f85971ffe18c408f88c287ab001414a8933047e0fe4a94904f0b2e3ffc9f0817b052a00144998011136a04bc1b6423f852a0014499812307aa05ec11f861713c215fc4fe856d11fe404c00889b48aff0fe42e9857f10b9185e14a80050c5223fc0028295126618c430b4629852a001449983d5047e05ec20e8423202626d42ea900b13921b6c29787b51a0d0f5600282951266048c2b386290b32165c4c080f101ee039446183d513c218c447f82df041a09641e18179047518c614a8005021231f44da43d5852a001449980e501ee048c1ea883513fa15b447f4629800a0a5449988d1048918960558681013e00c2305c08b1cfd14de35685368a7309dc8fa4005800a048c29c8575124914e600281230a7215a44974539800a182c091856708a614e448281c90cf5182e00288c90aee048a2ffc45d01f117f608585f9a6c6374229cc5c10452197429c81a5110a4f3c2b040f981ce03e4018441f83ee54fa0dec5c307be1784206814904a5004620e84230db64bd485e852e801b199c784400980220024211842104521f0c32e87c7037a0d642054005824600342b4800484bb141490141ed88461084114929f0f29051e36d852e800b17042118421000a254c11487c30f56209444287870bc24cbc64d869d021646ac0a389f50a0a23046a1897c828f3fac4be4005800a276c1f583f9028e20742ea801d1ffd051e00289db2a3223042e08423084207b44fa4005828e15dc47d88c10b8215d44f580b3000a0f7c21184210f861eac4398885011f1ca41308730800b002400285fd0bf230ec047910b1ad1051e20e841f04ba355c6a8857711f615d44f584911aba30ec282814713ea328ca78801c8b3f15a44ed425d87be170421185fd0bf217fc21087c30f561f1c4128873110a396448d87290e621a8c9b3915a801b003409185670aea097469481c926e60eb42cf8453135a27344e086018db6339a2cfc5c10846107c21085610dc61cbc4428d570f5508ee060821d04760124018425d8aea159c12e90130b2e166483a86010b3e252a300c5c10846108411487ab110a1e1c690459fa656064c49b83a701ca0284112425d8b8209742118421135a252c97a8229101909762e0825d10e64bd449e84530c510976211841f084209722a0c19320ea4cac20781cd0132087221bc423084208a43d5863c801b048c2bb800c86571cbc39886e30d3a195a12ec7c308a6355a0ddd4e9092e036621b82e2801b234c091832b04ba23d40dd888d0b82159c20e800d000a108c2fe841f08420fc46a180f1048216640bd857511e215043f988050996132429780d90d0a1d6c41f91d502c61adc2788fda8a832204305872e8657097447a81bb111a107420f850111e2114c7c78f7711a6350c07890f924be335a12ecfeb11a506ee2b385c1084610840dd88f503db141448d88251aba1f0a0ddc1bb0b82108c21081ed0bc220943e18d7b0e6e480c47541ed8a0e23c42558c5108720076097801c837717042118421119a08a43e187ab104a22143c3891b265e326ca2a88f4824706ec12e81230cbe0cac2cf854103da23322a0c59f0ba64dcc471860111d60fe442e909703a61e042a088dc8c031704211841f084247e463586511ac6355c1ac85511a15167e2e08423084247e42c28d62882b0fc4962432b8cbe170420e8423083e10840f6860123f2177c1d9882718d63fec3718727082a41446a88d631aae123cab490711a7a424c2cf8cdd065624f220ac3b30bbe) (ReplayFast.packedGroup 6 0x1d5e412891a8ea740f44134741861e345a389d34d27b62f6237fc73707561ad438a86852b191b0e42991ee8d830ffc0e3839b122e0a941ba865d84d2014a106d2df20264cac0c9859901ca0b7c10683c302f20d9231ed3e30e310ea61d390e486470c8c2e08a7f0c7a289432e83a914e2329c1be83a914e2291c32a838314be29a430ec3ed04f20c3c30e463d864617049888a7e8753291c1d48a3709ba18f2337c73928f518f619185c114fd126639a849886470c8c53f863d2622289232fc279299518f61918a7f0c7a197697b8a128c7b18f432bc77b1a2918f61918a7f110a1cc431ac69d119d13761fc866a8977039c16f4423800e09849dc4323948e108c5388323075228dc7f58deb14f6294c25d850109ba29da28ed2cf0e61137626e86850d6e1a7439888851ff64f543688c3325ea297a26ec3df29da001c6da88730ace0df4440872f0e621b8c34e87190d6e18d42b38577142602dca5390e0897700141ef88bf0bc221344128827105e1a8434f88811ff61f4439793d529da102c35e86d10c561a144308c3310c6297c1bf86ee88470ea451b896f0647291c51283e5044e0ea451b8deb14a6137453d842314e20c8c67488850f92209c398872f0816177c34e86e306fa159c35b87190d0a1b446258c97254212ec439851d0f85108e39b842289bb291c51283e509ba2204398861b8d3a482229cc25b0601108e5128a47084629c429c85e10646209c4178a530ef63fec3e8903d1a2246c485c83ed0652297a29cc42314e2289429c8a7b19d222143e488270e5e42e42ef86e306fa159c38d4323944a0f9411391c9109a17841728825104e1f043bd8ffb299609e468891b10646297a29cca470d2e28941f284dd11024f0c3984423948e0ea48478a368753001430d842314a6172411488bf075229c483f8d1d07be1f1c3e48ff71102326c39787310c9a0bbc34f835b076e1b04a7693d50c5621848f443a9948e186c1f4904307510d6e1148ff711020d6c3e043a98e6e0ea429c44dd8ef2209443984dd2362068c53f461b8846294c2d2861b14be18c643992f48c37291c2118a530b4a21cc3e3861b144a18c453883df081653b49ea837d255118c62118a530b4a20942e483a1257629fc2ef85670c531cdc6f886bb226e1ae432c82688c37108c52985a510e61de44a48c97019a1a149e044238846291a30bc6e30b3f1b4438c4437861e0e2c39244238846297c1f1843714e2530c5348595a54e4bd22bfc3af2359108e9148a7107be108c116826d14d203741ab8a12884728942bf8a7107ba172452382c10846297ca5187310d3a165481e9479077242e4a5987c68b2b1e1c3e48c9b0816042c1bf830107f629a22bfca252906291a2b7c0050b920f6c20687c711021cc4397864d25ca262436a86d9106514e6509824b14d2078c793443787c60fdc16094b310e61ca434286ad1965108e1f682c104f2409c62e8dc886df1a344bf958e86af0fc413c8dc905824fac813819307460d2c1a283c306220c4c31a93e906ae0dba210c3c51be510761dc8df2852b103ca8641ed8ef22094439894927b217820a3c279260d00262b385f8800b108c2108147000a4dec44285c10e5e1b8c11387ad10fa4bfc0a380050846108411385c123f200242b387370e2500260a385c1000a108c210937b104e089c8fc8567110a00240f688eb134615ec2bf41ed828e1704002842308424dec41382270f5a21f414a878307ba4ed2004c1470b820014211842126f6209c2f082950f061f240f5841d0ade0f74ac7840d0012053c29c88968013051c2118421000a4dec44291ff044e17048fc83dd03da00243b984368a7314e42118421028e00149bd87c907ba102c49f837f127a4c1c13c89368adf051c2e08005084610849bd822723f2159c3c38885128a4cbc0f68c9b10f635fc34e89db0216069437185f88a73051c2e08005084610849bd822723f21eb443e87c90f0e22141ee91ff08161b8c1be8539034a073c7f389530ade252c8d886d1235914e62118421028e00149bd85c1052a1e0c7f4817b0f920f74205837d044e47e42b3821e883b1074a8d841d07fa071c0a385c1000a108c210937b104e178411391f90ace221429c88b10a0e2734195859e8a73051c2e08005084610849bd88270bc2089c3d6887d052a1e0c3e4888507ba47fc2058fe92b1e1034371837d029e4914453832927a9107620e81470b820014211842126f6209c2f0822723f2159c14a87830f9222142ca83dd23fe563c20687310dc6053c34e88ab0e8223040e4912b0c5e3c7c29c4595828e1704002842308424dec41385e1044e47e42b38885137a22c43a085070aff276c19589cc883b051c2e08005084610849bd82950f0622142ea8c0502521cc434e84fb09660b7c0528c7f019a03b4ac7896c852b00140a38227084610842e0859484071bd4378805e828f0a5410188ff028e278400286c30ada27f420e8ca70caa0df41c189b50cfa2722256c2c706cd10e62ea812922b9107614a820311fe051c4f080050f3e2552101c295087227e420e8005028e27841ee8227084610843e187ad0f8e2224398869d04062554256899f0baa45740949005118512b614a820312aa10742108423000a089c3e187c70ef2051c4f083dd047a102c06684ad136a0424461812702c512b61be82950406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b44342873518662b3435a837f10591fc62e483df13124b9420686890d0e1f1c440872f265e193435e87808f372acc3c98deb15811e4e323931115211e0635188550df91dc638f90848e8b09f4320403381a6144401946298dde206c32b403380661e6c069439d8d16052e42786fc8067044c19180d30c52052c1ce877b0f9239645cd4005800a00ca39dc00519691c4e0028df680270014009400f800a003a37ec0050fe11a9e00288188cdf00144304603800a180a32bc005102d054e00287448297034c089862906461cd432b911f02962e6c18283df1cb22d545df87c90f9a04540458ffb0eca054a32bc669161918a63148657064519ae16183668caf195c5f583052879195e39a86a682a7055c9ec81528c530c8c314814b0c520c8c88f86570c122c6c5f383f10f26273a32bcafd0ee2273c5c346298e6a0c8c3348b1b18fa0c1459392e513120f3e368932282972fac3048b8a8227052c0898adf01a60fdc3358ab28297044c56f80d302960f3c559414b86462b0495d8a9115d20e4c0a58aa28727509c424414b89ba2aca089c1130296034c33780d307261444191862917d61bf45c581151936195c3c346fd8e760fe4a368bc28c530c8c42480d50ef23fdc37e86290e264c9c3c0472b8b0e1c72314c8490f0621fc39d83e502de2e1c2c38b550d7618a434283a10e561ea636d8b6e8f034d345cd46fd8e760fe43cb946d020a06740c18ec08727034c37e83928ec71b6ca6e46fd961a0f3e39d94aa87272d0c1c983cf0a231ab446743cf961a2c6c1918afd269a1e2c44487871ff6172439d83e92556233c34e87330dc60f3c44a86bb0da208e434294dd164d0f3e57e8b31035a078c58d8323022a2cfc04585031d0e4fe476d43938e760fe4a368b0c8297044c0a580d284731b7436f82e282df035428185790471052e1918b3902de2e041c98c2902962f845dc869705821e043bc8d8512922ffc066922c8297052c9a64393970221243bc8bb91fee0e4c5f083b185821e021c9d34d170105be0b785b51672173c1178d350b0e159c0018d1503061df43c1880910fe325c34284ab261e16cc2168c7082df2ce41918c2910921e0c43f91b10da203546258685177252b46198bfe82b3060c8a84113a622034e0698393064630b4576810918fa3032069c3930ec60c8c37e80d315be207c1ef83051cb226243e387c90f9e1a144408ffb101617048e4891b0e62141c574869d232e2b942dc930f25ea12443598d031599034e37e87630646034c089850502b24e6c6f58bc282b30c8c28287f3060a2e6c7f58bea82ab00142828beb13e639642e092e513121f1c31588810e621cbc350869f22b61af4418411382260ffc09c8cdb1bd61ab40d293e526ee0a3c14d8299176207941c18ce305ea1b445d383cf05521f4a089c3df064605540898b9a82ab0c8c7f59223060a1ea2089c3052391034e1c9876301a637ac5dc40d387262f8437e832317723fac614891b104e3fec069810fa5ea2ffa069c0050b822ee47f58c2912362094440872f0a0a2134350869f0d3a20a43b288271ff6201c4eb88370762055441e815702b2043c08980d31d9205bc3918689098e14a435f8511260505be00286bd0dae205c40c881b0e8a1bbc288816e82ab1a741758279107a055406693c1204e1a1439186d1074a481a41ec0891a061ae241bc7290e4e1a143688c3317711fa616083f107fe08bc6e690cf27d6096c1808c53026604b43f49018906b09d4a3448338966504a416c69d28c11fa62ce83708dfb0e4c19187630dfa2b7c54887e9103f416c56047e98b820f7ca1c8e588dfb0e4c19187630dfa1fa482d881f0fe60c142e0865517a209e4a658821904e326240fc5c11a2a1dec4138ec90bbd1fa659c87e9101b0c143f9c5772acd1fa682d8b1a8dfb2c3482d83e517722e6c72c86618b8250e21c9c76307260fe4a4c8bc6873b21245e143938ec619841fc839d07262a421cec39d295a2b32330d49b07f20e4c39b8b0d0b820f9464c8825104e22047fd944d0e6112de25b866105321bf23b1c32329121d8c5768b8f185a0424606838507be172406e860928c227746108bef0d3a1f1c7fb8c9b02164d623b6c38320891d8e3f494890b820c8c3b1876d0fe61ab4559880d0a0a4824574480d95661784412882f0fa2530ca9f8ce515ad1fce19194890ec61db43f485c10fe60c8c40283df01ba0b042f08825104e20bca598ffb0fa20fec9ea94ed13ba1b443428c3317ed1fce1ef80dd0fe6201664c87ff904a20bc7fb87d1114a326a3f9d535109a042c34e82ff05322ec23f4c32329121d8c3b685c115be2ee416087810f6b209464c47819fee52cc9ed83fb18251db65c08aa316aa1db457e8feb1716246c282882f109a1f4434e8d67297a2de23b6c3df0caa2dbc945827916f20e0c642476386461d8c3da87810ed91ed656f8ac1012b0f7c04a47818f023fac3ab8be10f532fac1ef891b104e20bc7fd87d127aa1ca44ee879f8da21a146198bd08eaf324c3048ff70eae30a23c0c78117c22c6c3cac89913061e360a0814f2a691e0608a86090f011d8e2e08b8115462d8c1ef83050ec51db6191876f0ed91e067648e1c8ee72ce404a8b1a8edf2e6c3048bb88edb17045c08aa32a960f7c3b1c57721351d6e4408d7f0dc63fdc43d81a506ee0a8c6f9831501f1) (ReplayFast.packedGroup 6 0x10bc7bd8e8f017248fc03a8258914f0f149f0809284eb174c1ff8fff212e074c13a48a59fd6354c44ec5c11236177c2bb8adc9137160419548998b06311a12ecfeb10d6205c12e8585106e0ebc446829b12e200c212ec58504ba2da45ac8b6d01770f7c18280ba84bb225c0aa830504ba2d8244bcb7f102b4bd440a891a912b11742b048938a0242520e1c1c3006122360e1818b043d21ae96f886a90e3024c1eb486b832641d499580e500620734432c58512cd21865338a5d10bb0e0465b485781ca0dc242acac70a0a170497a8091109f21cc2b3882b108f2204195484183c220fe0498832907b20cc0f04435855e10d2418c585106e4dbc0e494090c5e44ac04085990062030426b4817906e00460e483af00224f1a3d4c3f126fd1d3e2e1874f192500560108015033d0e5e14c839729891e36259836c8eeb14c43ba8c74896f17d402f434f85420d72183c1ad1839053e07b803080270d3c009410f871e48c2019c10f00660c8c0a7830720661ea42c48735075e12dc89b871d0dbe1dce12d86b8896f0ebc89b871d096e1c6a3abcc3f1afd0a6e14d809f299d19661d794a6860f00cc0a783af0b121cd438d9137119e19641348112829f00cc96183068283170c4208949029e0504a994307821e0c8c3b983070eae2ee45868b550f1a2f1a3cfc3df28f2102a3abc10f0ee60c1c3ab83230f3e205c5a381090d5a52f46068c21105b0dfc40cc30b2615205e35685c1102e2104a5e88190a0a053c90489491685206642083df2a6a17840a08825105e25243e88b3119ca102a40bc6ad15fa1e4c9048b8a8f3f043c3b983070eae0c8c6168b390d5a1e4c9048c288eaf0c8c3cf8be1185a2e046498ff7104a1e1c7fd85c1108220643ab479f860a2c6c5f78b630f1b1e3444c4679829e1782183c7730f3e0c1c3568bb907be2d5417e8bb1254e0d5ea768685234d0c1e3cf877306460c1c1ab8b8f021230341ef86ad297a1654610435786460c1c3cf8773006625c435685c107be0fc401683af00c252f4a53803103164bcc1ab85e10a0a469c5c58c1d0d0a4a9ca76435787be2094413882f1ff61f4420592f516de33945fb43078f3e00b43b9810f00660c8c6168b811852170c28285e1104a0b04a5983fb182622049978d7f0c9a3fdc64d82e1060e0d5c3d28bff10a20f8c8f7867906b51e7e08783230f521dcc087803306461e7c1828bef16c6170c7f58beb0a0a1784413882f1ff61f449ea953f0da20df496692f517a11e7e3b98323185a2f845c08c931fee20946168b810b860c8c7f5952d0bc11dce087803306461dcc3cf8deb161a2f1c3c9939b1785052e315814a8fe7209c4179479121d1e7e3cf87a997360c145dc479f8f3e0c1458d8bef0f262fac5f786970b820ebc904869d118e1cc45e88fbd11091e7e6168b390b821e4c3f98c288ee7416c3b945a387fe0b041f8883700ce1fbc13a82df0b463ffa033c1bf0316019a3b9c10f06461dcc1828bef17363fac5f5891b104e3fec9ea94ed25ea1e7a3b9c323006630b45dc8feb185214142e0942b041a2ffc0488575184a02dca2c9059299d1d6e1fc8737263119861fd839b00ca245c3ad942925cd050e1d7821e821f043c97b8032821f050c201810e82870c8c0878661021e0f7c0a182e10ee617044c492e5081a1f1c440862b23fe1cc435e864d0ce61a8c42988570cde206c132895106b61bba3b9d05b02851dbe3f785a103161d8226cc4d90d45050e0a1810f064619860848c0d02ab36e483f4143821e0f7c01983230cc24b9420681430b821dbc40b882d0f51050e1ef840d0f8e3fdc2e0909d02aa3fac40b82530ee6050c44c4817a8722bf2330c323102e198483f87cf101612ec48d8bc2905b4b94368907f0f9e202c3e3888107be48442e0891b23921cbc28386e3074e46b46174817a0fe1f247fd93d529da20b44188816905b0f7c7f5882c906f0fc4a87466187be103458683df0cc120c61ef8661081920b60aa91c8902f1f3c40587c7110218ac58d892d0b82246c39787310d7a1a8434f814b8296456a35ac70b04491a9e81d92f484e703942cc836505be05e2087c0332586043a0a9c1530d4d043e35a8033021e2ee49cd8b81005a1a5c59c8273295a2ffa139cd47074e48b41368f55019a304c4bf8948821f1ad40198c2d064630a41398b810b8614142f08825104e3fec40b83a7021d205e7fb88811afe21eca7a8c1306b23ed2139c91b104e1dec7fd884916722ee4139810e8d6b205c35a481f8ef63eea40bd2c300651ad65dc832317c230b440b8b8119263fdc41287871ff61dec2e186b510333fac59c83e52769205e35a8033102e2ee225dc5d529e216e400e91b70976241a40bcc2d0b823fac59c87f3a95a2ffc1d387f30bdb0fb4117830f038e0ff49b8938f078e17b23f9c6970d6e1a7435487310f8a221413c8ffb021d1e6e8ad867302951ad601992c3064630b45f08c290d6a1d5c5c046b5985a0c8c5dc87930d6a2ce23c9c8490ef6209c48d46b586460fc448d88271ff64bd45ff8193074e4b7c13792f082271cd435d403380660c8c06981130d6a2ba41ef87931582416c55188710ef21f1c2058ab30d2e00b4a618a9115ae25241bf80cd245a2b323c9c6b515d2182472c8aa30f9222e42288a908d6b1e6c55183df15661e4c56085c929862b5c95393d529da)) (q (ReplayFast.packedGroup 6 0x41fc1d482291b1a237c28d87ac87534bd451642c58b8224844588872850f097c2c0891f050e064c1d483a70b021b8c10191ff058a22147fd907503260fc49ea94ed0da21a1494b82db01ca070c0508220923f097c2c0891e925b114c49c491f815e28c448f86e3050f311ca7f8286923f3634085861e9207205c12fc58108c202bc12f95871206558c48f86e3125737142e083df10f6313c3c3837d12533fec2cf93d4923f08a42e08d8d1afe2214444888b1ff6202c3e894ed27aa178483f88df123b146c3d549039206160448e8903015e097cac385c10b020fc4371872f110a3feca7686850cf623a40e9824105b2015c0cf4903815e097cac384351206236e2e086e30e5e231644288979ff6215ea7683cf27a911663688c3284bf02bc12f85c10bbe2094413882f1fee3fec3e888c502161164492892088b3160496f88570df211640ee81d5112d215e63586e308b2069443d8a031462359c51744598ac2245c22c885709ad23162e085df104a3fdc64d89251461097e48f8581015e170463585df0dc6209c7fd890304be236c49094ed0d0a2312492c3df0845248697a8a5884bf18bc2e983f104be158448b855f078a11640a788fb0492015c16a49038b02248447483f1120653fc12449218c5e174c1f8825f0ac24d8c48b83c508b2053c12480cb06d9247e21a858118d61b8c48ec8bb225924660a784d6850f0fc40c99075050d245e2cc922e8d331a749dc46918d321a4402f48ed91da00c248acd1d25e9244652d8a0f10ba29923b3c7670bc5243e1f88cef07a5242e03993f48f234d6c3c889351fa1241616a83cb2abe03ba481c197108123a607288e8908307640e9884091ff09dc28a9171056d23ee2cc851512b923d622d86f50ac123ce289855e8a43061429048f18aea178a477c07305b923b604991bc91b707640e9809311b523ae2e983f109fe3b94259824911d303dc0f048e58b5632bc00148e38a2652e42af48dd8a0e556242ac85515b9236e0e983f103c2067c072824911ab166c06548d1858206a240ad0d111a102ee40a80ba91a7144c36748d1856e15942b388cd8dc631aa464d1710ac9231607b827b05b106a61f881a89187114c24f48c19dd20ada45fc889113522c6440889a804b073c0124805a5ea06f6439887d10fe3fdc40587d103790cf61ed833c838707340e1441f8aea25e2143c249029f03940a7425d8ba20adc897855a8413502c0a686f50d5210a20a6c269050e0d72057c14d04ba170c29980af0ace38742ef8c6b277204544138ffb04124d74141c64d27aa53b435e82828413170c2b385df105e1f444138ffb2772209470e81110a66003a057c25d041205340578feb1162170c40285c30bc220944178ff70fa23f9c20f8f9091630fc429988b10c1222ac55f850705822b8c6e684532806125a057cfeb0b8614cc30488bb113a159c2c0935f1c3a177c63593b9000606940858827105e1b8c34e8ffb0fa2466422e88bf26ba277426c8bcf015e2fd245fc5c30bbe20bc3e888271ff6209470e8111001e4ee244ec5d10b86227469287b491770fc42cc851509ae091407b819e913b227428288b91595227629988aa829b082412e8feb113a20947fb88811926326c43d8d7f265e042c371869d116a0534283850509f2114c61148b5913a2094440932f0d3a35fc3718ff710f6069464d810b10521fac4138ffb25ea20f20a6c1a50412097411692df281622ec2c088b5035a466422e80b9117e022c0a68e9c917f2f741368c0e917715847c88453105522d655d84291b9a0d7241ecac717fa4664229844917f610bca93420984ba082441e48a7904a209c453882e84133fac1f8886b116a18242c281eb0a6622ac28388b918062f3c22986ad21f2127c2d88209048922e645b814902a922de64d8ccf0f0d22ae2e1884d1156178245ac1eb116314cc282891b109a22aea9a8825104e20bc08888a79ff61f440074897812620cc018400f910235fc7fb8fe727aa53b4a9f86bd0c563394007483d84ba3fac4358585107a225c64d8f5d02923e42452c45d2811225e4358feb107a21ec0d28585112e2ff42e8857525ea308c43984531a4a16a47f148979236209441388811ff635fc371940925ea15d42298bfa907b1e1c7fb8ffb104a246c13ad2f517f9097641e825d04ea3fac2e0822d112e22944588b6d07be15dc64c80291156229a458c8a511620b8448d8825110247fc41787d1104e3fec282884d0a66136632694ed27aa359c34386d309b122c6453891a91570e0c1368b76914f20bc3e888271ff653b49ea8e590d0a1b446198b58914b17041ed88a6912f2a8448d88271ff653b49ea92f50d0a1b446198a98907b097413a8feb16fe141454e88970aee2da441e85811f2120f67f58b7f2ad2377c5be4275914a4dcc7f5853304ea4b7c455905b017509d645288b104ea4dcc7f58533107a02ee05d85c10aee326463593b9104e20bc3268ffb0fa2396445a8bce81772b2c05d8ab6916b0f7c39387291ace1b5c3698687131618a2458d37311573fac40ac3db0b822054453860115a9229e1c285770051229645285c11fd60fc444e88251102229c07b92df04822ff4563804b00b2226c5fd808b27f9229e4528feb113a209444088ab107b174c15784350682229c41e48ab8b82174c5fe8ac70aee226c2208bfb0116) (q (ReplayFast.packedGroup 6 0x36430d85c10b0a0f7c20581a10bc204fc412893908562dd41bf8b6a834314145c288b9180504fe2e085850ba23e442f08825110247fc3718d910342155c09f47e38b0a1744229849f092e02b416c44db801a161405781c90cf61f8c41e845d01d21b8c26d891f0aea31aa26dc00d0fc616140e4883d08ba03a4371867b015e170426d86cb0a0e3192074c697039216146c8891701d203ec8cf46cb966a52b45fd44db801a1f8c2e08585039220f422e8697095623d46f583df113a136c37c881689b707242c2912b122e1c6428986cb09b5227622e8585039223d41be870728c244ac6c8869d0a2647d42fa80e889fb13f48ad483d8d2e174489182b7026a04bc28a949d0061205e37890fd29a20d723f1c00d0b0a072433d80af0fc6107a3ffcc230f262cd220fc91f0ffe107c52c47ff923e2494498892a8fc702bc0068585039219ec47a85c10fc623742f08825109a220434e872f0dc644ac28982690d6d1f8e06c85851bd6480c327ce5917c9186e1be953e81b317043e7880b0bc2246c2838b3d00730f94a1c400d801a159c06c80388bef2da42908a9c81b3186c9dc403981b200342c087110e161c1405785d70b76000c2b3819d0a6600e43d685070bee193a3d6c19d02363c1440b850114dd17de2a485510ace14cc28385e31e0a357c7ca8f6b1e3a20a44949171065207bc3f5883d11562a6201cc19d123e00e42e08f050bbe141446e87ff1709036600687050b0202bc0ce85d101b21a5c2fb9123026a04bca4e81e1283a00c22fbc7050ba2154422d845d212e09641e1812f11c64ce42fa803081b302bc2eb93731bd6000c29985bb01b217dc329864f9f0a3e4c327846708823de2329c5070a021eb2327cf851f26119c23a8f79009e3a4a2fbc19d123e00e405d88dd1e09036611785d10aa215244648258801b1744057800d08a653a424f8497009e0a2416c80d902450b6692f84470d2a469c16c942112050a2622985d10cf607840978f60801b02bc2e888ed05120034327882b0aea00e408081df0ab33fdc440844d99360ac499741df8ef221cc7f492f5164504062bb8a9e801b02bc47682890c9e00341aa8100801b02bc47682890ba220ac00688f50abe144c1348101a34e1132006c8ed0aea00e4000819d0ba214cc08085590ab63c0c0bb865303be42dc1a887e30fca206c42294bb0bee00322acc557033a00e444e8f050a0a2e12226c82b033a15d401c83df0b823c142828be518862e12144c19d0ba214cc6f59373125e0d5437886f506ba193c2268289212e09641e18135267203a407d94d2851312ac37886f506ba17440e981d90ab203a427a8289087a47ca497cdeb0c5e24bc49b83411277076407449378d2e03ec26f8935a4a20b62327c19d0c9d24ce2838038925f4dcc0ce8533089a193e78380390a0e3e42226c0bb105501b622690e3216e01b47a9864f1de249ec7d6492989ce153248fca23295a296a348cdc30d22119c6e946919f12120474840e984ee03a22fac69101f613c426f85f5087a017a48cc04f1cc23e6212fc2312859087602780590439068611181a1043d04fe2ba85c10bc220946928af916d6153c5c240718a6642dc226865300e2097a080c10100fa01dc09f48ed833a23b2320c2890c8123b645e811b1e0d03a647680e90061240e8e384f6827f3b5c741813f1d8123ee13c87c4913f0b6c16c8057012521865088d6714cd1eb64308a108e8f23a4120467d87e209122cfc3a50e31154e8688564850f07740ea803084bf00042a98f2283b709e47f740af850e097c0578feb0cfa076c29988170b0a167c37c81cf12721d1c48b80871b2224621d4ccd51c3a209c7fd83a88b3f1eb42cf892b125e0f7c2e092a71082178428092f514b521064128dd9105d167e1ef85c119aa00a42cf8840902f170445e8cd518d64ee44128827105e19347fd87d120fe0f7c48f800727aa0ea42d2802906a219cc31586bd06fa1bbca7a8863113e19ba0edc5d30cfa0a1c12f80af07e20f7c48188170df232b4805938503b6459431788bd0b320204003814f0d0a23ec16c80570491205e05782870cfa097c40b891f87be170445e8cd50052210441787d10f09240e1ef85c107e2159c2c28cd518d6001c014882f0dc61a141be87d10f0a210465681db13f60ddc03f83cb062a053c16d484192f2295a3c2cd6706fe282233ec5c1050e097c0578feb14da29bc28085e1104e3fec490428784be02bc3c28287071e0c3c33e88bd120519f6187838f0f51167e6728824850f02bc7f5825f050e1e1442083a7121e19f4a0583df123e24a4495893114ca4a9c0a693d50dea167a498c501240524be2ba8a64925715d453a49298aea28ca48fc3a719aa31ac41386e3125119f62b3867c92073354475c8271ff6237e95f93d48f0b0a1c12f8feb121e02bc5188a6d14de15d428087851c3a225e0d2810b04110a1e12f80af050e21ac420c8bd0cfb335444b8826850f097c7f5890f015e29b4537842f0aea0a1c7bd4435871e19f2143c0af1fd6097c4878a6f14da14042ba8c6b109a1b8c34e82870aa210d4420819711d50a1e15785d328160fc40a6820908b604bc13b81350aca0db407b940084bf097c0578903050e24b423082c50a36160449587ad945e1804516451b8dc631ac2e091ff1112202c2f0888b0fa222147fd93d529da) (ReplayFast.packedGroup 6 0x144c0cd4639892655d2020c1d50081066e37d819a8c4f09f415a45f58e3a16c624b849f0abb013c87a451b80fe01d415c41e783ce3a0c74681fd1d29136e3c38ff70ef63fec41293b489b309e4903902688b3416487e8560887f17442c084530d721aeca7486a904d106ee00687370376106221dc575157910ae971906680fb440c03e8894884b166448b92b10ab5107ea848017033d0f4e16d863905a90dce15181dd22cd0cbe2d78ed90005032e018814f01950ac61618832853b1594382855c83770eac006411b865e537207dc3af29a10326244847d1d5502be35482e3029a10ec06c407187ca0322006c1bb001a01c4057800d074a046a057c373015d03264429431111102be00680fb015e0b342c280c9009e0ac42c283a7053a55ca16ccc9920a6345207dc0fb0377003434b940b058a1b7c61940fb815e003407d85810ba20b3422981bb092e013c16c40fb87a60034415940b00e203ea202c497009e127a1e9c3d300da0034a058dcd0ee50f4e0368373801a02bc1b943a987be21021b9cdcd2816096c16085d70ba20b34162835d0b764e7c03886f508b623948b184ff04be0a4a199c5991c4901b6199800d00da52ac34b870b18650d361f6827907163d62199c00d00da01c6a0585850b0203640a686430d521bd422d866506663e0c7d28f8f0c4e119c333913f00e10cce3858711059a0aac03c9207273e02e2162c5d106ba03a6171845b232901b6006806d074e03a408dc11b28160b1438d411b8dbe1c72074c00d023601b407482b18d2e0e9c0d080c924a24024528428983924dbc1e3886480db046c006806d05620ccc16682891f3d0cce0d0869727f230cc11c921c856306849b988bd1f3e0b34951920524110a2645e85c1118a0caa08dc11b001a502c1d38289056237ec38d86df058b1bd41ae42b1874e502cab98cdf0dea0532144c00d023602bc144829d83761f8a144c00d02360e9cab980c9a81617440a688f50d52116c0e481cd0191046e00688db02360034a0580af00da0a242e884531282125c00b82d8851322f407dc3a5254603ecab982a10299046e006811b0b82231444d41bb88a60b340a0d1490511046e006806d26e622f407dc31d074a09e495195731e7e41647cd8f7b1b4a3e1a074c3ed050a03ec0ca890481b310fc31d83d28177114c2d8406d80da036405d800d07da502c6e6825b24121d4c3ca891b0b82335481e85670aea22141958b8481b337ac036c00d017602bc0368697034203643c1887f08b24f5206cc3ed2b1e3fa4066817b09be49444828e0b06660d3448c900880db036407488851996050403640e987da1dec7fd958f1fd203340bd80e900da1604229849f092e497c02784470dbe4f5c92c40e98856178a06cc65f104d02ee05d80af01b203a408d88250ba206ec3569208837722047fb844d15e103a60dd800d0ba6502c41288810b821cc48ff869d0dc61a5c8ae9195026a116c2fa80e901720b3435940d981b202ec0ddc825110205062e0889a81b302bc05d800d01b25664a05853302823734356835d0dea116c14e8664828320bc3e888271ff62094440884d23fe046c5788b1909b222aa08dc755105d036605d882f0fa2003405784351cb237ac0368b132406359c2c28a84817702ec0d080af01b202ec006891b15f6170c64c8de1151d036605780bb123606848e78b190b82226c7f68e588177003405780d90176141c57c85d10b86177c64c8a8d0236141459e411b8ace1a5c0de809527aa2c5c368852528d637341b99597088a1f5205dc5e10bc6170c05d40d9815e046c48d80d88237174c00680af0b821784283939b162e32641828e59151a4b943e39075074e1b4444092970e6209dc9e540d9967a141c47840bb8aea2be2036c0d90c9d003600680af017601b40d08f990282046c48f85850aea3e7a0a0c5070eb21b2a036c0af01760034036811b0b0a05042308453093e06ec28d82c48377161421294088283003405783a900db02bc05d800d00da05042c28f9f0aea1ffc22980b7093d050645a85f680db003429981bb0b0a05042308453092e3e3c49c8fa524be01b43248f430fca21149054141801a02bc05d81bb0b0a036430d8f751eca10142e081410a0e0ac2131c71703bf1b449ea41bb801a14cc0dd846108a6160424f84971f1e3e940278263088d06ee057800d037502ee00680af017606840ef891f083e1a742ba93b883bf003405d81a1015e107c34e81df0d96141c42641df815e170442687312772141c44288811ff6077c215c52527a9107e34b86b2837706747cc89331e1d06862c081ba817702bc006841f017610ac2c281c9034223743ff85751fc110ae0ce88551e1e060c0c28b20883f0034057811b0b0a07240d080af001a0ea608d8585083d046e0ce811b1e1d02ee6f5800d015e02ec2c281c9034216142e08deb01b2186c32782b18bc22094440947d23fd02ee299937301750686229897328ce127c28a80ad04ed04fe282874e801b1744057800d0b0a136c09f81bb0342247c2ba83a905624ee20d0c585037610ac3658507034106ee2e884530376048a215c42b0a0e1d661ef81418b821d64a56943916d6050420647599646201457c442b8b0a480a09fc0af09b600342c287e3083e161409f88dd0d9606862ba8f90827f036430d85850342141c09f87588343)))) (q (q (ReplayFast.packedGroup 6 0x2cdc0758274834f00340a9850115b6140446e8a6d034e2cd40758772834f1704674882082a71184006853308a6054c2c08141034e06ae2c0845303562a7424f89e504ba10140ad85990a2a20e20d5cadd0a0a28320a9c45308c214cc0a98581034f127c24b86650c4215dc7c3955108963e6a0a9ca8b0b8201c444d405784524f6c0d6830b07021e1c3c4928d076e1ee41af403583024542009c5d10aa5003602b8533006a054c00981ab001a5054426864d0b8617844128ff7213e209c7fd8533034e265ca7693d50ce61b5c35e871323d1069ea0a884d0c9a170c2f088251fee09440d3882f0fa2277484f88271ff608a429983df29da4f5434386890d7a1bbc431830d0cde09943e043cda3324bb422e83cc84131b441be8d82801b17042f08827105e2d247fd87d1001a03c4a7689dd0d0a4f045ac41ab952e170442695350bc22094413882f1fee3fec3e8825101a301a40074013802603442e185e1104a209c4178ff70ef63fec3e8825113ba10cc58886cb27aa0e3c18792bf1601034657885c10caa17845a48b59104e20bc3e8848a80272a5c2e18abf11ae2a14a0a85e12a6a2094413882f1fee1dec3e882511fd2563c85c816b00d2244c01e80d10025054e01a80570a6617045ef898f15762d7442694150bc2193441288271fee1dec7fd909f04a22f540d581a702322c540a98bcb07c61ca4393868709fd054e5ca85e1104a3fdc12881a52a6a042c1c7830f270e4fc42238208823346c435e8949192e035c06886870d12054a01ac1190069122e1f686cd217110ce1ee8fe903de102a01ac5c1006a14cc2f08825104e20a47fb87f51ff61fac42694150d3a1a843718433045254d443d909f021606942659227233211246e885f90946159c3d582750ee61afc377881b108610bc2458d1b099113fe34486d50c51132e2e084330bc220947fb887b034a2134a9a810b0b4a5054371869d006a502c2e892270852466422e8fbf23ea37442fc82e70e16157c2599573029a1edc14587d28867213434e80570b8217844128881104e00d444d8b7d0af617dc02b8b4f001a1ae419a83ed15ee3e44388865c886306ec520416d886610c40a94035806a04662e0884d0bc21a7441381179ff64564a76403580ae170456e88e7153a1744426941504521784a9a869d0d3e1a8441288271052042c08c811727563fdc3fa87eb23ea13e46e88adb04a2349422484a30ace1eac0b686bf085e1324265848d091600d4311815289db0f7c413882f1ff61f44a76872713ba359c34286d118662d9a178c5c30bc220947fb8aad213e2eaa175cadd213e3042174caf71b0a2da216ec1d303b2103a02bd37309fe0bc40948cad05d20bac02b87d51725015e1788129195a0ba4175805705ba55ac36542dd85e20ba427682ea80af04a465685d307e203c4075845904821d6463d8c0503c2015c3e483c505ba3fec66447d58b8231246b342eb825232b455c85c10bc220bc55387d1067a02bc55b42e985e204a465683df05d102be094940b015e13e49d5845b05d502bea0586a9015e053422081418b020502178c2f115761f543f1c1bb17291f562768b1501d614845e542f185e206ec55684ff0a4210d45d042f1825232b46028ee703b2031c42682f11e951ede2e085e1104e1dec68a8b0685d703640a642e9909a472434e82e905d613e482c8ef28f5b36145d0475993ba359c5e4471787da1972366c37d0cb91b2e6b38b128cbf078484b4653824204941b645ad8146058a075c5d3055e16b407580df023e078412c45ad8ba60abc0cb860d03c2047c22c451b81460b6a1afc2ed06bd065e1f7819704810506229814089ff0134a20884c88b33ffc1e288d5120d098613094608277502c36f805e818f416483186a909f10136063804d0b02114c24b813b0eb223d492f87c48277114c3d6940b0f6e04ec9d583f385020b8a026c0c70ba2013422c82cd206a4fe427f404d818e06ec026813507e649ecac1404d88b2031c2e8804d09ff434414e404d859a17440ec83f3017222cc02682ad21f648141a584ff0e16458a22cc0c720b211741f9c3a50ea9031e0dd8653018e160424f87ad092e34b409d87b700ea1d6422c82b2827716042e884f712821b2c9f140c78006194c2e881bb0e2e197c93b9509002e1edc200829d0eb216642d686cd10720fcc1eb80c70a3604ea32fc717026a197c32985d1037613d436586b72b021d5232fc717026a49ec32f87110ea9197e38b927b026a1d541be865e8e2f194c3ea85d109f2434434e829d206a3a2c38b47d5a36e07642e88fff0ca613dc27c86cb0d520a9c3aa47ad8b0205060a0849e8ee714845fd47598e0e1c442b046cb8e0e1c448b1465f8cbe22f438b86cb1eba0ba47a6465f8cbe1d62329c45d08a641643aa845306fa1c443ac86530cbe24423accf9110560f7cab5840a8eab0acc15c804d01711c5e45e93b88cbf197ca9c88dc8abf1c1c388855e8df71eb448f465f8a0a141c46e8c0329f6305a02ec2c100b90efe022865f077d0a8e82c82a3056d19767fd865c8d97281c2908a4a8ccf09e46ea90d3056601e43e980e509b1199602784468cbb4b4c40f431b863621c2151d05923190176151865d00ba0f5a32fc68519f5197618b82a50cb919260f98f308c870f2c0bc8092828b3be47da81451d4d18ee6bf8a968337) (q (ReplayFast.packedGroup 6 0x1f5c41787d1169e205c37c87f48507170c64c85c306be0d5c0dd800d05c214cc4128827105e3fdc4408ffb0fa2427c3eb84330a0a1bec17891ff0506213237dc6f90fc221ea219c5c31fee427c52083df08160df4a7a8a3e86eb0fec86e435f86ae06ec1ba835f079b332c2828a2886bf0dd41ab81bb020a1ffc5a78a290e6e0d7a1bac5c3193200341ab81bb06ea170c4128ff7213e20bc3e888270ef622042998d7f10f60f3437181a50a0a28fc087889b0df50f362e18ff7213e06ec43d83cd07be10cc205837d0ee753d458243cd83761eda1bac5c324521cdc3b9837486af00341e683571996140466a86ad0f52040240bc82f0fa2205a40dc3f1058203c41e94815858234c21abc8271ff620541ab800c902f359c5a64815902e1bbc1e685c1102a15dc2ed48178dde0f342de800d104e3fec5a783f101e240bc342872907c60cd45b44815801a14040f68b7c8feb277427f8b4a879b16f4377800d079a170c64c8825110235fc371932f0d3a170c7fb825302163f9c0d285f90ace24923f2c07300b91f860d289b6879b170c1e687e50bbd0f362e18825104e3fdc4408ffb213e1f845d5887b19364cbc6bf82c101e205d40d2810b0d3a1b8c342872907c62fc49f583cc8fc320944408ff729ea21ec64d932f034a042c34e85d123ea157c35c478fa8c21a149e145bd801a1fd43c785bd02561f823c7c00d0dde1fd43c78b4f19321ffe413877b28362bba3c7c5c30f1e32623f2c12b0d5a4eac415478f8b862094413882f1fee1dec3e8909f0f1e3f9c21987b916091e3e2e188251fee427c3dc8baa83e30f743f281f108161de40fb878e8feb003437787f50faa10a4276c82709da1dec57b935505d11fd62e187b9193208262e182c1104a209c4178ff70ef63fec3e8909f0fea3f9c4ee8433163e52cc1e183df0e4e0824a9f47f585822caca5983b920791f967f483dd03e207f420547e1a61201260b18165096601223eac00d0f7304aca4746ef801a1f5c37747a982564eaa3cccd85169507b609586ad275506b61f281ec806b06b401a46ef8e6e1bbc00643758e6e170c3cc85df06ea17823ccc8251fee427c09d8b048ee720944138ff70ef6427c6c2813b173d1bbe96583f702561ab49bb810782c60594024c049020d146e197851a8c9f02d40b345f582160932048c5750121146e2e884531db24eac87c85a902165414464443f8a02141452140d9887e502c06c86b90d52053227ecd85174910ee2e08e1d2772177c085869d104a324427c813b20b10dd6280800919d20dd42bb8a8286eb1cdc993843f165a2a340d6944125190d7ea378ecc862f441c120425daae63e0a11fc7990d6d0036a44800c82770fd41ca92ab077637ca057c695209902561ba837707960c5418b82a1053e09a428d408d81360592026c577087500fe4408ff70ba23f8c43d8d7f0b520232006c13b06be00342bb853319aa4ee46358827105e19347fd87d127aa53b46b3862b0d7a1bbc27e8862801b00fc006813b06be2afc5508ae307be15d44d0403f8b0200fc2e0832b0782222201fc35f001a1604229813b157e2a8404a849f0c3e09745088405013a048411f400d809a15dc006835f007e0504026813b19aa20bc3e889dd0c9e4dcc43080eb1ace2fd2026c03f001a04ec1af814115c6141c508951b01d62b543008aca807f04ec1af83df007e02bc3ac837d009a17042fa857b03fa07dc59e9151170917d666a88270ef6506c58c89a115f516c60f78de6809b114c2c0849f0b621c642fa86f9016a01323acc40b0ea31f3c40584298b823262057c13b06be00fc9b98141015e0e0c60b857b124902be0a0813b06be00fc1ef840b0f9e202c0578b3d0af63352057c13b194e00fe09d835f07be2afc547803f15422684036c0091a3a1dec3938525202d00fe1af806d027600fc21480af156101b61af813b00da2ac2065c093019508c611894e2852b006414a472b83221d421afc4b506bd0cfe19f890a872f0fec1cb471387da4bca36ac3a30f511b2e1d790568d7f1cdca5546658e6a1caa037c5b500dd188e2b6890c8c4306ec01945478922151a2a9c2c118b113fe1fd87e085230fec1484461827a06ea214cae315962a3c2e085750fe6177a1afc00d027610a41af8461099715dc49244c987be2682230c501157a2a7c11485c300120f7c68e89a127aa53b4225c4b912390cde35486f508b60cda1afc429001a1414280813b06be112c0dd8a42889714040948cad0b82112c1ef857700520e0c5d6444b825232b42e080af08960f043e7444b93ba359c5f9435f8a0a14041af8aaf025232b456980af0c022b22214c00d0a0a16040a0844b0b8610a2225c58108a6127c2e0889b1112202c66a80b52ac510a644d861f1112042ca97435f8376281201fc4530ba204a49d584f7102a1a7425981e1277202a401f4261837629120d3c3dd0051054e1308db4827700340a988dd034e17441af8add16fe29bc611857b18d64ee40048e1d26be4d74371869d0ef63fec08581a518224d5c27d84291a2a12c42598b3704ea0fbc1b6838f02764ba21afc1a7001a054c2808b7d15b600246748b35176a20ac3b9890f1c3a225c9af40098b8622143c388271afe4cbc43d8c9b0bbe1b8c34e81a5021600220d3c00d02a623740d38add14de308c2bd85c10bbe209c3bd8ffb1a2a) (ReplayFast.packedGroup 6 0xc3c1c58279068a4d946c1437381e20fc496f84d704821fb42ce818f012638e21a7c0f1071609e481380ef05860db404d829f25d50d36368866685f70f2c1de834885ef1da432b42098cd637920a6c6dd069d04ce58f94bd1621014e2658052812f15c44924053812e0534006820906e600cc099891b104a220467f805317560e3c61a8571169e246c412888119fe2eac4078c6b27721b8c6f281a503a21a742ea830f104611249db85a704ee51120a6c00d04120dcc01980530c462e8200dc399053200dc00d8c59095a5242099c05304120dcc520409780a608241b98a410f262c1a029c20906e6170417b800d006630d4099891b104a220467f8053012e2dcc3f48cd30d3a0e949518dd50cce41649ef855d00f202e429686b8812f014c1c7830f27e24e1c223830f071e4a8c6c182a10dba0532029c00d006604cc48d8825110233fc0298bf1011f246c1f1808e80a7003417d83f1045a0ff404b82c100a61dc434a826904b64f9a04bc00d006604cc17d83fd07e217547ff909727c204bc0e88097029e090402590d685f700cc61a85f6826730d4518862314b21754099872f110e1d2c1a6817e82671b8c3768a6300bb0e3c18783fd248a4fc40eb81d106ce09dc41f405385820ff41f8822d205e0b5c4f680e500ba0f5c17d813300a50d360d281b1212e0ff453142f7801a08241b980330b820bdc2b885df104e20944408cff086610ec1a6879316550d361f6822f07fa0e3c1879387271e08ac841834d1b060a8436e8268887710ec2b8897488771e4c59044338ef628845318d85001e2962211c38f0e810bde0198c3505ee1e4c518437384120dca1fbc825110233fc51f43b18dda15121b9c00d006615c42e085df104e3fec412888118d61cc4371869d0dfd0bae12c823302b90a4635486b88413082400694890b820a4417585710bbe2094440837319fe546c5d543738ae2350c2cb859b27721a7409484fa85d70a445dc83f101e2350c1208ec90b2e166c9dc85210d3a2ffc0c7951b180a511c27a4291852230d45a780f107e2058c12086530bed0a465dc8ec90521023e412882711023fec047429188460f8c19a8bfe84130034175820906be0bdc6f58b068413522410482911772268c412882711021dec3d68cff17560e3c18794871a2d0a466f5820984122ee44d188251fee320c5a7420986e6268c41288270412419414843738b822e041d881ac85d7003417482eb2a322ce42b88c6b0dda546c59542eb85d60bde59c8c3515ed0bae2e082eb0ae2177c412888119fe30d457a932715dd0bae39b8afd163615dc21d42e98b820b62148c77b05222d3c00782e885231cdc99384130f310a2e24884f8801f0e3c38b400d801e0a2c148828b001e522456e82eb15aa0f7c2e0800d0bca2a8442092a70bbe53b497a85750d0a2b2c571940b0d6e1a7412d946106fa02d471042eb801e0a2c3ea829183762ac2145c00f052206ec17583df051617042bb850d00510a2e175800f001a10cc145829103760fdc37c86ad0eb20b1e1be852285230a44006800f05d610cc163940b0256174435682e709f64d5c3c693bc858f17041ef8153070a13f2148c00d001e0bac219828b07be15dc2e0861305ed0a2e37c83fb045a0fbc1c78291061e502c0878373229e017c0ea833928a20a2c0188347058e0cfa17bc5c10bca2db417b8c9887ef0f6c5d242eba912003c17581bb176d0baea44800f001a13fc006800f2912170c1fb82eb1fee1ed21fbc6f90aee14849af83f717f913fe2f28b7e886710cc00784ff03762c2a27fc00f086613fc00681f120b615860dd8b5289ff522421981bb001e2eda0f8c3dd0b8607c42ef80290b624d7a276cd8517f910ce006800f291216f40938cad0b8213b41ef84ff08662cba27fc5c107fe049ca1b81d903a632b432a84ff193220bc3e890b90a1b0e0c5d744ff85823404051869d204e518427ec38317e913b62e082d9166d10ce1c1815287ef069408742f7904a27c44174209841213b215ec3dd16150a0e57d8d8516d907b627e8b0a835714343e1411987b628f2007c00d20b6003a068c0b502c1003e141800f02320a0c00781ab001a2a7406883df0b8204f446582e1282a213491185e10c9a209c7fd87270e521af434486870cde1e9c18441ab801e0a0c377811983762a52068c50103da2a7a007c283057a003c0dd853301a2141450240d18b8617844269535155a2094413882f1fee3fec3e880d110f5003e15e8283001a003c28083f7001a0a0c0078501058204640788175102a1a1417b887329da06ac56d42f79fee2204a598c9f05ee0aac0b041198f72170c08c81ad03da2a3208cc2c10b8614cc7fb88812966327c43d8c9b265e35fc17b81a500d21b8c0b18165023203b407080790bbe00c42b385150ac2349405a93c487ef07b4557400f801a170c29985e1109a54d44128827105e3fdc7fd87d110f601a41fb8433001e2ab2219c5330b86178442694152a6a20947fb887b00d204644138ffb02161b8c34e8d0102ea206c1e1868502161c8c36888d305cd04664128ff710f6209c7fd877b0c9a229c54588e715a206cc08c43f7a0ca53d430d8aac857b0a0c00683f70dde48a439b948b037600345028aa91556246c1f182bd10490d7e39b91a486af1aaca2d42f189fe2d32141c42905060d7c1ab81bb001a))) (q (ReplayFast.packedGroup 6 0x38648ff475187be102c67187c70f9e1b44440880b23fe33542cfc6e30ace167a3a1c7511acd17fe2dc85d3095609dc8cf85ff09ed10a62eb842914ae2f2456283051cb2015c3e7880b1346034c0d08bf30af6559a214c5d708520e0c55b8a091cb21f1c4408cff15521184069442987be102c3e387cf1102202c67f862108522aa23a0c1a115911cee0e094968ad70f8c36d94bf0a1e15ac9824733a5da17de2fb815e84ab16e412a44779fee220406692e7089902a606480a880ff01fc27c4179877605e2064c47701920a0a23bc47709061214757472d9d763f642388eb281533ab475c409d81520274018471b82fe204ca2b46ff866210bc2bc87b30ff614c2309c30b0c25104e20989dc8df7544c02f46ef85c61ada355c0a505bd05fe2e2817e8d13424c7bd466b910a1e1c69146678d5a372a332cd2d0575197e7fb88810caf174422646538252095a322c12b0c3702d40b2461981624032227c39b089d095612a8dda830f05ac0c3800484ab03cc2558255111d184e1c287af09e910862d880a50841180e05882f28c0302c4a6745f7824a00c22f7c56b184d16f63df86028b6331ec60283c5037e071416f80a325d9072e1cd81cb04450d8e185837f06c5113e0e793ee8843301409481bf038a0576051815c879707249f740df8796108204cd32b0c5a113ca2580df013200c22d6c18d032a00c22d3c1a527e5163e16192ec8b07160ca33426784ca099c3e0455d8afa17c22a9c5ef0a5b30140948c57235645dc83d45238f7a0e1a288c3990a4513662e9865e899f042c0b244b983a616b2046c125011902f654486ed1521011e02392b50179011e05e8511008d12b61fd934a8357172411481ab1a490d86a63953e822712b471a406b897231740ed4047817a0d84023806a81b31a5435d406b95ba2afc06c806b1421036656e92d5151e1cd4a568acb07da036457485c50a5a0df432e888528821cc2023c0bd06c2044c55d804709b22a7439a8a0d0cd22a2c06a88490efe1fe42a98adb2902133a2a9ca0d0e6a136454e8669151621243bc888101aa050401985c5119e1aec34e86850e661914a3944d98e6a283488f85f115b6159c2be934d085e00cc3c3850f100e14ac294817b0da21b6c4e18ac6805f1b6c01740478e6a1aec34a8685008e233c96a8a8b07ca0b8c2a984d9158e51d436d92488aa70e6411591370e2a159c2be86d10dba2b7c4848ac680d70c1439a806b0d7515161ef87290e4e102c34286d118661e12089c113017914b61ef878f0d91044e39a8113119e1a1434e83df29da21cc43c887f110220243e887310e5a102c2c785c50dc60df438d87150ace15f42c386d129c22b9227fcdd729d913661d292a3240a375225cd3c101de1a141be86c881df09e481384d9197a03ba23fc7790ef616949ce4361817a14441b0436faa9e1aea123c3ef1bba063c207824686c32ac405e83610e6a19a488f8aad155e2a0c1ef94ad085e3e645548f8319d255cc3e491b486c32a9c39a8aad152a0f7c68e94ed27aa1b442e6931b15060d84559857d00761664692877912923fa426285251fc10d86a568aa9045217249fb850f15560e3c3329573155e10bc7bc84b927b21f0c3bc8948817b52245758ae108fe13fc56c8ab5017a37ac55240bd87be23f495394ed27aa1a1434380bd159e04249168a15019a03c41b78a92817b0f7c170837f067a18643e3828f1fee0d6c1b08c9b017a1bac3a1873a89ff11fc00d847f154a530c55a447f95c22b0c23f84ff15b22ad43008acf0212285409492a3074a375404d80c6832f03ac0cb44ff845e0ff455a84ff159e0fb4187838f0a1b08249c793870dba08ac968805e89ff2b84a8d8a1509fb0c140aa447f954a2b845618ab51a3a53b49ea86850da211fc6198ace89db042c4f4447f95c2245455244138b4a1f1a1d8d3b30e5d0c1e094816285073f547ef847f1d7509d61d2828127c507b62b884cc827733fc0d883b080af132c09d805707de014c00681ed134630d441288271102201c67f8275071230442198bb684eb2dfc5bb932716a507b69598c2880af014c0068057134620944408cff186a07b4608896f16ed07b64d188271ff619b413a4057985230241f583e30fae1cdc8218beb29be307402b8b8a827704ec029800d07be0ba45a185bf0ae2268c003882700521a147fd83850e4e2c943688c33161504ee14189a3104e3fec41288810276014c0f68389166e33fc8d88c110da208245db41ed8506268c4138ffb0ef62094440857100a60c1c39b81ed164a33fc1f18b2f0e4e0e5436888cd0e2907b66c28cff17ea4c9c0f6430789da2cda141c13b00a60034614800d00a62d0c1418d8507123022141c7370f0621fc96986ba827704ec02989a3060e20944138ff711021dec1418c3516fe0f9c2118cff16ed0a0e6418282860f30d457d413b801a17040298b43185200340298b8b0e6e04ec604841307ce0e846788c1d0786495c658413b9b0a06043bc915102760c1a27ac38507b6101a181c77906061df219fc36d049102160948c05235613e47328ddd010a0db20bfc1b10dda05fa181c809044e0c0a175c6db26a5065e1f880f106e6065c1208d43031e165c08f82ea84130fb411783fd071e0c3c97490e7068e4e3c9c3833f04560822256c78b1112515a248c69d0a4510ee08585528867) (q (ReplayFast.packedGroup 6 0x9ae01585da83af075c042826b001a015ca8c8adf07ca31eca8d83c515a233fc4428ffb0e522ab4142c68503b509ae0eb80850712175c21c869d277200ac0d0882a83af02140eb805704d60e24506426b8f260e2456e4207a77231ac34f86a10dca17042ef88270ef621240a5c5c10bbe209c7fd93b9044e0f9400387270bb2052a0ebc08503ae12d4113803307ca09ac64493b918d6001c413869f0d421b94103426b8bae0e2401541d7810a17040dd84b5086a06840eb82d91555075e1f285c1044e075c9dc8c6b0bbe001c34f86a10dce209c103cffb0bb21c9c315839c83af0e2441540bb8252175463d8c05077206fc0e2840f052a11641b240858176180c04241d198f60f146028c7f25da1aaa042c085017607440eb8057150e04a41038aa883af074404280bb03ae05f409485d522ba2a1c593869d11ed075e2e9817d025231448ae8a8716461a742bd93b883a3021405d81d1001a015c5658acd025217542e082270f05074604280bb03a204a42ea915d0d3a0f740fe93b90ad22b320e8c085017604a462881d1004703d434b8a35004507461748aa882bf15dc0af418f825250bc35282390baa448c1fe830f071e194c63081d103ae038c0c787190e2a124c166418f84d64974115415f8ad22b020a6c0a702cd02f607a86972781021604280bb017a0fb463d85b10786065414287e6823f0f7467a8989098a4272057c0f5015d02f604280bb0c6602f41b980eb082a03c496f818f0c1a047c9f6815e817b1e340068057152212ec37180bd07fa0c3c104838f21064e1c0a6478d81ea04a42ea9123015f1a5c26f80af0ac60582319c085017631ec1e2806a8aff547409485d5180a06fc0e2857e810b02ec30180848aff448c071915d0c6645da042c0bb0afe03ac1f7895b0f1a1a74075951b01091e3602b8ab30ad24ee22bfc0bb0afe1e3402b8a828f1b04a4a17869d15064ee42bd8571161206845864785874a0a043e2457f82521754113857f001a015c5598ab10b7e1e0e0d6888119a647fc34e84fb094614d63e18535124915fe094942f0d3a17042bf41fd8b824ee4a308cd303fa472a3bfc6ed19fe204c6314759874e46ac87c913521fe41647fe47519b12512c137442999fe2c121d6c6d1138502ee21480bb075a2e4431085bd8ad224921d6c3ad0bda0e9c10683ed0c421d4450d8a4d0b7a33fa3a8c3ad0bda083431083a71bc21d445898b170dda141ca0a475187da1974442882719fe257c5eb45bd8cba22121d6ca3b075a00cc1d385ab1726127437184ba8b571bb425dc56918d50eb61d383ad06a7161420183532af61e4c5cc92030a0e06845cb43538b824b944c4907f24461b4431587c70a0e220439891ff0ce61b8c32686bd0d4646b442989930cdd02ee21480bb0c420d4c3a183df114618842df81eb271a15a441393b918d6001c0148ffb0d421a7c37286ed27aa0e1c31585bc86a70d4c25d80ba8b3f197441344bb88520e9c10683ed0c424e342b4882718d6197437186ed093a287a1fbccff110206b21a9c0bb0e861882112c5bf07be15a484d40bb817628f405d8429044a064c1d68ddd0066165c80583f72719089621483a707be12ec50c85c1044e089452281ad11021cc48ff82e50dc61f0424e8a3f19fe0d4c0198db50d1a16142629202844b17044928225078e167a112c3a70449167ea17869d0aff01c439842258ace089405b8575148512ee97286d107be10343e3888123fe167cab340bb8b5615fc2019127200a1f3c40587c711020c1421484bb2856246c5fa85c10e62559c9118cff0d3a159c28380331806072405d457f8806449c80287cf10161f243bd87c711020c142148403224e15fc97285c1034515fe972922323fe1b4428386e30afe2c8a2d5c4290b5600cc3a1c3df200a1f3c405938c8b57170418281c90b0a0f7c80287c70f9e2204405873123fe246c34e86e32256245c2d5909d0a0e226c5de85ffa81616140e483a7045e23d4a1780db078e23fca4a919e8a8b042ca17445584ee17fc8ae91230d261152214c4290a8a175c3a18ab7140e10d4069938d104e20bc7fd87d127aa41fc36882092a491d0e3a18a090ea2209c4178ffb0fa24f5483f86d104121da23a8c5d7086a1d423a1c3df0bae0c1472c87c70f9e22044058743123647245658507159206843a8d38d01a51d0e97286d10bae10d406985bf0e86177a2a2c5450852015c25a83df0ea226143ac89a30ae2209c0038c6b27723fec37486e50ce6052c9ea47598c422e423a8c057096a175c21a80d3134615c44138ffb29da4f54368862b041231ac9dc89590dd21b943cd45458852015c2a28751147a188434b8571259e4ee23a8c5d7086a025c06945458bae39643e7880b13464dcc06944298a8a0f7c2eb84291572282c18291c92ace141c2828ad30efe2b52214c54508521d4404b862117251d461ef87510b7e268c2b8882721363fec18294ed27aa0f3c51f47518c42203451f434d874a0d322a2c4290bae15143a88a070b821d6448d8cd50bc22afc2838abd0eff06842b480d28eb30f7c412882f11021f4467f840d0c4254923a8c3df0706359c67187c70da22204a5a87438b3e47fa2a2c4290e861d441be85450ed24b94ab386d10ace1d623b4c305140915163108cff0dda2214445933f1ff61f4418285448eb3281472c87c71102) (ReplayFast.packedGroup 6 0x2d644c2809505d204f4192826f16210d0629d85de85d3025402e80a316b20ba42e18985013a07ac5258795162206f49ea94ed0c563fac5e785050d0e1784412882f1fee1f4471a953f070e50543de86e90dca19ba04ac05d01462d642e182e90c420c94588809d17a202545e781ad1fee094c0858fe7034a11844c28341179a061c44943418b06027204ac0f5075e02c43008a2b2412058493d86f9039e1f641dd8094864b0ba497d809c85d3028c5c842af8166230a08ec0b302cd028e04e92c30145034e2ba85070bb9028e02e809d023a0abc0518147074e1884069938d061e23aa051c05d013a047415785c1074e0ba465f8af1034601c42b4857523fe2d8c5af86e320ea028a174c5c107be0e9c31085690346001c5788685187a1b52157cb5d0b820fb41578cbf162a0ba45ea8423104e4e340eb8be085d30abc65f8b1500e24cbc34e8d7f0dc60fb41d383511076161432e878710f6326c0d285fc855f08a44c783ed074e293c31081bb0ad24e34287883b18d64ee49af8e1d104e47e418786e50dd219dc0db81b5021a201c2118b150326455c6c48bdf040f1b44077c16d0a51034e3108569271a034c9af882703723fec58993d503260eb2051c899014603ba0d1c3ed0b3e177a08ec2af013a2e5410381a3027a0f7c2e18229173615a42878e1d224a4d7c0038c6b277247e403486730dd202fc08e91ee834716142a081d707be170c5c98b0110824a9c01c90b927aa33943bc81a2840f02741578b9507be170c0f582e9006615a49c68651000e31ac9dc88410dd219cc3518207070d0ba6a058585172a0e9c51d81bd06a64f54a7681930da21a149de8d890e320b8c37a8606855f01745a442898cde148a137d38d030f170c41288271fee1dec7f38253030e3fa2103c8510f75075e1d385850df2073c0589407260d061e0c3958e82bf16142a040e381660b32069c3ed0b86177c0d386cd104d00f62e18ff719ca3f9c129868d129a06cc01e409d813a2adc02e8b5901a630d45e840d3813a034c55b805700ba2d642e1815f20a2038a0afc09d03762e42069c09d1796132c55b409d813a01740698a970e6e0f9c0af8ac127ee4aac55c415f8e6e0e841f3800d02be41445428cf10786345c004415f83762a9a069c05d013a075c069815f0b86177c9ae8825040e3fdc6418bd881a7075c02b80d3010909ae32f882483af015c2e081d70e6e0f9c828826b16c607b49558b5a84d706ec5a44207904a0e841fa830f1be5075e16c8af0807b00f4002409d80ba027455d826b040e2aec0eb826b87be2a5c2e188d70bbe38748928825104e22047fd94ed27aa18ac31d93b90d7a1934339866f0d85081e006815e813b017404e82070996170c16c8b14840f02745ae8af10aee3354413882f0fa2122c5a4409d80ae02740ebc15f01a70684026409d80ae3fac06985c300ae177c4138ffb07de075c9af81a51c3a042c61a85b92522081c187838f29da4f5434286d10c5a0d1c13580f322f213840b0863f088a12bc04e426b871e16e40198d9522ce0a7c1b84207a6ba2e4a0ebcc350aee2f84042c0852771034e2bb892516b902ae3428170810b515470e405d81a6180c042805d01a602ac0cad2c3179502ae0558195149e2f7c5ca820d0f262c520cac0ab24222c542e08b950bda18845ea807119fd034e069951901a601740428bcb1576015c0fd82e91629034e02e80d307122adc02b85c1032e038e16c8b1081a701740428bcb157608bc2eb87e301a607b45ea83fd061e0e3c5ca83ed0a190176071805d0842038ca8c81d680bb038ca8c80e300ba021456380570b822b1c0be82d91641038e02e819501c6081c0428e6b14b1065610381bb01c6017404292c317fe17041358195164109ae7f58bfd0a0a15a42ed942b104a43645f8420781c64b0c0ebc05d010a2e820cbc5d507d6207400e943281c7021402e80e30756021402e887701c5063e159803728c9038e52c8ac700ae2e843108571040e3fac590405d80ba180c02e80ab010a017407185d5074e063c0dd83ed0bda00cc0ca8a630dda33fc44288871ff61d2c8d88c630da2069494b825904de0f1c1a441958ad2081a0c7c0851482063c01983a70b8215a40388c6b19fe1b8c24e8baa831f07242c2867b00062ed43c98507176e505442686e30d3a245c2ff40e381c602ae1fc9333073e1fdc0ca915501561ad20c6c6d10ea1038e07185c114422c1c0dd85ed16722cac67f88891016063459b85050ad2176a0c6c5ed165633fc443874b0dda1754287856918c6548c0d28449212e465411c828916720e9c1e183b918c606948738349031a0d02071d211074e08340c98ddd0b2e402c3a8932b04721d6202ec08503ae0174a8c80e31516065c55640e380ae038c0fd8b390ae21704287813b031e2caa071c5d300ae04a4891845d180a058c0e980e280bb02140eb838906e62a2c2e08a0d0bae0abc019832515ba1414556805d0e5e2224405826a80bb1b8c376805d15a10c969488325004217541a0801d27910abe006940b055e4a4414a43738712015c1ce929106e600cc2b8805727721a74948801d285d0e7602b8a21073a06ec0d0957b166a20ac045850727721d9c34e8544873b175459c857103da268c63593b916562094371869d071e203c6f29195034a11244114373a8160abc14ac5d308a9))))) (q (q (q (ReplayFast.packedGroup 6 0x20947fb9229019e2c1c70e86511fce042c0d2949119ca2c12067c5c30bbe209c7fd877b104a08a41f289490fbe405c3938729019e1b5c28f87c30cea1a2c3d1884a857b18ac22540ad8ace075c09e806b057a15a42ba8b0d161241d422980ad093d0af63ca85c3027a48a42b4857500e200cc44d8bb4804b1be401241d7a0b6075c03583a715de0e1c2e0807123fe1b8c8d686cb016e564a0ebd05b15de48a41f2905b169e335463593b90f26001c41386730c9a3fec0a586bd27a9001643d8005193502b605680a107a20a4c628810482eb46c4577410f8372313a071d38d0a1e4642035c10f063a098494582550752043c1f6831d04c20b041d0842b256e00342e0806b02ea1a1407182bd1b6a0f7c394887310fa3fdc440880b1fce177c8f18d7e81c700341a48461086101ae12a810f063a09841d082c107da4adc006842b07520fdc15e80e327ee01ac54840e387520954087831d04c20b041f692b7001a0e841fb842b057a075c2e08ad7151206b4a3f80e287ef00342e08aa106922a6c1fb8a8084ab043c18e826125160e8418e8261021e48a431083a905824e3441288271fee3fec12a8285850a53b2218c4cd15350ea602b810f063a0984178c2c10d2e076a087c2f100ae043c006846e821f0c74130922905e200341d085c100ae177c4128881152a4d7c6bf81a50dc6043c15e83a915550bc6218845505e211be2b48ab288c315a4551445588620bc40d08575155d10c618e8261074248a421885c105e212d454a85df104e3fec4128ff7063a0984635887b0dc6069408782bd07be53b49ea88410c562b5c225c2290bbe20947fb8827277231ac64d887b0bb219cc32686e50a7a1bf48fc80bf095110c617883a1010a2a52178c57705e208a42e1843107be177c9ae8c35104e3fec2ec94ed27aa18ac63593b90c9a1af4339862888630bc42e185df104a3fdc9ae842b063a0984635887b034a1b8c0878baa85e310ac1d0831d04c217042ef882f0fa22d3c6358d670dc60bc2215c31d2452098217bcffb07ca325c8d885d90f8218ac33982f682471ab409141d780ae00340eb80bc857b0af456f4415951a04ac62843eb88de3f7219cd14f06710f3605393a487430c7482d8260873b0db41204261a9120982192cdf3104909861928053012a09841b9c56909910986192826100a601749c688271ff653b49ea83cf15290c9604a826100ba2a7402985330bae00ac2df85330bbe4d7c70e8369104a06e40858a0d15a20e3c9dc80650d3a13e442f80b5059b0b3435c42bda7ee2b42130c05300ba025c61a8057169e16fc16c8feb15ed095654e8e3515a1075e9fb8ad4834f3fec00441a3a8161ae417186930d7502be25585d1232a1f6c22d809981b6467a029d48900a501b60d0810080a7025402e80af00da00cc0d181a703ae014c04c81470b860984586409980a60e9c1ef8d1d13424f542b386d10131014e2e1805304aa09845484255866a2aca0ebc1d7028e2d520ebc0531545069e057806d006602f40a38bc2834730a40d18033028e2ee20d1c05315bd02f602b8ae880db02bc04a805d017a01b40d382550346170c00683df057a075c4d0800904c23fec1ef85c304522c14420872927aa112c2f042bd827e170c50c8261835a169408f41a3827e00342c283a702be068c1ef89a10aea347452193d508a61b4424b925f26a1069e0d3825584c206ea0d3c00d034e2bbc2e0807111360e720d3c15f0376552c83f87cf10160f3205ec00d0b0a01b405e813f034e10c412a8261828e003212ac5c10ba200243bd8ffb160e0f9411e8c97035a12fc0d541a7827e00340af8430817b003405e8147169d01b612a800d04c20af40d3814707be26840368b0a834f069c15ec5c3001a057c0d183df18862912130c00d0b0a17041308afb0ac2075c5bb80710656334c3978b850d421a7c37385750295098600685c104aa057c0d1954b20fe559c2ba87c711622e1212ac00d0b0a0e9c5bf85c104aa057c0eb8b3718220f94004877b1ff6405c8d8817b0da20d2c92f8071075a1494293872f064a094212aca6f21561d3c3c588bf11b9069e2e181bb057a310c13041a3997e1882071c1a706fa068a05ec1bb169d02be04a80bd04aa02bc01985c3074213241f5841506e6038ca5544158b860e8426483eb074e159c58680b1059a0abca2793d487d70f7c68e847f27aa21641e0c57715210e869088feb02e21a14a76887d07822aca057c3a1167200cc2e18071075a094c085932f0d3a13e40578bb8875b0f9426d43a19fd62ee213ac5b902e203cc2154255812a02f413a84c90ace0f7c2e8940b00123fec2ac87c708160df439487270d0a1b4435b871904aa0b8a1cfc5a52acd09d605e81a106e602142ba8bb484ab1be413a40bd80ba095405e8032823b0474011425580ba09540d08373073b0e1c49241018aea04021c3c57516a10dce011862084ab502c2e881a10b82000c5be85750bbe4ee4413869d0ef63fec8ca845b01b6095457b83e505b208f468891b1153a03340bd86d1074e55e426f4255895617442dc8255295d02f605e8b5486a709540b8871f065e1a4c1714351915e2bba1a4c05715450c961ac8fc485d3027c110425587de0952157c87310fa3fdc3a682510b4e3442137c585055d065602b8ade813b174499a4095813a028c0ca805d0146) (ReplayFast.packedGroup 6 0x1f0c4d08e1d277231ac9af84a5094e01a43268962814304640128ba10c62046405d8b4f014229042e0800b1fee2204855825310f64cbc5ca810b034a1a742ac819909f2198447c41a7834e4bd213ac6770d461e8442d42218dc61a7416341198176028408c82210512170c1ef8c43055e1e1c7fd94ed0d0a4bd413a42af8b8617841ef8c430452094c0858149081a1f1c133856f012a4e340cc803285134e3466a803303420e1a110c11901762094413882f1ff61f4411083df0e4e53b43428ff70b86094c01283df081a05242058c93001616e49878d2d1e7a0c9c13ad1a7012908864138ffb004a4bd45a54119814202ec0f58a290b86009451e8119096a09d466a938d0bc215d497a8873254e34747fb822084eb00946a98a3c84cb0ebc05b86650821085e12f80f881430284005420f8db64bd485e85308143256c1de8dcf031653c407992ed0e66028413a400b8176002c1078265004a085c0858c9b1c3a219c3c34265841e002c05d8af7004a2c8408588b6841f083c13285c30016042c12987870ef61e54144802528ea28f2144c20f001609942e1810b04a61e1c70e8ff70f8e1e7c01280b10ace4c1c696841101922e8a132c20f01760094a568b4a848f1b8c248420f8016042c012820f04ca170c1298ff70f161f1c4448a1916060f6c19e840d160a03fcabd420f801609942e1810b04a61e2c4448ff70f8e1e1c7fd8229004a04ac5818b0107b6102c997840d05ca0edc190872681ff4cbc34e82fc8073083c97c400b8072002c01294ad174100e6583800b8176009401c800b0f2a03fc5a9854f169503fe01c800b0f2a02eca2f84ab048e54dc8518e8b0d5a0d5c07f80b71d45091e3ca802507aa2d2a005c2470072517c0f58025001628f2123d45f017628a201cd45f0176091c144810515de00945818b0b07b6141409f8c3912362134a9a8b011cfa1a7417f82ad00710a26a2f8a18848f09942e1824728be009458183db18862c043568199006606ac9ac8b0484cb02ec57742478176517c50b8025143a245450d86ad03320c8c0d59359143d08fe4428787104e35fc1a0825084770694627400584ce001201ecff7110226cc43d400b87ba170ca3a81890ef21dec23f8d051fee00f44138fe704a64e34184806900161e92087c37f021d08862e18fe704a601a428487fd00171d7c3b5800a842f52b45b4420f847e4c1a0ebc0b102c1061e9cd805c822f0f6c0c340bb8176416c0e38033022e4dbc0e485850022006600c81910476083a0e3c1bd00b905e680581c70736075c2cb819129ee090a033d4f100ce06fc41a82de80cf0ffc3f790970316019c2d0817883af402c0e3876e817702ec08b41b38d4e33fa08bc11720b652b402e41178366416c02e81171a5225e42ba81411669045e82d805d0c06045c4bc41bd9aa64e320d9c5d52016416c02e83db0806180c0d9957b1b7210320d9c1bd0066287c2e0833d03661f1c2b3857511020cac51141bd8b7e15a40d9c3db0806426c014957b06fe287a0d5ccff1fda0cf20c3c37f200505d634e91ec822f15a401940ada356091a051d05b00b900fe0dc877e804b028c18e802500a6017401f85bd169d028e18e802500a615a401f831d00d602b40c9802501460e9c02985bf06d24d7c2ef81a5104a35641cf8a40815b0c7401280530ad202b408b831d004a028c03583a700a616fc2ef84c9104e20941878b0702bf10742114117863a01ac1d3802500a64e341fa830f064902b618e802500a614cc051803f06e623e201fd2c300d5009682d806b004a00fc07380ad02be2d342d58b54815b045c82d803f00d600940738a29169a02b42d58032815b01ac1d38585015a54ec9014117a0b600fc03592c3169d033e9db8030807f01ac012803f269e404a01fc025063a01ac0f5803f0066039c06785c327ee28fc4b281bd07be4f54a76856918d64ee4014862b0da61ba43398288819f033c01fc025281601ac2c2819320ea0e9c07392c3007e170c9de825b02ea042c12981170f0d05d6035802503264ef41d383ef06ae052c10b82210a7206941e18fe71b121e1c36888a082974ef41ab821704b614e417f83c305560d1201fc58514822eac01f8575176a114c20282930c3d00fe2e889690b0a170c2ef935f1c3a31ac9dc88251052069403481b3021a1b8c37586e7035600fc2ac87eb0442489c33b8449176e23740448bb502da1232073c19307de08b418783fb0672164a067c03324524fdc21b8baa815b41d40c983ef252216e412480e701f2070c174403d8f2a00f4132835a804b416c056802515de28a42e080710e621cbc32680cf03ae0e1a067c5c115de01c439883e50bbe001c41386730ef63fec80b823d02ea147c369937b097e052a012c0ad00d6009450c9329160e0f7c1d3803919aa4e342ba8b0d04de2c2201cc82510821dca012c02500d60b8405682af030e159c2e18071075a00e42ba8fe72a7e06941be8d7f0dc60d6491880cf1759009603582e1015a0abc0c385c300e20eb401c85691afe3f9ca9f832306b2009451f42af8b8601ac157932900e20eb46bf8c9f10f61b8c0d283a724622eac71a8bb90b0a50249b180cf278a4c22157d2291481061e1f285c30452177c41385d9030d075e03580b30b8201c4398869d0599033e05991ad055e4bfa056c06b03ae170c05685df074e)) (q (ReplayFast.packedGroup 6 0x505441786ed0fa22a6c72c9327153909560de8a9881c708fc01f800b0c423fac2e0938d105e1f4472c92c3271a209c7fd8825110206f42b4850f00160fc49d68b7f16d20e6c0c992e90da21c9c39180e30766255a11fc03f047e091c5018521145908fe01f81df801618841f8938d0ad206f44138c6b145a3fec3768193074e4b0c51792e903be28c2103c5c3047d034e7f58056810b0f8c2e18229104a209c440803d04ce3fec398872f000e1c9c37486e500d319cc36c8780807f01a401f8095064a1884005852100a752b4542403f807e01a464983690f0e3fec2b4857700a61884005886725ea2a1a01fc069007e0254a568a1a807f01a401f800b040e021405f403f845218849c6803f0ad22094413882f1c3a4d7c63593b90b4a1f440da86e90dca0bbc0de907f05ee287c9938a2080d301a412a80d3012a12d413a803325ea197c439426b84d63262069c06904aa0c7c12380d2815f12ac2e8832f29d602ba069c31f19263fdc41287871ff6170c9c68c9901a600cc97a874084ab0bd4019832505ea0cac019406980d20c7c7f58207010b0c8c04281a11179081e0058025037a0952034c2f500660c9405f92c300d102fe17a803300ae091c0de8a0880d3002c1f882f500664fdc2e18229271a143c2b48825104e47e470e935f18d64ee42d288071ff602fc33b8069036a1ba4372832d032644245378a63115a081c2c9432da2122482195c56906d109d62e182290ad2143c6358e1d277247e4374810d04e90c9e04a852115750c960de809484ab095450443218032002a18fcfeb00150c260058a9485eb00340dd800a852f18840054273a0a201da12acc351459007e12a8a08803309cc0c5872b0032007c0a74273906e0a5c1e183f1048209cc12240198baa06440c5872b04ee1162008d36f0022072400c42e9865a3ee20ccc12b0331049e35686670256115a017c50f005d025e09382e905ea09842b880770b7e177c4128ff70612414404b8c8316d10c2609382e905ea16fc1308c3505ff0b6457942f580ee061c174c623024d0b360168aa8851f01dc01c806b1fd62aa2093c039037a01dc093802381ea193c0114257918e2a120bec17d00ef522403b4195807a53d41be94b480ef0c2401c805700d601dc0ca8233837a2b1a03bc03900ae01ac0068077159606f4574407780ee00e4035800d00ae08cc12b89151599095e1748076846700e402b800d012a06f4560412780d62aa203bd4890072015c03b806b153200340de8aa280ef08cc01c805700ee2a740938a970072015c0068aa3152a0b0401c806b153206ac2568a9a824f00e402b8a8115420034551806b15320f6c2df811f823e1fcc16685e080ef00e4035805700ee049c6f58aa8824f37ac09383ff0072003402b8ab3155a199c35685d504ae0a3c98481a509460bd417f831f26b22b5218fc2270b7e528c0d685350e5d0bfe00d8a8880ef00e402b807705fd0b3667482cd24b501de1f18039001a015c0948c052a360bcc0b18077019a031c18f8d130d3a003402b8cd3110a1dec11e8a91151606ac544431f95822aec0d58ab8861300e4006812b0cce1ab427c864510bd08ce01c800d0252301463d82f32a360ee411982450c3614b217fc24700ba2a62129cff711020194129932f10be13b2172d0630c0109ee2fd82bb094209ec223411d81ea0472166c3dd044e0b3464a877910e651dc7f442cd863e0c849504027804e0b3201cc00b25f600e2166c3a30b5a1c4a01cc00b0bae038405881470c0219641d785fb011a4b6ca2f8039092a00c427982e324f613ac2dd86f30d8a0c62071c56901c506560068194858f0fec9a2413b8b8a04ea157c3db081102f600680bc8193159c064409d824a0272144c09517a509860f583a8848f0c741304053863a014a070c0e10b1d015e0f58056846f08bc47f41cb8b2e109209fc50526d22122050c10b27a1002e961800a811f15a457e40298e9a08dc97c400b8016028405d8025176e2d3c5d085c30052023c52040b39aa61782014c00b01422edc0128ba100524bd443e880b058e09bc5da4029801600945d081bd1771002e00582470b8602841ef8029016604fc019858503960a242f08505087e24b451f4289848e002c05080291aa602ca0e5c5c306fe0cf462787c70f9e06947fb880b04a617840859467087d04fe123800b014200a40de80b3804a0f7c2e18a3d0a0a04fc2f09535012a042c356935910822e7a014c025148a20145d2400b801609bc01480b30016161412381cb0db6339c1578bac8397170c28085e1104a3fdc7f381a5059900a6059800b07be09bc2c282470b8602840128029174502ce00580a1004a2e940e580b30db6339c2278bae839700940508ba5048e170c1448bbc8017002c12382e505fe0c942c580b306121b6c6738bb10396059a192c24705ca0bfc2e18309177e14040484309848e0b940de82ff804a2e9c174c3df0b8604f408c42e5804a02845d281bd1785091e2e080a101762d4c1728a290a0a00945a583db0bc220bc3e8833d200a2d345a4839b282a091c42642e581760b945aa826f017600945a580a116a62d441c385011aa6178a172c0bb004a0b7e0de8b4a805315d4217868900510b360589500858f140447842af839e1862144d2f50aea1d22014d35f00520694909411984524e342878569104a) (q (ReplayFast.packedGroup 6 0x4e3201fc05300d229641f280090b7e001c00582c1110233fc3978cd314ae1b8c34e83fb0736065416383012a2a00fc516406980a6003450e8007001601a428286ad24122c92034c00d00a60024005800705c22134a0a869d0dda04ca02ec053003e29640f880a31459014ea5689790aee25e4034807700720034003805300b901a6a568069015625e42b48033034215dc0068575151901a605589790ace015c17a803300d201b42a78ab100ae001c0428add07d24c9c81e93fb15a9021600387951bd6034a036c0ab12f2159c17a803300d2015c2e08007142206b4502803d1bd601b2034c2f50066015c0068a01151e141448d8a83104a220467f920315124c9c545405d8ad20f02029c575082900167fb8004801f001c0078620807f04b4360400f87d21d4c644400d80ba0244003800d00ae00b401f82611696001c0068057186a003a026c4ab2201003e019822d001d00fe290800d800e0214035800d059a0214035800d009a04f400382f5159600cc282884d282a2aa434e86ed297a2b12006c04d027a08b4003800d037a00cc007c6ad001d003601f83db001a0214026813d000e0b8417a80330356238456a850512362134a0a88270dd21b947fd872700d21ca201fc04d027a06f40198007010a0d7c01f400d810a013409e8007001a014c28281bd006602f4402939b00d60bda029c007282a2134371869d0a2100363368085009a04f40298033001a001c057850702462b6a057c5c10165014e336808500a5026682d8a988123416c0034085809a021418f8091000e002c2d180090156026405785050a0e2db46f08b84815f16fc00382c1282a1784376882716ce3fec14240998156001c00585a305820fc404c8b6d0a0a02ba04cc22d013102bea6b884c8123002c7f580908133064c1c6917300e60dd2048c0070016168c00480911c562dfc9d6908d1235021618f804d045200242df800705c24fdc04c80af109a5054a9a85e1010a1934372810d104a3fdc43d81b50a7a1f0c33b86a310a60c3415f83df0f8102be004800705c2141413a4085801216fc00382e1010a178204cc0910016001c0048207100e4fdc11485bf05820b8471589b91822141448d9535282a213441280850222043437486e51fee00f4a598bf110f60f0c1d381b50a7a36243e186d10cee03ba048c00b000e01c61f8822d12e21ab416083fb0ee2410415287e504d20b5a026c04d00bb01dc00385b901e604ac83381990d5a049c145816080a701ac119404da91201340298a0d003e06ac50583db000e15a4a5a8c6b04424ee2029c0070016168c0ef8009000e08b400585a31c5602bc02982071ff616fc1ef87290e4e15a408c82bc80a72964518826d27ee298a026c0070d5a08b40048323001a003e2e8921d026e0242004c00b00721882003c071009a003c003805d00120264a8c86210176014a04cc00f000e026409e862101c50266026800f000e02fc04c404d800e03e402b8197064205f4007805d064e0f6c1c294b50ae201340a0803281f35224007800702fa0c84503805d15760024310952502a9038e05d8aa6817f017401c807708722aec34e82568133003c14b8a06812b1754117919708ba02468ca85b909560cbc12f845b0b6603e42898098801f003c038c0070a420172007c00700ba52b404a8071000e003c2e0805d037a2a440a08a8d0a0e0242038c071001e001c02e951901c6025600580071cd601c6003805d012a13f40078071000e0174a568a8a80e3025409e8070812b003c003805d012a02fc08084390d3a1a9c6694101800e0174007809501c752b450040bf87c6170403b8a111402047c50640ab807202ba04ac03900e3002c0048620801f001c4b7800f027a001c02e8321001200cc27e803f8b824bd44278978801f003c00382730642065c05f400f800e05f41908a0d001200cc3108769028222f4ab34009838e001e01f85c10012003c01c8247000e148417f400780ee09cc2908b690aee0f7c0558006807f00240078039048e00e454c85c104aa4bd44bc8aa310e6159c42381008013003c004803f0a42025201fc039012e2b040d380948013003c004803f0b860b6201fc5c30072091c03b8097295a2b3403883ad0cad00260078039048e002461a85c300ee00fc290826b164d00fe03b827302e23fac3428521224e15dc0034009812e002401c8247051e2a1a004c03907c600fc03b803904e605c434287291ff634740048ade807f069c548400f807e003c04a80e30a422a5a071c00f012a02be00581bd0c41003ea44800e80db170416c8a02801f003c12380af007e08fc2e0826701a6038c31080332a9601b409f40e38e86038a133ca03145a1954518423f801e091c057803f15ee2a0463e8af2827f0d445a740e3953a23645b440d380ae2a842a78a98801f02bc01f800b0c4206ec06980e30d7e003a047c08f099a2bd2007c5bf027e1d0c9c68071104e33fc007413f811e2bdc182956481c716fc9c68825104e20bc44087d119fe3964007932716ee04fc57a400f85de2bdc0078b7281a718842df8a17271a06f40388827145a33fc1f68423145d02be01f822d047e038c06982670b720b7c019803f034202bc080869885ef2a640d0810112f10b7e01f823f01c6034c12382de85df06f45b4426780ae0c22069c62101a63fac55085051236) (ReplayFast.packedGroup 6 0x25e003809725ee0264605811d1751026600392f7012e02640148b47168a2bfc2e2811d06c64bd41d782651666094c4394029a5ea00a443e4099800e15fc2108bc4812f4bdc25a85bb012e08bc2ea8c05025231ec21081d1037e07144fb8107079203142d9851909ed025e97b84b501624c1c300925f0822049c42f80970d22017204bc00716522dc460382890e7a1e44674866a80bb001ca568b40807b001c606803d16e1015e003802d00162922016c057001200cc2c2800b005a00fa02bc057001200cc2c2802c80af002401985850022002c036805d0f923fec04b400d800e298400686db10e607a402b4097800e025a02ec00707be102c8028ba9173a0df419e805d1765025e97a8ba88123001c6e08ba8811f02a4064808f050611ec7eb408f890e3f4a042c025000e446a040c00729dd01fe0a2814902a23a0203ec007184e29e41828be880ef416403f906280174b0c005401987e2024c0a782d48017002c004803300320d5441b858512e201dc38394c080ef002401981c3111a088c149803100f61ab44604019801200cc0058837003101a60038a6114e629ac1bf808e803325c46c881c3114a00c2005c019001500b62e5864a80170024019800b0df210041aa883707e21614116802d00d20204a7c4069aa124294042402d875e20dc00480330562070c00586f90b0a087c111809f0059002e00480330b0a0fc411688310016542403e806909ae0904852859d122e073c105840100ed002e0048033106e16141f882b1038650249b18917048a1174005408f800e29849868a6a810b440c477831a81031c1c35d407787ae499c38c406b800e298452a8a73122a28e2034c1cd01025022033c007022a266c3f88bec80af001c5308ce714d500b61f8822d0322062c00585af0635003600392f514c1002e0c8818b01950026005905b00120034995921105f242bc01683a70016039c0c983ef284a44d40a5402d874e0c4c9d14009801a4cac96f80e5001100369928007001a002c82d8b71005a00f69fb8bf8805b001c0bc8b7129862ea2006c00b13c6001c0068057001600f4033802d16ae001c0058057001a00f40168068807b00f4035905b00db001c5ab406b800e01a61f185c7021e2eca01ec00707c6168c01e8b7b0db6014a01ec00711a20a6c2e383e3021e307c4e38971006205a42e382290a1e1b6c97a887310f23fdc440803d0f862024128872f0a52129c25281b70dd21b940b6405da5ea53d44394057800e015c5dd400d801a002a02bc00700ae06cc60a405780e2002a00fd4bd053203ec12d400d87361a0414c80370a6d002e9928007001600341448a55001f001c084400da586003c006801f074e083401f818d07be00e4029d2150e4d00fe0038bba804b001c524401f800e0034005801917510036003800f00160034084800714724fdc535400f8cda50ac003800b001a0fbc0c985930da204240038a3914e60f7c480400d800e29845b886091801002e005800d0b6e1262006c007001a003c0d98bda801b0034007801f004a0c1408b8039800e2eca012c007003e0f8c005942b14d60c2c1bf86ed076a18c200fc00700161d6c00c8bba801f50ac005400d8032002e9888007003e003451c800716ca0c14a7d8dc116f60df45ab80070a1e0fc432c8feb001e002c0a7809304820b6c0bd868523f615ac2b38b89016e09ea00fd311000e003400f85c7045200944cd850f0db6339c97a8bdb10e621e45ce83af1fee22043e1803d1012037c7268251265e35fc2948e3d022204340da86770dd21b940b68bec804b0034304801fa64a001c97a8873110233fc5358a490736171c114850f25ea21cc3e184a3110235fc7fb83f1106e002c00780cb029e042c120824d02f614ec8fd400f87e2062c0e0800f048100369889489000e2e0c5398bbb000e2f8c08a85c704520fc47f5883718560ebc00687872112093c60a81a50016007c26b824102f6062c049889f05aa0f4c342868f20ee08ac2b58377184e0aac208401f801e062c0a7400b813e002a007c3f1048a086c2cc809f0ec2053a006c0070db6143c4038ffb0f5600343b1817b097a1b2c2f78528801b1b6c4038ffb0f5614bc25e876280170a7ca674009874e09e436a92bd0d8d001e003905b001601ac0048025000e0fb4006903d104e4e32006c01f00160094035800d0072003c0dd808f0011007e005802500d6001c994800d001e00241f693f7040e3fec81e88571655003e00580252516001a005c00b06be001a005c00f0b820b640058007007e025c01c8053003d00fe003800b00ee014c01c800f012e06645b78acd03e22ffa00fc5e51599003e029800d000e002c03b809703322c9a005c0690b820b64007800b00a62aa2007c01f0c4200fc2b4800e803f002c0298069003e0174554805700da014c5d0405d80d2002c02e401f80d2002c310801f010a4e843ca80530132001a042c62100d2002c02993a1158d007e310806907ca002c0298007003e29640f681fd29ae295a036c795030e2d2a034c053001a2c0c01fc00d00a6002c543800705c218842b881ed27721a74099400b800e002c7158069000e002c01f8deb07ca00242df800b00a6001c0368795044a021444288890ef6202c33c823c810b33fc66994d716cd01b63c9800900a6001c170827516d100fe004803f104a)))) (q (q (ReplayFast.packedGroup 6 0xeec378855b02bb1c3c36740e98d2603a406d4021815e0fe40758011040e04fc0a280a902ba0b24010851503920674321420781d604240388011026604f40a0816f040d02be03880eb0022416c9b98221021204cc0dd812301de0e0c057422180224dcc110811d04460582110c0eb04421954034422198fa044210fc15d212d07261f4836b044209f4162415d83a624ea077c289060a048a06cc14b060a03ba038c07102ba01c4a8c80d9025232b407580110392087c08e8223905a047a10fc65510ba06f20e4c10903761cfc099415d8252301416e816280e34dcc0f4801101f201c4075c1c902ba03aa10ec68d01cd03ae00881ed039203aca8c8129195a029605287c90ef6345402941c98712003c0e283df002203e421a81e91ace1f247fd87290d0a0e0c67186d1186600920a1c43d066504d6313835c80d3048ca5681108023161488e936f075e07242c28223043e012c09783650a2a0adc27883c7026a0044a8e88f526da0a9c9b993991a5201a4088810101ce04240de830506fe0f6c1578d4b1e8e3dc43e382ed252901a69b783af0392161410f83c702f64dcc9cc8d2900d2037c0fe894c80d34dbc1d781c90b0a087c1e3951d02f64dcc6948069075e07242c2821f02f6050c1ee821282874dbc1d781c90b0a087c1e380111a52050c01f42139b6640120a1c5850392050c0e4858511ea4dbc09a936d054e0f141dc85d30416087410994d1084e0d743788d90843b4dbc2e98585039223d410583cb047e13c41e5936f02824db41e485850392174c359855f00ba1664047821d046d08fe9b683c926de174c2c281c911ea082ca0482b729d21c0c2cc835d046e087432041d987c61b6c0c286fe81b3071401f82470d4a04a42e9823f08ba076400990d1053a0364101423f825208fa123c12926ae00fc11fc5d3097209620aec0e1025231ec60283c503a607640f0939f02b908f67948ea703ea3f2a119c3ed06261b741a34229844a11b475e422582b2057c241846b1d6d057e243848507d505663968fd9091211cc7ed41179f923f3c2618ed4822b1c6c0d640f787da10ca06ad54f126902e61c7830f0f8e057c3e440b781aa02e402980b7223a159c2be802f16a902de029831d03d606740c0911f0e6a51d43bc877d1fee203c3bb880901ee045c08a8f070afa08940ac85c7035e143c05b854282b30c742f9839917720e140ac422599062efa08bc1eb175a15e4783857d03c627fc5d840d58172035408ac567223903de36d830b0702527a06ac05301aa02e42be85870caa4ad42e780f70e6a154c52040f7976a01bc0b78bb68173014c05c85f3007e195402940d580a6060418e81eb033a3c1a05cc7370caa00fa029c053223a045a029c1170172045c2be80530c462c3205cc5891505014e08b8735044a2c1c08b83df017203dc582842900a6221c3a5817f022a2a0a05cc11701aa2bbc58192ad086a02e2112cb0301aa2bbc08b813b8e721e5a06ac1170e6a045c06a931d1505045608b85890da21b6c58183a70e3903560f581170e6a035454140f78aba2c3206ac1170be2159c06a8b0d035e320c3c38789100e1d2c2e385cd28f6143c20d82eb0a861b8c5818449074a1aec874919b0d35035640181168173045c5868a830ada1cd4287911f00de2c24585842f017204ec582838f04b902e63118b02801702e407c800b004902e60f4807190ba04da00bd327044a052c9b9816d002e044406a89490ef23fdc9a68c9b0876037a00bd32726e6003c091816d044a052c09e83f100e2037c9a681150f0e3fec05c80f7002e090475f80590ec6131c77140b9a6e605b406f8115001e22ec1f885d10df2058409e822901ca0a1c2b2922708ba052405c91030c1508a6091814b0482441c20f8763244e3afc26390931dc5089699382251fd60442112d327001e52b4091401f803e1bcc1cb422187d24042106c169001e070ea568178828f18dc35d40a5807e359c01c4029a586029497d81470051029605883af27de03840e180a501da059a105c35511e609a202ec05d019505660f582351dfd011e2e381af02b1001e0038046840f001c2724201800e476a0fec0070b2107c60038aa483db001c55a41e9800e29aa0efc00714a907460038b9c839f001c5b241c7800e2b0a0e2c00714e507060038a7c837f001c5ed41bd800e2cca0ddc00717f106de0038c1e836b001c60d41ad800e30520d3c007178d06860038c30832f001c5c74195800e2d1a0c8c007185906360038b888317001c57f4187800e2e320bec00716f505e60038b7082db001c5c14169800e28e20b0c00715c1052e0038c2a8293001c6134145800e2ea209fc007181504de0038a608267001c567412d800e3032091c0071801047e0038ad8823b001c5494119800e2b9a08bc007161d04460038b3a821f001c5a0410d800e2d12084c007165104060038a2681f7001c28540f9800e2852077c00717d9039e0038b1c81c7001c5f740df800e2f8a069c00714f1032e0038c068193001c5f440c5800e2f0205fc68509c502f634a94d481771cd42a940b78a5611a410040b38e3e1c8402f40af87ba462ca0d40ab800e29cc535837f14c102a634b949c814701ec22f409f827a002c00483a30daa064c0198311265620dc072814f0386027c10d409989d21532014c007012e2cec00380291801) (q (ReplayFast.packedGroup 6 0x6d440187350a5a44a205fc1b5100630640da873925ee4acc5698bf3017e1aea055c0ab181e06d406b92bb1659035e5d680d717ae06d40558c0f14ca03645ba934d07261e1c60b877b0d2e22444a440d989ba06d206bcbad015652c460740ab94ca06d439a83df01ae305c5d680d9012702ac04940d9836a37ac3348bd70c8e2cb206bc1b50b9a1cd42f4858915a6024c22886af165a2f5c0c1821281574bdc0da409396ea2b4c0da80ab0126474c31a928c812706d40498635265d024e0da85cb0afa2214444877b0f1621ec0f78d11012502ae5ba85c915a606d41ef80ab1396102c1d8946118321f1c371857d1fee326c085869d0bf102ae5ba85c90475024e3258b2c80d7185c8d8402798fa071c1cd81cf08060c74a5692f50db6039c439887900ae3fdc40480b1089e038c2878e2f034a186410d8567262d002e00580048023520c084400d87c23202002c005004a01ac7358101000a0094008806b038a0f740f4800d06fa02ac32c8279257a009c04981db0d0a1ca40578872801b040400881e9001a206409b400d82020014012801100d607a40e2800d110a3fec9ea83cf192d02be440800c80d70094002949b020203e400881e90e7e0712008c005285600440e28025000a040407c8655026e08243688183254100469938024801b33fc0084005800a4b0c0574005838a05a42e4800d038202bc080806b03be00941df8005074e09b41f6871703d20d84442878719c100160e2802503be0f742e4822701b21a3485c8c4f129a035c3e3816b000901ae0808169004a0b840e283dd1a3a11fc64b958f0d0a03349e0806a816f09e4119400d815e04040b480b703be4b0c00682f1004900360e2800d03bd0366a6180aa816f52240b482e107ca071468e847f0e521c9c68886850da205ec03583a705f6076c01240af82d2040407c83e52912071432a80dd026e07a41c780b920fe10dc0ef80850e2e19aa04ac3df007d0246048812307ba0422048c3db07c20442008c0110065022e0b681232a3e0442040c015006501f605a82f280f302dc0a24017802e071402ac00f00d1005e00b81c5005a0154004819120ea064c43281cd029e00fa00bc1c502c201e4007801d002e00fa03cc1610322188c007812280e30564112815f04523ad202fc0a724e9015609e932b0059012e63e8b34802b416c00a402187060e140dd401d824621740d6401580220504010896f00e203ac2e9801d000e012c02a80e90102017c2788259002205040758071004225bc00e800701d202041f880150e8d017e01083f10b3200542e987470d4a0adc2b287090df2080ca6892050bf5015602586a9002200740038141002a00844b78071027a03ac2e9822f01d202041f8805f04921104474805500fa01e42d9851305c609a43a240798d4a16a427382b70aca1a44384820327fe01e4a68407d804200541f8824911d2174c03e85a909ce0adc380856480fb0154010801507e20924072805f0ba6097c13b803108ba13da02ac021002a0fc412483c90b5e01f2025c14100aa000c025407d802a00842e9805f11d208c4164405581d601c4010896f003a0044003814101d2022c2cd85d300aa024409f80ef07be10bc2bc850320fe01f43e681570fd6042c989848c81230074010807112de015404880d902a90246008801d000e0084075807112de05040748055070a061421785790db61dd202ac0eb004225bc0088007028203a4091814b030a10bc2bc820e80970054010804b012201541214081828a00fc09e8085070a06140404055803a08bc2e985b30966025402a8011028201c409e94e500420054454800712de03ac7ff917102dd025600a802100e204f408181e104920eec1dc93390591024600a867d004101f63b287cd0819012e0758071004225bc28985a90ba608bc8fa8ca508b615542a4855700961ada02fc3f12701012e09e820b29fa021401f871906fa024200ec0210b7212ac0a085d3045e000c04a825f0b661a94354851301b6017c0a18294802b02bc1be814100960ff41ff83c9002203ac00a817b004225bc038813d0272001c03e801d010a020200ec04b07fa00840758011015e0ffc00e905908b601c409e8015028245a41e283c3026a06a428986f1033e057431741398ba612ac2dc8217111d020601f8081080e1f2c3bb8c74815f012c1ff83fd003a41640088071027a03ac00a81410ea902661c18038803b004403880eb0282012c1fe83ff077200842e980af12de096404c881d0039026609e801522d205ec0039093013102be1fe83ff077253640bd896f027a074c0f088b32102207404c800680970504025802112de03ac008804d81d20462025c04d015e0164025808e809b160400185d31ffe16040578059009605ec010896f00e203ac00885d3027201342dc800726e6425c2a880998d2201f609e80cb029201f40da83db0db6184a026c581015e0164025802112de03ac00885d3045e026484b854b009a001c0b7c69101d1043608c80cb070a0522074c0cb18fa0522057c01101d6536426c4021a6e60044057800700e200840de81b702de05040da40218022008405780070db60c2c1c0949f021a07640a0810e815f03a405783f90ba61a5ca4e821e81d303a488280ae81d302bc075939b07f2174c07490590756063a074c0e90a26465435884170832) (ReplayFast.packedGroup 6 0x16c016809100fe043c08481bb0eae0ebc953806a821f04f402d80e3020a1d5c67386e319d5038e2ca81bc810b04f402d8069805a01a2000c58b2586162400040739f2600ec7bc404385720aec017c85f00e500060178001075e533c2c285fb0cb2217c22280e31d1e3a5c06d8e90805f015409e805b005a00040428145075e533c2c2885f053200cc071803900863a32000c13d0b12161402a80330012000402d82190422159c017811b0c4a0462017c13d00b603bc087802f0221043e182810e823704f402a80330012016c098949102330464021803c823304140de404386fe022a000c21900020de47b48f6f01ca3daa000c13d0066084410c8f17000214fc0218547013f3dbc7b380f91ed5010e2c4813d00b60864108821500aa07ac7818f1b1ed2161401980431eee027c7c74043a27249447c58f3b0652010c0bc81b92505027e10a870b1e06149c7c54055a5ee4b0c08c813d20b60214182809f00a9046682d813d010a003c077809f021f52b4073410d821206ac0de4105a95a06ea075c44501b1038e04482bb24a203ac7be80e31f1103ae075803b1eed040e15680468203196c76f40ed910a204439881750a8503a60d880ed040903660748f891f3603647be40e9820603a40808f7682073e1c06d8f7a8077120401d410188fa00ea07ec47b007503e623c803a81db15cc01d40eb88ea00ea074c47100750396236803a81c711a401d40db88ce00ea06cc46500750356231803a81a7121c01d40cb87c20ba2064c4792385031693180d4818302d415c408781da0532016c13d0059020e1f1811a80ff08340c5405782f207c432a818a8043008402b401d803a0582013c027051101ce928801880c715e401d405b801e0012028c06300a218fc2b1805b02ca001202dc63f00b649442e690f7091e17aa031c33b1cda4944327925100a2497c03184ef091e17ac00240638b6a1354327800480a318fc2b190d700a204f402d8cf70cc6021c31f807300c60304018807f09aa020c88b91710a2e13c425b408380b60144031807f09aa021c06080fd06e234b203fc13d000e43fc04f90ec80c718fc2b18e8a80a3494424782a90c7e158c06280630106014403f8f548107018c928848f055218fc2b1823d019205447db81f51e49014602881e680c70314928848f0c7e158c06580831d16018c02881ff03f23c4a065c63f0ac63a2c928848f00c605440ff8f5c80c7018c062c63f0ac6435a031d251091e0aa431f856303ce018c06240c9855218fc2b18e8c818b014474240bf814e026c0184083810607fc324408f811e128401d40bb898a4e5a057cf6f1ed23b844418f6a81073ae40fb8e868023020c00781450022526c0bc40118106003c11a81eb015e0a240088144815f1724007823521561e1c3bd809381563442041c00f010605e400780670245020e0078145010637ac0774083801e50f409140718d26036c05994ea80df0584346811c80af047c1bf8132808f127c038803a804b045c76884c11da5006624d86910075002e217803a800b00940058005008e08b413681df071e015c0e2830f00320ff40b48d1d11bd00660058047061e0e3c9c3800525be08b41f7938f0456420c9228083003201cc1eb82c3059e0e7200cc3ef27ba006202bc00b251e011ea4480250016001402b886b008d015e0e281e901f2359c0058005038a0f7c3e48ffb069a1c9a005c137001600140e2805718fa03e2005c0050cda002a025c3ef067d011e0028009064500ee0259489029202fc2b394890096031461285c5008e2df4057803b017629b40a480c915b601bc61189bf1a2a1de43be8303101e20240bf940f05d6024c3688bfb1d8e082408240c9a912012c2c48148808f52240258046817f17c4a4480be8177522402580bb16fa011e0628047184902eea44804b0292173c05d80c5809652244018148808f02bc01d804b2912052497b804715b502fe0258735029102be988804b2912052202ec38b0c39013605787c68097012c401804c8097013439a86bb119e1a1434e84ff009a1cd40258b8700de19a4617836f0076248c7cc404b809a233c34e87350d761a142e2804a809b02fc20180d3001e0174016804c80bb02fc069800f00b902fe05f8029018902fe05f8015017e0f7c0d085c501960ec437680c8819702fc08c83830193546c04940bf82320f7c0c680dd012602fc0d087dd1396032c1be80c5066a187401d40bf831a17241ef815307be04640c680dd0126100c1be810d061e502c39280c91a3a11fca0c93d529da00ec368868507de0d1c1f986b6815702ac08e8189026502ae0c281830211019e033800f18fa1ab41ef80dd05fa06ea033c24b01560f6c03383050b921db401381be80cf02ac1c283db027a13d449387c700663fdc44085d11936113403340ab801e1824144403b80762cd408780d915f202fc08780d915f202ac59f80e3151a4ab40d9809281c702ac3118b3e81b302ac59f80d927ee024a06cc03b166a043c39c83950076106459a40d7a4a2503205fc13b164502ae401810e807700ec59f85c5021e1cd446786bb0d3a1a14025c79d0e6100ee087857d017e024c37c937315f2172c0558a8d08061cd401d804b0b322c8c692838f10e6098a05fc10f07be02ac546927d0f8e220467f8803167d02ae97b810e812702fc60780930156))) (q (ReplayFast.packedGroup 6 0x38842238018809b0004002801720b60df405a864f018218e40b2927b0ce20062016c01707ca08d4037868d015100a601483a5000500a60018001000a005c82d83cd00524164023809b016a418c30280ea8053000400280031fe2005c15982b904f202c40148015005a02640f6402d802e06b40c8931502c100a600a8003056609e40d38001000a000c7f88017056609e404a82b90162022406080390b8a1bb467f83b1110e05843bb80e880070054000800500fa000c00080052912005c014802d00b60084026830680b700b400080050162010a026cf6f1ed6034c07c80e51d1a3d9c7b480a702b6196c2ea915d088500b61d7837d0052000400280172912416c0948c7b180a1aa4046852d018e058c1dc91111a260334122802c8053000c0008005002e00a41d78129180a175476f81e50082448c22140298002001482d80170f8a000c02f828d291200a40948c0500423b7c05740038002001400b905b0c0a000c3e2863f0252301430d804c80070004002807d075e1814000800500061c440a38c05009b3b7c02040038002001400b8605045e000c026863f0c6e04a463d8c050baa14b4046886d02c60ee465491111cca05dc2688245020d013606c80a3011d00f603c81ec8003522409e8000803f07ac00f8385002e05e2019c6db0ec6020c43c82710f624c1c1988185000d00b610e80de8037048c0c08874802f017409e8391000100260be873f03e10006004805b0002005c099801b03764c54040401b80b6005c09183df0012001400d80ef1312103434287c71102005401985c50a39005e00b800118fa52b4003800f1fd607b2000c02d000a000402d8009007a048c0dd804d20fd00b602d8005005a00f40558122807b016c002802d001e024400094750ef61f24206805b00d20012004c05b000a0024019803d001e022c0918085026600042c292e51a0a14947ae403d802e00140168066801300f400480b9000a019e05d817900ce04ca05dc0bb18fa07c205dc00500ce001c7f580c28173048c0b6816119061e1c40382ea807b005c01e808b015700440a2408ba95a003a01ec00f0a66022c01e81ab0209022e02d808b035902a60d686110321028605a82ba812f3a3c07c8e9680e73c1478480d31d0500ee01d807301fa03e4754403b9f863a9c01d8fcc80e73a940698fc680d703f47be4025822e02ec012405380e63a4a025c36f03d61cd4055404180d601047be80d51f11010607c80e51eed002e005814a80270fbc187838f2816012c009834721ce18b402982ab012e117405087d28027502c36f823926ae0b9c090801306da0102009d40b0dbe08e41738121071e0c3c009845d019d004e37c80a903ba049400940a9871e0c3c067404b8df2174422992270b0207740ea89410ab6103c09085990095028620782810df60b2c976409787de0c3c06b834721ce18b402982ab0031014e37c9167235e0774143840f25d9012602d834f034d00c60078011012e00c41ee806d034e074423f8d1d1a2225248d8872902f60334368868500b60e2c3ae834b05f60ee402480a103da06bc02940a183ae028439d403180b6003c04b801100621de43e388731a22252485c91b102f603341be86d100820bec1a58049a5da02fc13f85f6806301b42e8805b1fee220464d932f02161a7490e804909f500460088030812f546c02d405daa360012008c05d2a36003c002942b000e1954008405d8baa21a409783fd212e02a41b340318062017405c8097000a00a407a91a3004e003c1ee847f0125025e02e80b90d2e036c182809681b7003c1ee840d0f8e1f243bd8477129102e60e1800e806300c402e8097a992009a02ec05d001d00c60078031030e191c002802900ba015a018c00f0c1200141ee80310052001c23f8d1d1a221ca40f7868500a74b3c9464031806218240024031801e0f7420586c90d1a00a40038655006202e409f4031898a0e647b5400fa912044400783df00a600a408e8031037a0e0c20580970f8e00544408cff0329025e029800f00520474018818b291204440de83df01b900c6029800f00520474a44811107be036c0c5803107720f141fd80e7012e347439387290da21a140cd82d704fa1bba018c00f00a600a4a4480db011a038404380310316047408883df01c6025e0078053032a025c64181090f0e201c07b40e3862a0a1c071837d186d038e2e4840b07621f1c3718ff71be60dec64d82ad099d036ea8d800fa912001400780e301b6062c08480910222014c6f580e71b724012071d489000a003c0488109022204340ca801501c6062a06dc5c929120014007809100a6044462194c301cd025e18e94890222065404b87dd0239032e300930700a3011c028808e81870014036806703d90086010801f02c10216008810880ff18540b9938e80d73e147bc80db1f2501568338cd12176059a00fc021035a0e04091400d8c2a030c8674001a58604f402d801f01de0034000802d03120442006c001027a016c016801f01de0c140c480e68003007c09e805b01de00b4000805500d60c14073807f037e07f4185800d01961b4413883af0c7901fe02a801f027a016c0358305004d01ae09e805b005a05b408880df284e344200fc06b00fe015409e805b005a024400f814500a601b4a5180fe80ff01ac00f803e80d7000402a8085027a) (q (ReplayFast.packedGroup 6 0x12000c009002e010c001807b000e01d40004003801a001c0018009002e003c00593fe801f001c007800320cd001e0018009002e0034003802110be006c0118015002200948d080a30e2a183c30286e10052027c0f780271e0100a61a182b2804f3e9407c8f98804b00ec0f980971d25005600a80048037002401080170202006a011c0230012005479980f91e6d008e0018f188043000c00cc0090081000e00a8003002a00340048023009e016400c8020804700540048019088100860039573009601ca00fc05301a601aa00ed1770d71004e00a8012800321bc000401b919e000200cd47b0001005e2be8000802b1cd400040138be20002008c5e70001003e2da8000801b1624000400b801601ec006400b800234d40059069001a056c8bb8d6e801b00042da906702b621ba005c0010b6a151c437815b00a900262c38000800b44a40004003a6360006000800500121ee4000800500120e64008868500260a8400190f3031e005c0328873192e07ec007400380120e6400986f705420ddc0008005006e0acc005800d00221a1400192a305a60b440138019062e015a009c00b00020014006800907320044342800300261a5c1348007016e009c00a80199a3a53b200ac0030029004e0008005001a07b4009800b07be391400840138032002c000800500221a140f78875001e0e140048145002e06bc00980488033002c0088685002e21ec7208786802f000c03640098016100c004400ba9120024008868500020014006800b001e005ca44801b02c1005e187839900221a14001801707720f641f3816d0d061ca200bc00b001e000400280110d0a00348218161030621d2005c001000a19b4005800302da00342e48335012a05840088685002606440158729035e143c4398ffb01da3fdc2fa400b80020014006866d02c2004434281230016138c0c8400b800200143368123001a05840088685000605b42e486f900020f8c0028045030a4bd469388730d3a3fdc28d8063041e10b400584ab1bc5004600186bb0d6e1cdc34e801702da4cbc4428ffb00224bd409140118002001400686bb0e6e002400880170d6e1a74001816d265e22143bd801302c234540074017800200140068003002e07c400886bb0e6e00241cc86b70d5a00640098171003e061c03680f1010e193c220802480331cdc00480030062015a00bc001000a1aec00687370012004437c83990d6e1a7499788850ef64a340d29349002e003c0188092802f000400286b7001a1aec39b869d0012004437c8399265e4a340d288851ff64f54368819b05c6222c3e8907f2692000c0098171004e001c209814501e202f2008c001000a1aec00687370d6e1a7400b800900061ab400881970b8a000400286bb001a1cdc35b869d000607c41ef800928c2007c036833500610046997888911161e2c3e880190062004401e4019800200140b8800719062774024812c802f000c0b68161032206bc946401598fa05e2006c0b1001a1614065400d816200a2004c001000a005c00680f10012205433382ab1881002600080050012005c0068023002a3fac0038335004203c405e83f1045a000c2008019005a0074120803500fe080a016c001000a03c405e80e10e161c14388803b017e0c646a1858d05c60d7422d90f8803302d400c808f0e2218e2011c0f11fd6031492f8022803b0fc4000800501e2000c04780b51a8609040e58034801b005c11680010012001400a8003005e001c00e83a507de00b420080330d6e1aa43c287c505c6497c006953101a2502c01ac003000208040f180630b1a3cc479a8ec301923caa019c001000a0f3435890f329b602cc03b869b01820ae4258867f01363a8c090870c805b0004002812b0d5a0184056401d802a00bc0038003003a00b401f8038805f005c0008009000a05c42dc80f30d26419c0fd8d2d004600cc01780f30b72419c38890bb057500ce0cc8126805f34b40008005005e029c971402f856a41640234023816a02849ca8c410e2241640814017802a005c05281ec802f003c00a8023019a312c34291a70d6e1aa400b80210d1a0072011c015000200140118087001e02f48d181630c9e110c020905906764a8c34280210d920072004c001000a00bc011802f002a00240d681610d761ae414886850d3a011401985b9006a04540c84035895617440384033800605b42e48161001e00d4089812303460642004c001005e12d400a8003001208040f186bb0d263ccc79b80fb100221148ee80d301ca03e47448f2f0ac63cb2004c039012a00540f68001000a005400180dd0012003c42e835302f100be0178039006600bc00a8007000601b401fc09501b900ce01f802f802a0004002802f035a469435d82910d0a005c010812307c60c2c019401d802a0072017c3df002a001c8d286bb0d720a44342869d002e349c001802d82fa21740bc4017874a23ea00ac0150002001400b8029a99e4c1c028858b005d005e00080b10009005600080050b0a0cdc00a8199013a0b9200ac001000a161419b85d1002a005c03b905924f64344151401780021804002401584de161435680b12ae2023a001c001000a00a400182f304223012001c003005200542c640038002001400192b30052005c2c0858b009a016c007802d0252346202dd05b03f60e941e680b50c72) (ReplayFast.packedGroup 1 0x13002e002400180010e22001c002807b0039001e00c800380021c4435d800909a6000a002c053003e025a001c0010e22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39348 : (runProg 6 (evenMask 217) (s39348,get4 s39348 0) p39348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h22 h31 h42 h46 h56 h62 h63 h64 h80 h84 h88 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s39348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z587 u16 16),Z4733,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1604 u127 127),Z5603,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2502 49),(R Z6512 u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z924 84),Z4904,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1834,Z6068,Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z6737,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z295,Z4104,Z295,Z295⟩,⟨(R Z1198 u88 88),(R Z5088 u22 22),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,(R Z6212 u116 116),Z2041,Z2041⟩,⟨(R u124 Z3081 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z471,(R Z4351 u22 22),Z471,Z471⟩,⟨Z1416,Z5262,Z1416,Z1416⟩,⟨(R u124 Z2276 124),Z6352,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3456,(R (R Z7451 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z615,Z4757,Z615,Z615⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5693,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6554,Z2522,Z2522⟩⟩,⟨⟨Z176,Z3994,Z176,Z176⟩,⟨(R u84 Z971 84),Z4928,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6108,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z2805 63),(R Z6820 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z330 103),Z4148,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1311,Z5116,Z1311,Z1311⟩,⟨(R u42 Z2150 42),Z6258,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z510 u106 106),Z4404,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u124 Z1452 124),(R Z5432 u22 22),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),Z6390,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3519,(R (R (R Z7476 u16 16) u80 80) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z718 u80 80),(R Z4802 u22 22),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1760 u106 106),Z5974,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2574 u116 116),Z6586,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z4973,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R Z6140 u104 104),Z1936,Z1936⟩,⟨(R u49 Z2908 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z356,Z4208,Z356,Z356⟩,⟨Z1351,Z5152,Z1351,Z1351⟩,⟨Z2210,(R (R Z6296 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3321,(R (R Z7409 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z541,Z4475,Z541,Z541⟩,⟨(R u93 Z1488 93),(R Z5468 u22 22),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6430,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3589,(R (R Z7684 u64 64) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3850,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4833,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,Z6022,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z6630 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z4073,Z276,Z276⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z6178,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7071 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4319 u22 22),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1382 u31 31),Z5226,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2239,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2239,Z2239⟩,⟨Z3385,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z560,Z4535,Z560,Z560⟩,⟨(R u29 Z1506 29),Z5536,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6470 u88 88) u116 116),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3645,(R (R Z7802 u64 64) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z593,Z4738,Z593,Z593⟩,⟨(R (R Z1628 u31 31) u64 64),Z5619,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u113 Z2509 113),Z6528,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z928,Z4909,Z928,Z928⟩,⟨Z1838,Z6076,Z1838,Z1838⟩,⟨(R u62 Z2751 62),(R Z6778 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z299,(R Z4130 u22 22),Z299,Z299⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),(R Z5092 u22 22),(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6228,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z3088 124),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u42 Z478 42),Z4372,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1440,Z5272,Z1440,Z1440⟩,⟨(R u124 Z2287 124),Z6362,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3463,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4769 u22 22),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5719,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6562,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z4000,Z180,Z180⟩,⟨(R u84 Z1017 84),(R Z4953 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1894 u39 39),Z6114,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6833 u116 116),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4154,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1323,Z5122,Z1323,Z1323⟩,⟨(R (R u42 Z2157 42) u46 46),Z6266,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7345 u104 104),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z515,Z4428,Z515,Z515⟩,⟨(R u84 Z1456 84),(R Z5438 u22 22),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2322 109),(R Z6402 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3547,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z722,(R Z4808 u22 22),Z722,Z722⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6596,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4981,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1945 u46 46),(R Z6148 u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2933 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z363,Z4214,Z363,Z363⟩,⟨Z1356,(R Z5208 u22 22),Z1356,Z1356⟩,⟨Z2217,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2217,Z2217⟩,⟨Z3331,(R (R Z7413 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z545,Z4495,Z545,Z545⟩,⟨(R u93 Z1492 93),Z5509,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6438,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3615,Z7692,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3855,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4843,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z6038,Z1822,Z1822⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6644,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z283,Z4078,Z283,Z283⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨(R u103 Z2016 103),(R Z6188 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 Z3016 63),(R (R Z7075 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z406,(R Z4325 u22 22),Z406,Z406⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨(R u42 Z2243 42),(R (R (R Z6325 u16 16) u80 80) u116 116),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3403,(R (R Z7435 u16 16) u80 80),Z3403,Z3403⟩⟩,⟨⟨Z564,Z4556,Z564,Z564⟩,⟨(R u93 Z1528 93),Z5546,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),(R Z6478 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z600,Z4742,Z600,Z600⟩,⟨(R (R Z1653 u80 80) u88 88),Z5654,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R Z6538 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3978,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z957 u20 20),Z4915,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1848,Z6084,Z1848,Z1848⟩,⟨Z2770,(R (R Z6784 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z305,Z4135,Z305,Z305⟩,⟨(R u93 Z1286 93),Z5102,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6238,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u124 Z3097 124),(R Z7256 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z496,Z4378,Z496,Z496⟩,⟨(R u84 Z1444 84),(R Z5418 u22 22),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2305 45),Z6374,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3489,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4773,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u42 Z1729 42),Z5774,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2531 49),(R Z6572 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4007,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4957 u22 22),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6122 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2868 120),(R Z6847 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4170,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1330,Z5132,Z1330,Z1330⟩,⟨(R (R u42 Z2162 42) u46 46),Z6276,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7370 u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z522,Z4447,Z522,Z522⟩,⟨(R u29 Z1469 29),(R Z5448 u22 22),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3566,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z4816,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1789,(R Z5998 u104 104),Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R (R Z6606 u104 104) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,(R Z4062 u22 22),Z256,Z256⟩,⟨Z1139,Z4991,Z1139,Z1139⟩,⟨Z1957,Z6158,Z1957,Z1957⟩,⟨Z2946,Z6982,Z2946,Z2946⟩⟩,⟨⟨Z372,Z4229,Z372,Z372⟩,⟨Z1360,(R Z5212 u22 22),Z1360,Z1360⟩,⟨Z2224,(R (R Z6309 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3351,(R (R Z7421 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z550,Z4518,Z550,Z550⟩,⟨(R u93 Z1496 93),Z5515,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6454 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3619,(R Z7733 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z883,Z4853,Z883,Z883⟩,⟨Z1826,Z6048,Z1826,Z1826⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6660 u116 116),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,⟨Z1167,Z5059,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z6196,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3028 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4329 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5242,Z1407,Z1407⟩,⟨Z2249,(R (R Z6334 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3427,(R (R Z7440 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z569,Z4572,Z569,Z569⟩,⟨(R u93 Z1534 93),Z5587,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6488 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z611,(R Z4753 u22 22),Z611,Z611⟩,⟨(R (R Z1657 u80 80) u88 88),Z5666,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R Z6546 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z172,(R Z3990 u22 22),Z172,Z172⟩,⟨(R u84 Z967 84),Z4924,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1866 u104 104),Z6092,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,(R (R Z6790 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z317,Z4143,Z317,Z317⟩,⟨(R u93 Z1299 93),Z5106,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u106 106),(R Z6248 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7297 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z506,Z4386,Z506,Z506⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5422 u22 22),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2314 109),Z6382,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3498,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4779,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1751,Z5962,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R Z6578 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z4012,Z189,Z189⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),Z4967,(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨Z1927,Z6132,Z1927,Z1927⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R Z6856 u104 104),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4196 u22 22),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1347,Z5142,Z1347,Z1347⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨(R u124 Z3309 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z531,Z4469,Z531,Z531⟩,⟨(R u93 Z1484 93),(R Z5458 u22 22),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6422,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3575,(R Z7643 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z772 u80 80),Z4827,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1800,Z6010,Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R Z6614 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4068,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1144 u88 88),Z4997,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1970,(R Z6166 u64 64),Z1970,Z1970⟩,⟨(R u62 Z2964 62),(R (R Z7053 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4313 u22 22),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1370,Z5222,Z1370,Z1370⟩,⟨Z2235,(R (R Z6314 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3359,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z556,Z4530,Z556,Z556⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨Z2440,(R (R Z6462 u88 88) u104 104),Z2440,Z2440⟩,⟨Z3639,(R Z7769 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z920 84),Z4863,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1830,Z6060,Z1830,Z1830⟩,⟨(R u49 Z2694 49),Z6692,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z291,Z4097,Z291,Z291⟩,⟨Z1193,Z5063,Z1193,Z1193⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6204 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u124 Z3035 124),(R Z7120 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z455,(R Z4334 u22 22),Z455,Z455⟩,⟨Z1411,Z5252,Z1411,Z1411⟩,⟨(R u42 Z2257 42),(R (R Z6344 u16 16) u80 80),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3451,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z579,Z4603,Z579,Z579⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),Z6500,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z588 u16 16),Z4734,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1606,Z5608,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6516,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z925 84),(R Z4906 u22 22),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1835,(R Z6070 u104 104),Z1835,Z1835⟩,⟨Z2731,(R (R Z6749 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z296,Z4122,Z296,Z296⟩,⟨(R Z1199 u88 88),(R Z5089 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,Z6216,Z2043,Z2043⟩,⟨(R u124 Z3082 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4352 u22 22),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1419,Z5263,Z1419,Z1419⟩,⟨Z2277,(R Z6354 u88 88),Z2277,Z2277⟩,⟨Z3458,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z616 u80 80),Z4758,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5708,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6556,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3997,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z979,Z4931,Z979,Z979⟩,⟨Z1871,(R (R Z6109 u16 16) u80 80),Z1871,Z1871⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6823 u88 88) u116 116),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z331,Z4150,Z331,Z331⟩,⟨Z1317,Z5117,Z1317,Z1317⟩,⟨(R u42 Z2151 42),Z6260,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),Z4424,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u84 Z1453 84),(R Z5433 u22 22),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2319 109),Z6392,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3525,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z719 u80 80),(R Z4803 u22 22),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1761,Z5976,Z1761,Z1761⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z4031,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z4974,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z6142,Z1937,Z1937⟩,⟨(R u113 Z2921 113),Z6925,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z357,Z4210,Z357,Z357⟩,⟨Z1353,Z5159,Z1353,Z1353⟩,⟨Z2211,(R (R Z6298 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3323,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z542,Z4476,Z542,Z542⟩,⟨(R u93 Z1489 93),(R Z5475 u22 22),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6432,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3591,(R Z7689 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3852,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4838,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,Z6030,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6636,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z4075,Z277,Z277⟩,⟨Z1149,Z5012,Z1149,Z1149⟩,⟨Z1975,Z6180,Z1975,Z1975⟩,⟨Z2999,(R (R Z7072 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4320 u22 22),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R Z1383 u31 31),Z5229,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2240,(R (R Z6321 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3390,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3390,Z3390⟩⟩,⟨⟨Z561,Z4536,Z561,Z561⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5537,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6472 u88 88) u116 116),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z594,Z4739,Z594,Z594⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5620,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2510 113),Z6534,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z929,Z4910,Z929,Z929⟩,⟨Z1839,(R Z6078 u116 116),Z1839,Z1839⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z300,(R Z4131 u22 22),Z300,Z300⟩,⟨(R u29 Z1255 29),(R Z5093 u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z6233 u16 16) u80 80),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u124 Z3090 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z486,Z4373,Z486,Z486⟩,⟨(R u84 Z1441 84),Z5279,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 Z2288 124),Z6364,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3465,(R (R Z7458 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4770,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5720,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4003,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1018 84),(R Z4954 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6116,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2820 120),(R Z6840 u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4155,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1327,Z5127,Z1327,Z1327⟩,⟨(R (R u42 Z2158 42) u46 46),Z6268,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7355,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z517,Z4430,Z517,Z517⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5443 u22 22),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2323 109),(R Z6404 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3555,(R (R Z7484 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z724,Z4813,Z724,Z724⟩,⟨(R Z1786 u39 39),Z5992,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6600 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z4053,Z244,Z244⟩,⟨(R u93 Z1088 93),Z4982,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1946 u46 46),Z6152,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2934 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z365,Z4215,Z365,Z365⟩,⟨Z1357,(R Z5209 u22 22),Z1357,Z1357⟩,⟨Z2219,(R (R Z6305 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3333,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z546,Z4496,Z546,Z546⟩,⟨(R u93 Z1493 93),Z5510,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6440,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3616,(R Z7705 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3857,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4844,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,(R (R Z6042 u16 16) u80 80),Z1823,Z1823⟩,⟨(R (R Z2651 u20 20) u56 56),Z6648,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z284,Z4079,Z284,Z284⟩,⟨Z1158,Z5024,Z1158,Z1158⟩,⟨(R u103 Z2019 103),Z6190,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 Z3017 63),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4326 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,Z5237,Z1403,Z1403⟩,⟨(R u42 Z2244 42),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3422,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z565,Z4567,Z565,Z565⟩,⟨(R u93 Z1529 93),Z5553,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6482 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z605,Z4745,Z605,Z605⟩,⟨(R Z1654 u88 88),Z5657,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),(R Z6540 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3979,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z958 u20 20),Z4916,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1853,Z6086,Z1853,Z1853⟩,⟨(R u120 Z2772 120),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z306,Z4138,Z306,Z306⟩,⟨(R u93 Z1287 93),Z5103,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6240,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7265 u104 104),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z497,Z4381,Z497,Z497⟩,⟨Z1445,(R Z5419 u22 22),Z1445,Z1445⟩,⟨(R u45 Z2306 45),Z6376,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3491,(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z4774,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u42 Z1730 42),Z5954,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2532 49),Z6573,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,Z4008,Z185,Z185⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),(R Z4960 u22 22),(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6124 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R (R Z2887 u104 104) u116 116) 120),(R Z6848 u104 104),(R u120 (R (R Z2887 u104 104) u116 116) 120),(R u120 (R (R Z2887 u104 104) u116 116) 120)⟩⟩,⟨⟨Z343,Z4171,Z343,Z343⟩,⟨Z1335,Z5133,Z1335,Z1335⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7376 u64 64) u104 104),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z524,Z4450,Z524,Z524⟩,⟨(R u29 Z1471 29),(R Z5449 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6416,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3569,(R (R Z7577 u64 64) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z4820,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u103 Z1796 103),(R Z6000 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R (R Z6608 u104 104) u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z260,(R Z4063 u22 22),Z260,Z260⟩,⟨Z1140,Z4992,Z1140,Z1140⟩,⟨Z1967,Z6160,Z1967,Z1967⟩,⟨(R u62 (R u42 Z2952 42) 62),(R Z6984 u104 104),(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨(R Z374 u16 16),Z4231,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1364,(R Z5213 u22 22),Z1364,Z1364⟩,⟨Z2225,(R (R Z6310 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3352,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z551,Z4519,Z551,Z551⟩,⟨(R u93 Z1497 93),Z5516,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z6456 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3620,(R Z7741 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z905 u20 20) u22 22),Z4854,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1827,Z6050,Z1827,Z1827⟩,⟨(R u49 Z2682 49),(R Z6668 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,⟨Z1186,Z5060,Z1186,Z1186⟩,⟨(R u103 Z2023 103),Z6198,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3029 124),(R Z7099 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4330 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5247,Z1408,Z1408⟩,⟨Z2251,(R (R Z6336 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3430,(R (R Z7442 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z573,Z4597,Z573,Z573⟩,⟨(R Z1552 u126 126),Z5588,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6494,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z612 u80 80),Z4754,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5667,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6548 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z3991 u22 22),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z968 84),Z4925,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6094,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2785 u126 126),(R (R Z6791 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z321,Z4144,Z321,Z321⟩,⟨Z1304,Z5109,Z1304,Z1304⟩,⟨(R u42 Z2139 42),Z6252,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7298 u16 16) u80 80),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R Z507 u106 106),Z4401,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u124 Z1449 124),(R Z5425 u22 22),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2315 109),Z6384,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3500,(R (R (R Z7468 u16 16) u80 80) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4799 u22 22),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1754,(R (R Z5969 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R Z6580 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4015,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),Z4968,(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨Z1928,Z6134,Z1928,Z1928⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R (R Z6857 u104 104) u116 116),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z347,Z4198,Z347,Z347⟩,⟨Z1348,Z5143,Z1348,Z1348⟩,⟨Z2199,Z6288,Z2199,Z2199⟩,⟨(R u120 Z3310 120),(R (R Z7402 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z533,Z4470,Z533,Z533⟩,⟨(R u93 Z1485 93),(R Z5459 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6424,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3581,(R (R Z7646 u88 88) u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z773 u80 80),Z4828,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1808 103),Z6014,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),(R Z6616 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4070,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1145 u88 88),Z5002,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),Z6170,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u42 Z2965 42) 62),(R Z7060 u104 104),(R u62 (R u42 Z2965 42) 62),(R u62 (R u42 Z2965 42) 62)⟩⟩,⟨⟨Z380,(R Z4314 u22 22),Z380,Z380⟩,⟨Z1376,Z5223,Z1376,Z1376⟩,⟨Z2236,(R (R Z6316 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3373,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z557,Z4531,Z557,Z557⟩,⟨(R u29 Z1501 29),Z5527,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6464 u88 88) u104 104),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3641,(R (R Z7770 u104 104) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z921 84),Z4870,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1831,Z6062,Z1831,Z1831⟩,⟨(R Z2705 u61 61),Z6696,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z292,Z4099,Z292,Z292⟩,⟨(R Z1195 u88 88),Z5064,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6206,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z3041,(R (R Z7173 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z459,(R Z4336 u22 22),Z459,Z459⟩,⟨Z1412,Z5253,Z1412,Z1412⟩,⟨Z2260,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2260,Z2260⟩,⟨Z3452,(R (R Z7446 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z580,Z4604,Z580,Z580⟩,⟨(R u93 Z1590 93),Z5598,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),(R Z6502 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z590 u16 16),(R Z4736 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1617,Z5611,Z1617,Z1617⟩,⟨(R u113 Z2506 113),Z6520,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z926,Z4907,Z926,Z926⟩,⟨Z1836,(R Z6072 u104 104),Z1836,Z1836⟩,⟨Z2734,(R (R Z6764 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z297,Z4123,Z297,Z297⟩,⟨Z1209,(R Z5090 u22 22),Z1209,Z1209⟩,⟨Z2045,Z6220,Z2045,Z2045⟩,⟨(R u124 Z3084 124),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u42 Z475 42),Z4369,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1425,Z5268,Z1425,Z1425⟩,⟨(R u124 Z2278 124),Z6358,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3460,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z617 u80 80),Z4762,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5711,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6558,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3998,Z178,Z178⟩,⟨Z980,Z4932,Z980,Z980⟩,⟨(R u45 Z1879 45),(R (R Z6110 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6829,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4151,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1321,Z5118,Z1321,Z1321⟩,⟨(R u42 Z2152 42),(R Z6262 u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7332 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4426,Z512,Z512⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5434 u22 22),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2320 109),Z6394,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3545,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z720 u80 80),(R Z4804 u22 22),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1762 u106 106),Z5978,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2576 49),Z6590,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z4979,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z6144,Z1940,Z1940⟩,⟨(R u113 Z2927 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z359,Z4211,Z359,Z359⟩,⟨Z1354,Z5160,Z1354,Z1354⟩,⟨Z2212,(R (R Z6300 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3325,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z543,Z4491,Z543,Z543⟩,⟨(R u93 Z1490 93),(R Z5476 u22 22),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6434,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3613,Z7690,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3853,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4839,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1820,Z6034,Z1820,Z1820⟩,⟨(R Z2626 u116 116),Z6638,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z281,Z4076,Z281,Z281⟩,⟨Z1152,Z5015,Z1152,Z1152⟩,⟨(R Z1976 u104 104),Z6182,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z3011 63),(R (R Z7073 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4321 u22 22),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z5230,Z1394,Z1394⟩,⟨Z2241,(R (R Z6322 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3395,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z562,Z4554,Z562,Z562⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5542,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2467,(R Z6474 u88 88),Z2467,Z2467⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z595,Z4740,Z595,Z595⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5638,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2511 113),Z6536,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3975,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z934,Z4911,Z934,Z934⟩,⟨Z1840,(R Z6080 u116 116),Z1840,Z1840⟩,⟨(R u120 Z2763 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z302,(R Z4132 u22 22),Z302,Z302⟩,⟨Z1278,(R Z5096 u22 22),Z1278,Z1278⟩,⟨Z2083,(R (R Z6234 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z3091 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z488,Z4374,Z488,Z488⟩,⟨Z1442,Z5280,Z1442,Z1442⟩,⟨(R Z2290 u106 106),Z6366,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3467,(R (R Z7459 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4771,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R Z6569 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,Z4005,Z182,Z182⟩,⟨(R u84 Z1023 84),(R Z4955 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 Z1905 109),Z6118,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6841,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z340,Z4165,Z340,Z340⟩,⟨Z1328,Z5128,Z1328,Z1328⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z6270 u116 116),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7361 u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,Z4431,Z518,Z518⟩,⟨(R u124 Z1458 124),(R Z5444 u22 22),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2324 109),Z6410,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3559,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z745 u16 16) u31 31),Z4814,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R Z1787 u39 39),Z5994,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6602 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z4055,Z247,Z247⟩,⟨Z1091,Z4985,Z1091,Z1091⟩,⟨(R Z1948 u46 46),Z6154,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2939 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z366,Z4216,Z366,Z366⟩,⟨Z1358,(R Z5210 u22 22),Z1358,Z1358⟩,⟨Z2220,(R (R Z6306 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3337,(R (R Z7416 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z547,Z4515,Z547,Z547⟩,⟨(R u93 Z1494 93),Z5511,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6442,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3617,(R (R Z7706 u104 104) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4849,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,(R (R Z6044 u16 16) u80 80),Z1824,Z1824⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6654 u116 116),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z285,Z4080,Z285,Z285⟩,⟨Z1161,Z5042,Z1161,Z1161⟩,⟨(R u103 Z2020 103),Z6192,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u63 Z3018 63),(R (R Z7078 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4327 u22 22),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1404,Z5238,Z1404,Z1404⟩,⟨(R u42 Z2246 42),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3424,(R (R Z7437 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z567,Z4568,Z567,Z567⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),(R Z6484 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z606,Z4746,Z606,Z606⟩,⟨(R Z1655 u80 80),Z5658,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z6542,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3980,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z959 u20 20),(R Z4922 u22 22),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1859,Z6088,Z1859,Z1859⟩,⟨(R u120 Z2773 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z308,Z4139,Z308,Z308⟩,⟨(R u93 Z1292 93),Z5104,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6242,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7271 u64 64) u104 104),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z499,Z4382,Z499,Z499⟩,⟨(R u124 Z1446 124),(R Z5420 u22 22),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6378 u116 116),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3495,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z671,Z4775,Z671,Z671⟩,⟨Z1735,Z5956,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6574,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4010,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),(R Z4961 u22 22),(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6849,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4172,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1341,Z5138,Z1341,Z1341⟩,⟨Z2192,Z6280,Z2192,Z2192⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7377 u116 116),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z525,Z4451,Z525,Z525⟩,⟨(R u29 Z1477 29),(R Z5454 u22 22),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z6418 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3570,(R (R Z7635 u88 88) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z767,Z4821,Z767,Z767⟩,⟨(R u103 Z1797 103),Z6004,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),(R Z6610 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z262,(R Z4064 u22 22),Z262,Z262⟩,⟨(R Z1142 u88 88),Z4993,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,Z6162,Z1968,Z1968⟩,⟨(R u62 Z2953 62),Z6987,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4235,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1368,(R Z5216 u22 22),Z1368,Z1368⟩,⟨Z2229,(R (R Z6312 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3353,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z554,Z4520,Z554,Z554⟩,⟨(R u93 Z1498 93),Z5521,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6458 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3633,(R (R Z7742 u104 104) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z4859,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1828,(R Z6054 u88 88),Z1828,Z1828⟩,⟨(R u49 Z2687 49),Z6676,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z289,Z4087,Z289,Z289⟩,⟨Z1190,Z5061,Z1190,Z1190⟩,⟨(R (R u103 Z2024 103) u104 104),Z6200,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 Z3033 124),(R Z7106 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4331 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,Z5248,Z1409,Z1409⟩,⟨(R u42 Z2253 42),(R (R Z6340 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3433,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z574,Z4599,Z574,Z574⟩,⟨(R u93 Z1580 93),Z5589,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6496,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z613 u80 80),Z4755,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5674,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6550,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z174,(R Z3992 u22 22),Z174,Z174⟩,⟨(R u84 Z969 84),Z4926,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1868 u116 116),Z6096,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2787,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z323 u39 39),Z4146,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1307,Z5110,Z1307,Z1307⟩,⟨(R u42 Z2140 42),Z6254,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R Z508 u106 106),Z4402,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u84 Z1450 84),(R Z5426 u22 22),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2316 109),Z6386,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,(R (R Z7472 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z4800 u22 22),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1757,(R (R Z5970 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z6582,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,Z4969,Z1042,Z1042⟩,⟨Z1930,Z6136,Z1930,Z1930⟩,⟨(R u49 Z2895 49),(R Z6863 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z353,Z4203,Z353,Z353⟩,⟨Z1349,Z5148,Z1349,Z1349⟩,⟨Z2205,(R (R Z6293 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3317,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z536,Z4471,Z536,Z536⟩,⟨(R u93 Z1486 93),(R Z5464 u22 22),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z6426 u116 116),Z2382,Z2382⟩,⟨Z3582,(R (R Z7654 u88 88) u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨(R Z774 u80 80),Z4829,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1809 103),Z6018,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),(R Z6620 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z272 u22 22),Z4071,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1146,Z5003,Z1146,Z1146⟩,⟨(R Z1972 u104 104),(R (R Z6173 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z2976 124),(R (R Z7069 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4316 u22 22),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨Z2237,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2237,Z2237⟩,⟨Z3375,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z558,Z4532,Z558,Z558⟩,⟨(R u29 Z1503 29),Z5532,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6466 u88 88),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3642,(R Z7776 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z922 84),Z4871,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1832,Z6064,Z1832,Z1832⟩,⟨(R u113 Z2708 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,Z4101,Z293,Z293⟩,⟨(R Z1196 u88 88),Z5067,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6208,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z3051 u127 127),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z460,(R Z4347 u22 22),Z460,Z460⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨(R u124 Z2274 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3454,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z581,Z4675,Z581,Z581⟩,⟨(R u93 Z1591 93),Z5599,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R Z6504 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z591 u16 16),Z4737,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1627 u16 16) u31 31),Z5612,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2508 113),Z6524,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z927,Z4908,Z927,Z927⟩,⟨Z1837,Z6074,Z1837,Z1837⟩,⟨(R u62 Z2742 62),(R Z6771 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z298,Z4124,Z298,Z298⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),(R Z5091 u22 22),(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z2048,Z6224,Z2048,Z2048⟩,⟨(R u124 Z3085 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u42 Z477 42),Z4370,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5271,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 Z2285 124),Z6360,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3462,(R (R Z7454 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4763,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3999,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z988,(R Z4952 u22 22),Z988,Z988⟩,⟨(R u45 Z1880 45),(R (R Z6112 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2817 120),(R Z6831 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,⟨Z1322,Z5121,Z1322,Z1322⟩,⟨(R u42 Z2156 42),(R Z6264 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7342 u64 64) u88 88),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z513,Z4427,Z513,Z513⟩,⟨(R u124 Z1455 124),(R Z5437 u22 22),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2321 109),Z6396,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3546,(R (R Z7481 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),(R Z4807 u22 22),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u106 106),Z5986,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2577 49),Z6592,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z4980,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z6146 u116 116),Z1943,Z1943⟩,⟨(R u113 Z2928 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,Z4212,Z360,Z360⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨Z2215,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2215,Z2215⟩,⟨Z3328,(R (R Z7412 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z544,Z4493,Z544,Z544⟩,⟨(R u93 Z1491 93),(R Z5494 u22 22),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6436,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3614,(R Z7691 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4840,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨(R (R Z2649 u56 56) u60 60),Z6640,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z282,Z4077,Z282,Z282⟩,⟨Z1154,Z5016,Z1154,Z1154⟩,⟨(R u103 Z2015 103),Z6184,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u63 Z3012 63),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4324 u22 22),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z5235,Z1395,Z1395⟩,⟨Z2242,(R (R Z6324 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3399,(R (R Z7434 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z563,Z4555,Z563,Z563⟩,⟨(R u93 Z1527 93),Z5545,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R Z6476 u88 88),Z2473,Z2473⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z599,Z4741,Z599,Z599⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z5653,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6537 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z163,Z3976,Z163,Z163⟩,⟨Z936,Z4912,Z936,Z936⟩,⟨Z1846,Z6082,Z1846,Z1846⟩,⟨(R u120 Z2764 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z303,Z4134,Z303,Z303⟩,⟨(R u93 Z1281 93),(R Z5097 u22 22),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6236 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u124 Z3094 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z491,Z4377,Z491,Z491⟩,⟨(R u124 Z1443 124),Z5298,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2302 45),Z6368,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3488,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4772,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u42 Z1723 42),Z5755,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2529 49),(R Z6570 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4006,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1029 84),(R Z4956 u22 22),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1906 109),Z6120,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2832 103),(R Z6842 u116 116),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4167,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1329,Z5129,Z1329,Z1329⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6272 u116 116),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7369 u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4432,Z519,Z519⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5445 u22 22),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2325 109),Z6412,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3564,(R (R Z7486 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z4815,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1788 u39 39),Z5996,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6604 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z249,Z4056,Z249,Z249⟩,⟨Z1127,Z4986,Z1127,Z1127⟩,⟨(R Z1950 u46 46),Z6156,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2942,(R Z6951 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z369,Z4219,Z369,Z369⟩,⟨Z1359,(R Z5211 u22 22),Z1359,Z1359⟩,⟨Z2223,(R (R Z6308 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3339,(R (R Z7419 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z548,Z4516,Z548,Z548⟩,⟨(R u93 Z1495 93),Z5512,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z6452 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3618,(R Z7707 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4850,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z6046,Z1825,Z1825⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6656 u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z286,Z4082,Z286,Z286⟩,⟨Z1164,(R Z5058 u22 22),Z1164,Z1164⟩,⟨(R u103 Z2021 103),Z6194,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z3023 u60 60),(R (R Z7080 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z429,(R Z4328 u22 22),Z429,Z429⟩,⟨Z1406,Z5241,Z1406,Z1406⟩,⟨Z2247,(R (R Z6330 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3425,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z568,Z4571,Z568,Z568⟩,⟨(R u93 Z1532 93),Z5572,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6486 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z607,Z4751,Z607,Z607⟩,⟨(R (R Z1656 u80 80) u88 88),Z5663,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6544,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3983,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z960 u20 20),Z4923,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6090,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 Z2776 120),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z314,Z4142,Z314,Z314⟩,⟨(R u93 Z1293 93),Z5105,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R Z6246 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3101 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z502,Z4385,Z502,Z502⟩,⟨(R u84 Z1447 84),(R Z5421 u22 22),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2313 109),(R Z6380 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3496,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),Z4778,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1750,Z5958,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z6576,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4011,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1039 84) u116 116),Z4966,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1925,Z6130,Z1925,Z1925⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R Z6850 u116 116),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4195 u22 22),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1342,Z5139,Z1342,Z1342⟩,⟨Z2197,Z6282,Z2197,Z2197⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7387 u64 64) u116 116),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z530,Z4452,Z530,Z530⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5455 u22 22),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u109 Z2359 109),(R Z6420 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3572,(R Z7636 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z771 u80 80),Z4826,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1798 103),(R Z6008 u116 116),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),(R Z6612 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z265,Z4065,Z265,Z265⟩,⟨(R Z1143 u88 88),Z4996,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z6164,Z1969,Z1969⟩,⟨(R u62 (R u42 Z2963 42) 62),(R (R Z7038 u16 16) u80 80),(R u62 (R u42 Z2963 42) 62),(R u62 (R u42 Z2963 42) 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4236,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1369,(R Z5217 u22 22),Z1369,Z1369⟩,⟨Z2230,(R (R Z6313 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3357,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z555,Z4529,Z555,Z555⟩,⟨(R u93 Z1499 93),Z5522,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z6460 u88 88),Z2435,Z2435⟩,⟨Z3635,(R Z7748 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z907 u20 20),Z4862,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1829,Z6058,Z1829,Z1829⟩,⟨(R u49 Z2693 49),Z6680,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z290,Z4088,Z290,Z290⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6202 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 Z3034 124),(R (R Z7117 u64 64) u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4332 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z5249,Z1410,Z1410⟩,⟨(R u42 Z2255 42),(R (R Z6342 u16 16) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3434,(R (R Z7444 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z575,Z4602,Z575,Z575⟩,⟨(R u93 Z1581 93),Z5592,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6498,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z614 u80 80),Z4756,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6552,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3993,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z970 84),Z4927,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6106,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2802 63),(R Z6819 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z328,Z4147,Z328,Z328⟩,⟨Z1310,Z5115,Z1310,Z1310⟩,⟨(R u42 Z2146 42),Z6256,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7300 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z509 u106 106),Z4403,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1451,(R Z5431 u22 22),Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6388,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3506,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z715,(R Z4801 u22 22),Z715,Z715⟩,⟨(R Z1759 u106 106),(R (R Z5972 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2558 113),Z6584,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4025,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1065 u22 22),Z4970,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1934,(R Z6138 u104 104),Z1934,Z1934⟩,⟨(R u49 Z2907 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z354,Z4207,Z354,Z354⟩,⟨Z1350,Z5151,Z1350,Z1350⟩,⟨Z2209,(R (R Z6294 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3318,(R (R Z7404 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z539,Z4474,Z539,Z539⟩,⟨(R u93 Z1487 93),(R Z5467 u22 22),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z6428 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3587,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z776,Z4832,Z776,Z776⟩,⟨Z1815,Z6020,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R Z6624 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z275,Z4072,Z275,Z275⟩,⟨(R Z1147 u88 88),Z5006,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z6176 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z2987 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4318 u22 22),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1381 u31 31),Z5225,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2238,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2238,Z2238⟩,⟨Z3382,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z559,Z4534,Z559,Z559⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5533,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6468 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3644,(R (R Z7797 u104 104) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z923 84),Z4889,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1833,Z6066,Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z294,Z4103,Z294,Z294⟩,⟨(R Z1197 u88 88),Z5068,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2029 103),(R Z6210 u116 116),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3079 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4350 u22 22),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1414,Z5259,Z1414,Z1414⟩,⟨Z2275,Z6350,Z2275,Z2275⟩,⟨Z3455,(R (R Z7450 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z585,Z4676,Z585,Z585⟩,⟨(R u93 Z1593 93),Z5602,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2500 49),Z6508,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39348 ok39348)
