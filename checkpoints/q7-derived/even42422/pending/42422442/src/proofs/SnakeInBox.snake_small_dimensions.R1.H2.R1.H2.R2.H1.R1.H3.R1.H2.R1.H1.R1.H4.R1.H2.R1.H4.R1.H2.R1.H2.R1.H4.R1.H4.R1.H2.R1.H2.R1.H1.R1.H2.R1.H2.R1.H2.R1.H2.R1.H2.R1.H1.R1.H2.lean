import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 1153035864956862502) (lf 57349)) (node (lf 122606218043535) (lf 112161125417036) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107757) (lf 8264916051025648255006) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 1098968479434702884) (lf 1827031) (lf 1827031))) (node (node (lf 7305658333200028598407) (lf 3391835) (lf 8781713156148537688168) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 954857688666898476) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027664488512300269574) (lf 138552827412566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577847527) (lf 1108015258960576620) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 138549405024380) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1369129474381430828) (lf 7822194189957278826520) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523139599) (lf 8265096207105371308084) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880275) (lf 6493992582353198022670) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 13087522846) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091751) (lf 819749693805658140) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 140747891343368) (lf 14430036119) (lf 14430036119)) (node (lf 17249050817) (lf 1153029266813255702) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3359035) (lf 8707800048277673082928) (lf 1335435)) (node (lf 1297071879068287000) (lf 711652313672171544) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953575607) (lf 7527136360068471586846) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 936845489918836784) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 954868683783176256) (lf 130304007577765) (lf 130304007577765)) (node (lf 1908933) (lf 8265060173910305767468) (lf 1908933) (lf 1908933)) (node (lf 16040943787) (lf 1153003977105915912) (lf 16040943787) (lf 16040943787))) (node (node (lf 936828446616682632) (lf 810737553325326360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 9297969744653746339864) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 9298167919530025418806) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513980596) (lf 6051207677487115059220) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615985488007) (lf 13087637548) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 1135002771930857500) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 738675560569667598) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 8781397866791225835556) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 8560226100085774745656) (lf 9463472261)) (node (lf 125905692565637) (lf 98965710602268) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744817) (lf 9298167906335885885470) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 936856485035114564) (lf 1876069) (lf 1876069))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 34637904994343) (lf 918817891967795224) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 7896026214343152943150) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 6051171644292049518604) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161436819) (lf 1008913529116033048) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740197) (lf 963853888912998424) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 9298122895628379537484) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913337) (lf 8707691946493453205524) (lf 7986913337) (lf 7986913337))) (node (node (lf 3825410069) (lf 15033720928) (lf 3825410069) (lf 3825410069)) (node (lf 105565532897460) (lf 954868679756480540) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826971) (lf 936833944576983060) (lf 1826971) (lf 1826971)) (node (lf 3260687) (lf 8781478931584518651940) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543626759) (lf 3457359) (lf 8707800060372300988486) (lf 1543626759)) (node (lf 819750800901554310) (lf 1008893187614048286) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 138550679928886) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1062963871671484496) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 1335440) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 8264852997332330070040) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323589) (lf 7896161322331974303790) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976881) (lf 9076536751577721241612) (lf 7449976881) (lf 7449976881))) (node (node (lf 117110136283283) (lf 105557613084700) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 954849988058529820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 698134917183275016) (lf 16443416725) (lf 16443416725)) (node (lf 141304224719069) (lf 6789140491931134230550) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221203) (lf 107214061289518) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 1008923970718318620) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 1071941933532561430) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 9002947946860493013028) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 7674674293757002055728) (lf 155659)) (node (lf 999903581552459918) (lf 1135019264605519939) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980123837) (lf 7527055295275178770462) (lf 16980123837) (lf 16980123837)) (node (lf 6510338129) (lf 882796796832153638) (lf 6510338129) (lf 6510338129))) (node (node (lf 145136138895364) (lf 3539291) (lf 1153052362060709992) (lf 145136138895364)) (node (lf 59926403915789) (lf 1135002773273673774) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 7822203208151649861676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 140753461534830) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 89620398440472) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751766673) (lf 7084333434206809341976) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232238784527) (lf 7822284278442500816950) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157))) (node (node (lf 84023517438318590189256710) (lf 918841536971112478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 954857684640038940) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 738675560435449868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1153035863883120662) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 8707908134668730171440) (lf 7158066364012550996100)) (node (lf 319523) (lf 810731505474502680) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9298023791147809767454) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1098975076504469552) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 954875280852942924) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712265) (lf 8265096202707324796972) (lf 1712265) (lf 1712265)) (node (lf 7315742797) (lf 6789194527430081380360) (lf 7315742797) (lf 7315742797))) (node (node (lf 936845489248239752) (lf 864780748853870616) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8929043885775664726162) (lf 8264961083723387158552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 8265060184905422045248) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 6493992585651732906004) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 12214255651) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558553) (lf 954862082686615580) (lf 35737953558553) (lf 35737953558553)) (node (lf 778315) (lf 882790748645785614) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 7674638258362913259556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 8707908139066776682552) (lf 10000375941)) (node (lf 1026915284114751620) (lf 9664315420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197695665) (lf 138550008840236) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693637) (lf 1098986071620747332) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 25841409253391) (lf 1008889885857382424) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140421) (lf 864786791201767470) (lf 51132727140421) (lf 51132727140421)) (node (lf 9298226494919463764140) (lf 6051207673089068548108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46731190509587) (lf 89620801110044) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 9298113859841822457880) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 9298122900026426048596) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105719864) (lf 1153022669609173012) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10268893333) (lf 783720904101576748) (lf 10268893333) (lf 10268893333)) (node (lf 105565532881048) (lf 112155421147164) (lf 105565532881048) (lf 105565532881048)) (node (lf 999920077649821850) (lf 1098959680723705876) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3277079) (lf 9076680879959936892964) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 9076861042636729712710) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 12080775220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 123158187999296) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 140751447654427) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 107214598701110) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971407) (lf 98966247473176) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 9298122879135705120814) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726417) (lf 8781478918390379118604) (lf 7315726417) (lf 7315726417))) (node (node (lf 810731505810817156) (lf 13086867484) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 11543085084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 738675560167014408) (lf 1761367) (lf 1761367)) (node (lf 1153060609204125884) (lf 8560027923010472411158) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269899) (lf 954862087988478004) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 95668115193886) (lf 1466523) (lf 1466523)) (node (lf 16980353237) (lf 747687708499165220) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 8781695104366632828964) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 9002839867066505691184) (lf 1204357)) (node (lf 6509813789) (lf 117653516173379) (lf 6509813789) (lf 6509813789)) (node (lf 1135012671898681516) (lf 7084360459103108497438) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305041) (lf 1062940781927301158) (lf 15101305041) (lf 15101305041))) (node (node (lf 84122371432583) (lf 3440993) (lf 9076897092324469669996) (lf 84122371432583)) (node (lf 97318390292645) (lf 954862086713409588) (lf 97318390292645) (lf 97318390292645)) (node (lf 13356277897) (lf 810742496161595436) (lf 13356277897) (lf 13356277897)) (node (lf 15638249700) (lf 8781280757807751200776) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697059469) (lf 878288798956634136) (lf 114908697059469) (lf 114908697059469)) (node (lf 864788446912544912) (lf 7895990173451506008088) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61029271330887) (lf 7896125297933001785398) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727329169461) (lf 9002749776382260445198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118207768879251) (lf 954870333990141982) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418967) (lf 810743593928343580) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843415) (lf 891797947766325260) (lf 1843415) (lf 1843415)) (node (lf 3252619) (lf 1153051257046138902) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1153049059767681072) (lf 2483101701)) (node (lf 1466531) (lf 83572548026392) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 9298077834343338311710) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 891813891691561016) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 1135023663994601556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 6715425586424339398702) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1153018270757289992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5570207763) (lf 89620398850072) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 7822284261949826400280) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734800) (lf 7896161332227578953792) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986667575) (lf 8560027921910960783380) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 13691543628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 864791188308672540) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 1062934733740933134) (lf 1007691) (lf 1007691)) (node (lf 3490059) (lf 9002803831672416895012) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 9076861034940148318264) (lf 13221666949)) (node (lf 30239724199943) (lf 138548129792028) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151792) (lf 105565196386356) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 1044943975603830854) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 89620399390744) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 6420178589958019465240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 918829986730311726) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960495) (lf 6789140486433576091660) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801155093) (lf 548892) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 10603446300) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 85221681618958) (lf 14295916741) (lf 14295916741)) (node (lf 1007723) (lf 1153035863748902932) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 918841537910636588) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 1135019264605519900) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 747682760361295894) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 8707755005684329529380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 1153049061915164752) (lf 11208302727)) (node (lf 7181033515) (lf 1179726) (lf 7181033515) (lf 7181033515)) (node (lf 14295867589) (lf 123158993305676) (lf 14295867589) (lf 14295867589)) (node (lf 7449927719) (lf 1071984265065775208) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105864873598982) (lf 112161125957708) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7010555477762724118670) (lf 10201186328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 864790089736650804) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657385143260479568) (lf 1153049057351761932) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 954862087049461892) (lf 117653516083228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 12885426204) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 882790748243132424) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001695) (lf 1153012774138593302) (lf 17249001695) (lf 17249001695))) (node (node (lf 33537050976269) (lf 105558351306816) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575925) (lf 112160789856286) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 891802896575283236) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 9003074047650059616292) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 8560181059691454447664) (lf 1204359)) (node (lf 4362313753) (lf 1135023662652096579) (lf 4362313753) (lf 4362313753)) (node (lf 4362592287) (lf 8264952079822667284510) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 140748629696550) (lf 843877) (lf 843877))) (node (node (lf 10268778629) (lf 3162467) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125925) (lf 954863186225037366) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630345) (lf 8264961094718503436332) (lf 1630345) (lf 1630345)) (node (lf 16040960235) (lf 8781316786604770230280) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 13087473688) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691421747) (lf 7084360455804573614104) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 1135007169977630774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461493) (lf 1153022669206519822) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879239) (lf 1134996726899245086) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 95662746484764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239449) (lf 1071941932861472780) (lf 15101239449) (lf 15101239449)) (node (lf 3416479) (lf 7305658340891777351716) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 1153051258790969392) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 86871082516508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575921) (lf 1134993975838097438) (lf 4362575921) (lf 4362575921)) (node (lf 1925283) (lf 1071957876786708536) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932939) (lf 3506553) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 783709901133414424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 7822230230848925761582) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 8781532959386884407304) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 954846689523949592) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 918817892102406168) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 7896161338824648720460) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 8781442893991406600212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 14228414548) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719541) (lf 963870381587218460) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 738675560972320788) (lf 1810635) (lf 1810635)) (node (lf 3326221) (lf 7305739405685070168100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1153035866970128452) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 810734804009386014) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 138550545711156) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 9664225308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221931) (lf 7526983234382605828120) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323595) (lf 9298077843139431333934) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911023) (lf 8560027917512914272268) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 107213926793244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 819741997224149020) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482325) (lf 107762542403652) (lf 16443482325) (lf 16443482325)) (node (lf 14020088513050675216444) (lf 1153051256911921172) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 828746454143238280) (lf 1135014320024813612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 138546787237916) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 891797948437413910) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 1153030367264423972) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 1153051260938453072) (lf 13355835527)) (node (lf 11745452171) (lf 16912613500) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 16912449614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1071986464089030764) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 116561319952468) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622125) (lf 6420241640352802766872) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132620) (lf 9298023803242437673012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395719213236274) (lf 6051198666989325418510) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 30238650343447) (lf 138546787147804) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 14362001436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1062934733338279944) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753998954686) (lf 7674674279463350894614) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 6375596055) (lf 1008911880586788928) (lf 6375596055) (lf 6375596055)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 936838890701586468) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 1153018272770555942) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 1153049059096592422) (lf 90117)) (node (lf 855771350710796430) (lf 112163272900684) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 9297933719155262193694) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 1107975678689460260) (lf 14967038111) (lf 14967038111))) (node (node (lf 1122313) (lf 3440987) (lf 9003074085033454960744) (lf 1122313)) (node (lf 59926672416805) (lf 1135001673762045996) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736546106338197510) (lf 138553498501216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 140753327317100) (lf 16040911047) (lf 16040911047))) (node (node (lf 711647915559436422) (lf 138548129792067) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783085) (lf 8264916047727113371672) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232238784583) (lf 9298167918430513791028) (lf 52232238784583) (lf 52232238784583)) (node (lf 16577880243) (lf 6789140487533087719438) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984211) (lf 878296495940796446) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091735) (lf 864785690750451740) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650839) (lf 698136016963354636) (lf 16577650839) (lf 16577650839)) (node (lf 17248821441) (lf 1153030366324899862) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3391803) (lf 8781587024572645507120) (lf 1597579)) (node (lf 1297089471254331416) (lf 10201727000) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953575599) (lf 864777995108745246) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1044931880975925296) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511117) (lf 1008911879311720512) (lf 103915728511117) (lf 103915728511117)) (node (lf 1613961) (lf 963864884029276204) (lf 1613961) (lf 1613961)) (node (lf 15772246187) (lf 6493992579054663139336) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638247921714299016) (lf 810731500307120152) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308936883) (lf 7084369463003828371480) (lf 16308936883) (lf 16308936883)) (node (lf 6510223439) (lf 918839882334961728) (lf 6510223439) (lf 6510223439)) (node (lf 1135041812513849524) (lf 8707538824106122330132) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532423) (lf 11678277678) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 819754091852234780) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 747682759824424974) (lf 761939) (lf 761939)) (node (lf 3383707) (lf 6789194542823244169252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8707800052675719594040) (lf 10000343173)) (node (lf 125906229436549) (lf 100065222246428) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 112161729380396) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852597349) (lf 1044942876092203076) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 83568118431768) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 8264961095818015064110) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135037413930598572) (lf 6051198665889813790732) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7748434236364146507923) (lf 1134996726496591896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1008889885857792024) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158293) (lf 9298167931624653324364) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986815033) (lf 8781478922788425629716) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 15033172035) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 963875879145439260) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1044920335634071572) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 7305793448880598712356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 1153035867104346182) (lf 2617368583)) (node (lf 1035927981531652258) (lf 1134993977180651550) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 12885540928) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1071971070926241872) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 1597584) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221903) (lf 9297870665461944008728) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 8265096203806836424750) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944145) (lf 1153011673955860492) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190661) (lf 107215269134364) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 963857187447488540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 698136016694919176) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224719037) (lf 7231862349700968775702) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221195) (lf 954858784151855150) (lf 221195) (lf 221195)) (node (lf 1564843) (lf 1135024762163740700) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 1098963531296833558) (lf 15101305037) (lf 15101305037)) (node (lf 3309861) (lf 9076734923155465437220) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 1135019269370642508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 783713201815928862) (lf 12685058221) (lf 12685058221)) (node (lf 6510321745) (lf 891803996086911014) (lf 6510321745) (lf 6510321745))) (node (node (lf 1188963496369373188) (lf 3318163) (lf 1153056760107286632) (lf 1188963496369373188)) (node (lf 90673421238059478307651620) (lf 864790094165835828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027382981) (lf 8264925065921484406828) (lf 14027382981) (lf 14027382981)) (node (lf 15503777959) (lf 1108019659154571380) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 83567380234264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544912) (lf 7527055291976643887128) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61028331806735) (lf 7896071254737473241142) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389566549) (lf 8560027918612425900046) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517546404981246148614) (lf 86866653634590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 963864884028997660) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255893) (lf 747682759690207244) (lf 15101255893) (lf 15101255893)) (node (lf 3187075) (lf 8707908120375079010326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8781695110963702595632) (lf 1089541)) (node (lf 1351843) (lf 819738704729260056) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 918821190637289502) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1107982275759226928) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 1135019265948090444) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638077577) (lf 8265105209906579554348) (lf 15638077577) (lf 15638077577)) (node (lf 8389501005) (lf 7674638242969750470664) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 864774695835664408) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9297978751853001097240) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 954868679756595264) (lf 14027432081) (lf 14027432081)) (node (lf 7986896983) (lf 7231862348601457147924) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900690) (lf 12215148598) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 963869282075574300) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 891797947900542990) (lf 778267) (lf 778267)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 8781695115361749106744) (lf 11074117765)) (node (lf 1026919682161262724) (lf 116557896908828) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 11677581358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 1107993270875504708) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770711055) (lf 1134990677302804504) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 7822284274044454305838) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 1153003977374351372) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 46732801122323) (lf 86865915133980) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 8265105198911463276568) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 9298167936022699835476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206715971502136) (lf 8781532965983954173972) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 101715094462601) (lf 878297596391964716) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 954875276826345500) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1098963531162615828) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1153029267752779812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 8707908152260916215888) (lf 4765048839)) (node (lf 1400875) (lf 12214992950) (lf 1400875) (lf 1400875)) (node (lf 11953868503918561476612) (lf 138551351017536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 140751448268880) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879698046982) (lf 105564056191040) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015105872015) (lf 100065759117336) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 9298167915131978907694) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315726385) (lf 8707800028486463782924) (lf 7315726385) (lf 7315726385))) (node (node (lf 954846693886673028) (lf 116559171977244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499191) (lf 11677319196) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 747682759421771784) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060608667254972) (lf 8707601875600417259542) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1946329101) (lf 1135006073083625524) (lf 1946329101) (lf 1946329101)) (node (lf 1400987) (lf 98966650126366) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 792723704772952100) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 9003056033251550101540) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1153022671488221232) (lf 1335429)) (node (lf 4362330137) (lf 138546787237955) (lf 4362330137) (lf 4362330137)) (node (lf 1564735) (lf 810734799580200990) (lf 1564735) (lf 1564735)) (node (lf 17248821469) (lf 1071947981182058534) (lf 17248821469) (lf 17248821469))) (node (node (lf 9731907719) (lf 3490145) (lf 1153055660864077932) (lf 9731907719)) (node (lf 97318390292621) (lf 1135006071808557108) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712327) (lf 7822230229749414133804) (lf 1712327) (lf 1712327)) (node (lf 1925227) (lf 6493920521460625080328) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 10200834072) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995960976) (lf 8264925054926368129048) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232104501263) (lf 8265060179407863906358) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104664576213) (lf 9076536752677232869390) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421443301511) (lf 963857187447791646) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015642742935) (lf 819750793317302300) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101255833) (lf 936833944040112140) (lf 15101255833) (lf 15101255833)) (node (lf 3293443) (lf 1153052356557783062) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 8781713125362212110384) (lf 4630585349)) (node (lf 1351717) (lf 954846693550620696) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 954849988058923038) (lf 1564831) (lf 1564831)) (node (lf 1892515) (lf 936849887965347896) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 711652306021744664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 7084360467899201519662) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 7674674271766769500168) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422740499) (lf 83568118751256) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412517) (lf 7896071238244798824472) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 9298113881832055013440) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 6789194534027151147028) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 918834384642424860) (lf 3825639449) (lf 3825639449)) (node (lf 614427) (lf 1071941932995690510) (lf 614427) (lf 614427)) (node (lf 3522827) (lf 9076590807967389319204) (lf 3522827) (lf 3522827)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 1153051259327840312) (lf 13221798021)) (node (lf 56628540203047) (lf 10604380190) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231119024) (lf 112162266251316) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 83572547936280) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943849737030778894) (lf 6641539518842936737816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 7822338317239982850094) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 7231862344203410636812) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801187861) (lf 1597468) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 774706000279355420) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416787) (lf 90170356359204) (lf 16443416787) (lf 16443416787)) (node (lf 2072701) (lf 1153049057888632852) (lf 2072701) (lf 2072701))) (node (node (lf 10268876937) (lf 94568939372588) (lf 10268876937) (lf 10268876937)) (node (lf 516139) (lf 116553870327836) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 792718756635082774) (lf 6510321693) (lf 6510321693)) (node (lf 3359007) (lf 8781541981979301953572) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 8781713142954398154832) (lf 13355786375)) (node (lf 11745468587) (lf 14228258900) (lf 11745468587) (lf 11745468587)) (node (lf 15369609413) (lf 138552156323916) (lf 15369609413) (lf 15369609413)) (node (lf 7986798663) (lf 1099005862830047336) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 112163273441356) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651750) (lf 117657945423896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 7822284277342989189172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260479536) (lf 9003074034455920082956) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 954862087250813060) (lf 123156241842204) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424767508503) (lf 13690830876) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 891797947497889800) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248936159) (lf 8560081966206000955414) (lf 17248936159) (lf 17248936159))) (node (node (lf 85837127663780156267462668) (lf 107215269249088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 10603839518) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 891802894427799588) (lf 6510338127) (lf 6510338127)) (node (lf 3375405) (lf 9076861023945032040484) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 8707755012281399296048) (lf 1335431)) (node (lf 6509797401) (lf 1135024762163740739) (lf 6509797401) (lf 6509797401)) (node (lf 4228309039) (lf 9297969747952281223198) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 828759098861748272) (lf 827427) (lf 827427))) (node (node (lf 10268844169) (lf 3195235) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125901) (lf 1135007171320184886) (lf 130303739125901) (lf 130303739125901)) (node (lf 15637995657) (lf 7822284272944942678060) (lf 15637995657) (lf 15637995657)) (node (lf 15906726091) (lf 1153002877594271752) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559501) (lf 774708756306296856) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691405331) (lf 7527082313574408159256) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644899552838074382) (lf 7896161326730020814902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664330421) (lf 1153035863346249742) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782161559) (lf 1134993975838007326) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 954858784151683100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745049) (lf 1107970729880502284) (lf 1745049) (lf 1745049)) (node (lf 3449251) (lf 7674593222366639472676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 1153052358302613552) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 1179676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 8265096195010743402526) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 1107986673805738040) (lf 1990851) (lf 1990851))) (node (node (lf 42334217674763) (lf 3539321) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488437388) (lf 810731499300290584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 7896017207143898185774) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 8781587002582412951560) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 954870333587488792) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 7822338305145354944536) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 8265096220299510841420) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 1153018271562596372) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 14228676692) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 1135007169977434140) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 792718756500865044) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 7674674287159932289060) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 8781695121958818873412) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 864777999537930270) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 140750777180230) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401546) (lf 13087408156) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015240155303) (lf 711652309242986520) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871749) (lf 954858784151945262) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 8707601870102859120652) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840616371656237060) (lf 95668450738204) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 864777994168942620) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832803989) (lf 129752774959212) (lf 14832803989) (lf 14832803989)) (node (lf 14020088513050138345532) (lf 1153055654958497812) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269787) (lf 864786796906020910) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 963886874261880860) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 936833944711200790) (lf 8389369933) (lf 8389369933)) (node (lf 3244321) (lf 8560226089090658467876) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 1153052360450097232) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 810742500590780460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1099008061853302892) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 117660831580246) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288719405) (lf 7084324427007554584600) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 918833285265195060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 6051207674188580175886) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 138551552344092) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 15033171996) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 1071941932593037320) (lf 14430134423) (lf 14430134423)) (node (lf 140753462083774) (lf 8781478923887937257494) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 4228112399) (lf 1008913531800387648) (lf 4228112399) (lf 4228112399)) (node (lf 4094074909) (lf 138549069316126) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1044925283906158628) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 8781478932684030279718) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 9076861025044543668262) (lf 155653)) (node (lf 999886538786652302) (lf 954875276826345539) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 6641611579735509680158) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 140748495478820) (lf 1826975) (lf 1826975))) (node (node (lf 1188963496369373188) (lf 3473755) (lf 9076861061328427384936) (lf 1188963496369373188)) (node (lf 59926672416781) (lf 864786795630952494) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736550504384708614) (lf 7527055302971760164908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1099009161364930670) (lf 16040911015) (lf 16040911015))) (node (node (lf 783705509597364358) (lf 138551552508028) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526737) (lf 9297933715856727310360) (lf 97318524526737) (lf 97318524526737)) (node (lf 61028331806791) (lf 7527136373262611120182) (lf 61028331806791) (lf 61028331806791)) (node (lf 16309182643) (lf 7231862345302922264590) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 864780749256523806) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 918828887084204060) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 698139315498287116) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224555201) (lf 8707800033984021921814) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3473723) (lf 9002947953457562779696) (lf 1335443)) (node (lf 1297089473536049176) (lf 774702708455473176) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953575583) (lf 7896071241543333707806) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1062946279485440048) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 3408241) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304812916909) (lf 1135012668878323776) (lf 130304812916909) (lf 130304812916909)) (node (lf 15637979273) (lf 1008900880974069804) (lf 15637979273) (lf 15637979273)) (node (lf 1071986469458493610) (lf 7674584199774221926408) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 936845489248256140) (lf 819744752580083736) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282388627) (lf 7527091320773662916632) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 7822338327135587500096) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 1153003977911222292) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782210711) (lf 12080021539) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 864790088797028380) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 792718756098211854) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 7231916400593078714404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 8781587028970692018232) (lf 11074084997)) (node (lf 810742502000967812) (lf 105562780467228) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197728441) (lf 11543363628) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 1062957274601717828) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 954846689523630104) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 9297978763947629002798) (lf 44535388921869) (lf 44535388921869)) (node (lf 1067481769849749676) (lf 8707529812508821061644) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 1134990677303123992) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 1134990677303214104) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995510293) (lf 1135023662652096590) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852597305) (lf 9002839851673342902292) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825410057) (lf 15033983072) (lf 3825410057) (lf 3825410057)) (node (lf 101717040857240) (lf 1008911876090232860) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728667) (lf 1062934734143586324) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 7674728330355460833316) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 8707908146763358076998) (lf 4764852231)) (node (lf 1035923583015338118) (lf 11543904300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 116561118134336) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1098992668690514000) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 94568939913260) (lf 43432789794827) (lf 43432789794827)) (node (lf 96218744414351) (lf 94568200896536) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960662733) (lf 9298113871936450363438) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449944113) (lf 6789194529629104635916) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235077) (lf 112163272884252) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 1008893184392282140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 698139315229851656) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224653533) (lf 7305649325995941199894) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302683) (lf 819754099167117364) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 1135030259721961500) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 1107970730551590934) (lf 16980386013) (lf 16980386013)) (node (lf 3326245) (lf 1153035864822644772) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 8707691961886615994416) (lf 1106053)) (node (lf 2080612377) (lf 116553870327875) (lf 2080612377) (lf 2080612377)) (node (lf 16980091061) (lf 8264925058224903012382) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 936839992360697894) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 145137145552902) (lf 3375457) (lf 9076870070726705397868) (lf 145137145552902)) (node (lf 90673421238059478307651596) (lf 918833289694380084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630405) (lf 9297942734051098345516) (lf 1630405) (lf 1630405)) (node (lf 1908841) (lf 140753864188020) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 107212584484888) (lf 79724190736521) (lf 79724190736521)) (node (lf 105564995961004) (lf 783709903281045528) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028197556295) (lf 8265006136212335362102) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566517) (lf 8707601871202370748430) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421443301523) (lf 107212987547678) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 1008900880973791260) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761493) (lf 792718755963994124) (lf 1761493) (lf 1761493)) (node (lf 3195139) (lf 1153049058022850582) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3375425) (lf 9003056039848619868208) (lf 872488965)) (node (lf 1368227) (lf 864774701003046936) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 7822338308443889827870) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 140749300785200) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3359091) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 116557896908878) (lf 130303739076749) (lf 130303739076749)) (node (lf 1908873) (lf 9298122878036193493036) (lf 1908873) (lf 1908873)) (node (lf 8389500973) (lf 8707655911099364409352) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 878307490654584856) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 7527136356769936703512) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556881) (lf 963875879145553984) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986896951) (lf 7305649324896429572116) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026202252887867526) (lf 12886237248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 1008905279020367900) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 936833944174329870) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 8707655926492527198244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 1153049060304551992) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 117657408552988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 117659421818926) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564549) (lf 140750642962500) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 86871619387416) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 7896071250339426730030) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6125057699778824273932) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 107212987154460) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 9298122867041077215256) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544200348022960848916) (lf 85221278965768) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1024123) (lf 8707800032884510294036) (lf 1024123) (lf 1024123))) (node (node (lf 10268893321) (lf 864785697394393132) (lf 10268893321) (lf 10268893321)) (node (lf 499763) (lf 963882476215304220) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1098959681194197012) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 7674737337554715590692) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 8781695128555888640080) (lf 9597689991)) (node (lf 3154485291) (lf 12886081600) (lf 3154485291) (lf 3154485291)) (node (lf 11953940561512599404548) (lf 13690847308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 140751448006736) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593097067773902854) (lf 105562780491840) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458746023) (lf 105563317338136) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 7084369478396991160372) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315529777) (lf 8781587004781436207116) (lf 7315529777) (lf 7315529777))) (node (node (lf 954862087250813074) (lf 116553870237724) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772796967) (lf 12080021532) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641372183) (lf 792718755695558664) (lf 52232641372183) (lf 52232641372183)) (node (lf 1139544861982818492) (lf 9076536757075279380502) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 4093878285) (lf 864791194952532022) (lf 4093878285) (lf 4093878285)) (node (lf 855787295240175770) (lf 100066161770526) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1135030266232471756) (lf 882795697320525860) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3260711) (lf 9076843009546522525732) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8781532981377116962864) (lf 1597573)) (node (lf 6509813785) (lf 963886874261880899) (lf 6509813785) (lf 6509813785)) (node (lf 4362592311) (lf 7822230222052832739358) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 1098969578946330662) (lf 17248821457) (lf 17248821457))) (node (node (lf 84122371432581) (lf 3514795) (lf 1153056760375722092) (lf 84122371432581)) (node (lf 130304007577771) (lf 864791193677463606) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638077639) (lf 8264952087519248678956) (lf 15638077639) (lf 15638077639)) (node (lf 7449976939) (lf 7674512142180183867400) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 10939990040) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995944592) (lf 9297942723055982067736) (lf 105564995944592) (lf 105564995944592)) (node (lf 61028197523471) (lf 9298077847537477845046) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576181) (lf 1153011674090078222) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985504407) (lf 963877533244899358) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 864786790262095900) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761433) (lf 1044920335097200652) (lf 1761433) (lf 1761433)) (node (lf 3326211) (lf 6494001601647080685604) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 9003074054247129382960) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 1008889889079164952) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581121) (lf 963857187447881758) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1044936279022436408) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 10200776728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181279307) (lf 7527082325669036064814) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 8707691939896383438856) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570224147) (lf 107212584894488) (lf 5570224147) (lf 5570224147)) (node (lf 31339638464533) (lf 8265006119719660945432) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 9298167925027583557696) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 7674638249566820237332) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910037) (lf 1335374) (lf 1677910037) (lf 1677910037)) (node (lf 4362543129) (lf 100060793061404) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 1107970730014720014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 1153018272636338212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 8707800059272789360708) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 774706006990356510) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620096901296) (lf 116560312827956) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443580645) (lf 1071965573368102982) (lf 16443580645) (lf 16443580645))) (node (node (lf 774698310208405636) (lf 107212585435160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 6715326495137909162008) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 7896125293534955274286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61030076637231) (lf 7305649320498383061004) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 83417800140907063963435012) (lf 94568939094044) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 783713199668314140) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916693) (lf 91269867986982) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050675347548) (lf 9003074038853966594068) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393365) (lf 107213927071788) (lf 12416393365) (lf 12416393365)) (node (lf 417835) (lf 117653516173340) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 828747553654112278) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 9002902910864219226148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 9003074071839315427408) (lf 10134610055)) (node (lf 11611234443) (lf 14362476630) (lf 11611234443) (lf 11611234443)) (node (lf 13758931077) (lf 14362001486) (lf 13758931077) (lf 13758931077)) (node (lf 7986798631) (lf 1108013062084804712) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 13087408206) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 123155503644696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 7896071253637961613364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260282928) (lf 9076861010750892507148) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1237015) (lf 123158389325852) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 639004) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 936833943771676680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248936127) (lf 8707655918795945803798) (lf 17248936127) (lf 17248936127))) (node (node (lf 1302559) (lf 954868679756505152) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 116558836432926) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 936838887815544859) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 9076870031144286797860) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 1153030368069730352) (lf 1597575)) (node (lf 6510092317) (lf 1135030264486920288) (lf 6510092317) (lf 6510092317)) (node (lf 4228309023) (lf 819741998834958366) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 882802294390292528) (lf 843843) (lf 843843))) (node (node (lf 684626317392527492) (lf 3309923) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511141) (lf 918839886764146752) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712325) (lf 7896071249239915102252) (lf 1712325) (lf 1712325)) (node (lf 15906726059) (lf 8707538817509052563464) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844559497) (lf 878296495538143256) (lf 114910844559497) (lf 114910844559497)) (node (lf 7717969971) (lf 7822230218754297856024) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 9298113876334496874550) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 1153049057485979662) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 1135014319085289502) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 963865983540641820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843353) (lf 140747891376140) (lf 1843353) (lf 1843353)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 1153056756349190192) (lf 4630683653)) (node (lf 99517413499013) (lf 94567664025628) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 9298113863140357341214) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 140749837656120) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932933) (lf 3187075) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 819738698689249304) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 9297969756748374245422) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 9076861008551869251592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 963853888912908312) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 7896125281440327368728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 9298113888429124780108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 7674674278363839266836) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 14362632278) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 918839882200645660) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 882790749048438804) (lf 1827027) (lf 1827027)) (node (lf 3211535) (lf 8560118002699601379364) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 1153049061109858372) (lf 2617319431)) (node (lf 100617059360903) (lf 918821195066474526) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 12214452278) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1044949473161969744) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 89620802043934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524477583) (lf 7822131139562495524888) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 1008901980485697582) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976937) (lf 8781388846397831544844) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190675) (lf 98966985670684) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 918821190502694940) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 130852286586990) (lf 16443416773) (lf 16443416773)) (node (lf 114852565098911132447113276) (lf 6125057705276382412822) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 237595) (lf 918829992434565166) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 1008922871206674460) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1044920335768289302) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 8707800041680603316260) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 1153055658985029712) (lf 13355901063)) (node (lf 1417261) (lf 918828891647868972) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 138552693194836) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 1108015258624950299) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 123156242235488) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477615) (lf 7527046284777389129752) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898083468) (lf 9298077846437966217268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 1153003977508569102) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 10940039198) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 16912449564) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038103) (lf 1098963530357309448) (lf 14967038103) (lf 14967038103)) (node (lf 135255903944894) (lf 1153022669743390742) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 86441664369572064459407374) (lf 1135012670153392192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 7084324430306089467934) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 1062939682415673380) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 8560181054193896308774) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 1153051258119880742) (lf 90119)) (node (lf 999903581552459926) (lf 1008918479804039244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 7084333437505344225310) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 792724804284579878) (lf 1843297) (lf 1843297))) (node (node (lf 1188963496369373188) (lf 3490139) (lf 1153051262549065832) (lf 1188963496369373188)) (node (lf 33538124849165) (lf 95667175931950) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503909063) (lf 783720898397323308) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1108016360619688046) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 83565232750616) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106114751783057) (lf 6715398552731947221016) (lf 106114751783057) (lf 106114751783057)) (node (lf 44535523106831) (lf 864791189248278582) (lf 44535523106831) (lf 44535523106831)) (node (lf 1108019665060905138) (lf 7305649321597894688782) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 84022336846697872777953286) (lf 878307491057238046) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 94563234840604) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 698140415009931276) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 8781587010278994346006) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1597587) (lf 3506491) (lf 1153035865627951152) (lf 1597587)) (node (lf 303139) (lf 783709907710230552) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 8265006123018195828766) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1071953478740197424) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 112159850348620) (lf 130304007577741) (lf 130304007577741)) (node (lf 1908945) (lf 7896161321232462676012) (lf 1908945) (lf 1908945)) (node (lf 1941613) (lf 8781388844198808289288) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248256136) (lf 819738699561877528) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308953267) (lf 819738700300075032) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791076940) (lf 7896125303430559924288) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1135041811574325428) (lf 6125057704176870785044) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6715326495144419672198) (lf 12080930868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 98961281417244) (lf 3825655861) (lf 3825655861)) (node (lf 761883) (lf 828747553117241358) (lf 761883) (lf 761883)) (node (lf 3211529) (lf 7305703376888051138596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 1153035866164822072) (lf 13221568645)) (node (lf 1026919682631049378) (lf 112159850332188) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197728433) (lf 123156845821996) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 1071964473856475204) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060943) (lf 963853888912588824) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 7527136368864564609070) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930401964) (lf 1153002877862707212) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 15944596496403) (lf 1135014318682636312) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 8265096191712208519192) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045589) (lf 1135030259721961550) (lf 64327672045589) (lf 64327672045589)) (node (lf 206716105818168) (lf 9076626827968315326484) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094462613) (lf 16912769148) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897432) (lf 1135012667535654940) (lf 105565532897432) (lf 105565532897432)) (node (lf 1663131) (lf 1071941933398343700) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 8560172045895129923620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 1153049061244076102) (lf 2617434119)) (node (lf 1035927981061849222) (lf 11678122030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1107999867945271376) (lf 1892455) (lf 1892455))) (node (node (lf 43433863536651) (lf 107213927612460) (lf 43433863536651) (lf 43433863536651)) (node (lf 131403384971431) (lf 95667712540696) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301325) (lf 8265105211006091182126) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449747505) (lf 1153018271025725452) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136283269) (lf 10939383836) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 1134993975837704220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 698140414741495816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153060609204256956) (lf 7674584207470803320854) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1269907) (lf 864790095440904244) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 94568603549726) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 140747891458070) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 8707908128071660404772) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 8781478938181588418608) (lf 1138821)) (node (lf 4362330141) (lf 117653516173347) (lf 4362330141) (lf 4362330141)) (node (lf 16980091053) (lf 9297942726354516951070) (lf 16980091053) (lf 16980091053)) (node (lf 17248821471) (lf 1044926383417786406) (lf 17248821471) (lf 17248821471))) (node (node (lf 145137145552900) (lf 3408225) (lf 1153052362329145452) (lf 145137145552900)) (node (lf 90673421238057828838834188) (lf 98965710815284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15637995717) (lf 7527082324569524437036) (lf 15637995717) (lf 15637995717)) (node (lf 860261) (lf 140753998405750) (lf 860261) (lf 860261))) (node (node (lf 97316511015053) (lf 734173610880778264) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318457409680) (lf 7822203197156533583896) (lf 97318457409680) (lf 97318457409680)) (node (lf 43435743043599) (lf 7822338321638029361206) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852433461) (lf 8781388847497343172622) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834835) (lf 954849988058832926) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 1135001672419213340) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150809) (lf 882790748511567884) (lf 14430150809) (lf 14430150809)) (node (lf 3219847) (lf 9076861016248450646038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 9076843016143592292400) (lf 1409359877)) (node (lf 1400995) (lf 918817896531591192) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 8265060166213724373022) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 138548129792078) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476048404616) (lf 9298167914032467279916) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315497005) (lf 8781442887394336833544) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 918841536568459288) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 864774696573861912) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206673) (lf 1008911876090347584) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 7674584206371291693076) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551489900678) (lf 13087801408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 1135006070465789980) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007699) (lf 1044920335231418382) (lf 1007699) (lf 1007699)) (node (lf 3326217) (lf 8781442902787499622436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 9003074058645175894072) (lf 11074183301)) (node (lf 1368103) (lf 123154966773788) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 123156980039726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 936857584546742342) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169894) (lf 6346391613663047041048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 8265006131814288850990) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960527) (lf 6493992581253686394892) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190542357) (lf 1335324) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859493557) (lf 9298167903037351002136) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262509879316) (lf 85221547401228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007731) (lf 8781587009179482718228) (lf 1007731) (lf 1007731))) (node (node (lf 12416393367) (lf 918828892922937388) (lf 12416393367) (lf 12416393367)) (node (lf 499755) (lf 1008918473160097820) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 738675561106538518) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 8560181053094384680996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 9003056057440805912656) (lf 10134560903)) (node (lf 3154468875) (lf 13691387980) (lf 3154468875) (lf 3154468875)) (node (lf 11953940565910645915652) (lf 116561923440716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927751) (lf 1062977065811017832) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593105863866925062) (lf 107215269789760) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 112160387203096) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 9297978767246163886132) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047094321) (lf 1153035863212032012) (lf 7047094321) (lf 7047094321))) (node (node (lf 7822230218758660702340) (lf 116561319460892) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 12214255644) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 828747552714588168) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001711) (lf 1153011674626949142) (lf 17249001711) (lf 17249001711))) (node (node (lf 6241361933) (lf 918841539252813888) (lf 6241361933) (lf 6241361933)) (node (lf 1548349) (lf 105563719991326) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 891802890870751259) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1153049058962374692) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 1153029268558086192) (lf 1138823)) (node (lf 6510092319) (lf 1135023665269669972) (lf 6510092319) (lf 6510092319)) (node (lf 4362592303) (lf 7896017198347805163550) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1107976778201088038) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9731907717) (lf 3539297) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 918834389206007862) (lf 95119232770189) (lf 95119232770189)) (node (lf 1908935) (lf 9297969755648862617644) (lf 1908935) (lf 1908935)) (node (lf 109412288176133265261412394) (lf 8707529810309797806088) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114910844559503) (lf 10201096216) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 6715425574329711493144) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 954863182198456374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461525) (lf 1153018271159943182) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171548823) (lf 1008913529518686238) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 918829986595848220) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843413) (lf 1062934733606715404) (lf 1843413) (lf 1843413)) (node (lf 3350935) (lf 7231871364596804927524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 9076861030542101807152) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1134990678645768216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592313) (lf 1008893184392675358) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 1062950677531951160) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888523) (lf 3449251) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 774702701744455704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214667) (lf 810743595673223214) (lf 5302214667) (lf 5302214667)) (node (lf 130307900154029) (lf 8781478916191355863048) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 954852741401444376) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 9298023787849274884120) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 1008918473160114252) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 8707655917696434176020) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1597518) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511056563710617616408) (lf 954863182198259740) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827037) (lf 140747891392526) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 7231952429390097743908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3457357) (lf 8781587035567761784900) (lf 1105927)) (node (lf 10847144907794593103878) (lf 783713206245113886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1098987171132375110) (lf 15638241477) (lf 15638241477))) (node (node (lf 918813498284261508) (lf 10939924508) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510351) (lf 7084261376612771282968) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 8265060175009817395246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 7674584201973245181964) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980732527781374738436) (lf 94562496643100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 810734797835190300) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 96767426125872) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050675347516) (lf 9076861015148939018260) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393353) (lf 1008913530458210348) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558540946620442) (lf 123151745400860) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 882790749182656534) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 9076689887159191650340) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 9076861048134287851600) (lf 11208351879)) (node (lf 15772000427) (lf 15033565280) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 15033172046) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 140753058881640) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 116557896908867) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 8265006135112823734324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1990771) (lf 1153051256375050252) (lf 1990771) (lf 1990771))) (node (node (lf 17044108140563) (lf 138549404860444) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633159703) (lf 14227767324) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 1044920334828765192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753999085758) (lf 1153018271696814102) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 2080563215) (lf 963875879145463872) (lf 2080563215) (lf 2080563215)) (node (lf 8389140541) (lf 117658348077086) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 936838892849070116) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 8781442903887011250214) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3309881) (lf 8560226095687728234544) (lf 1204363)) (node (lf 6510092313) (lf 83572547616792) (lf 6510092313) (lf 6510092313)) (node (lf 4228243487) (lf 8264961087021922041886) (lf 4228243487) (lf 4228243487)) (node (lf 843811) (lf 891809493645049904) (lf 843811) (lf 843811))) (node (node (lf 1138699) (lf 3359083) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 105562780581952) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077637) (lf 8265006130714777223212) (lf 15638077637) (lf 15638077637)) (node (lf 16040943819) (lf 8781325793804024987656) (lf 16040943819) (lf 16040943819))) (node (node (lf 792713258540826760) (lf 783715955561054232) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282405043) (lf 8264952076524132401176) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 9298122883533751631926) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980628) (lf 9076861011850404134926) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118208171532435) (lf 11544059948) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 1008901980485435420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159665344664) (lf 698140415144149006) (lf 123159665344664) (lf 123159665344664)) (node (lf 3514795) (lf 8707610890496253411364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 8781532985775163473976) (lf 4630814725)) (node (lf 125906229502117) (lf 95667175669788) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 8265105202209998159902) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 891820488761327684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349415) (lf 864774695634042904) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053954476615417994) (lf 7084369475098456277038) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 1153051256106614792) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 1008895936929988632) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 9298077831044803428376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 8265105227498765598796) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 8560117993903508357140) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677893641) (lf 14362894422) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 105558351282204) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 891797948303196180) (lf 1827019) (lf 1827019)) (node (lf 3244303) (lf 8707691955289546227748) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3440975) (lf 9076861041537218084932) (lf 4764803079)) (node (lf 127005875364007) (lf 86871082909726) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1062963868517138459) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648401540) (lf 107212988088350) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131403519221927) (lf 7895918115857467949080) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871693) (lf 1135002771931119662) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976913) (lf 9002749775282748817420) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108257235091) (lf 105564055535644) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 86866653331484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 135250333098102) (lf 14295802005) (lf 14295802005)) (node (lf 141304224719085) (lf 6493992586751244533782) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253979) (lf 918841538044854318) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 1135023662652096540) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1062934734277804054) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 8781587017975575740452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 1153056758496673872) (lf 13356032135)) (node (lf 24741897609229) (lf 94567664304172) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834057990151) (lf 123159664394326) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1108015261108060268) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 123158389719136) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477613) (lf 774702704026288152) (lf 4362477613) (lf 4362477613)) (node (lf 44535523139655) (lf 1135006070466002996) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 10603749406) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669491) (lf 783720896249823260) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650887) (lf 1107970729612066824) (lf 16577650887) (lf 16577650887)) (node (lf 17249050849) (lf 8781532967083465801750) (lf 17249050849) (lf 17249050849))) (node (node (lf 105014031999119) (lf 1135012667535679552) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 1071946881670430756) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 8781587019075087368230) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p34142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196c630844b054231e46fd46f388160fac1f481e70d9a08cc15882f70de6229c3cd88b519021e1c630830906be31e402885651cea05ac2468595039239446ee856f14e93206384855d0e960e841af80510b3a05aa11dc227006e191c11d4c798cf21a42630c40706a611241584799880e0c0c8af91408197196c3af86c10d861c2435386cd0eea032c8b7916305ee0a9414a83ed0dfe1c7c390831f22ca1e0c2cd858d18c21e6437a88a518f246341d6918698f3320c2918c78914b2dd42918b7a8f33229445387990f36230c45a917d075a1d1c398918922fe32028becaf522fe2bda630cc5f18c22dbc62e85d30e9a100c291909ea2cf233c41051638cb61d7c36080cb22de1b0c38486a70d9a458c1ee83e704e60a6436d862f0e3e1c842b0835f22fa459c8b283a10f060ee48c3821b1905461e8c388c30f3222cc3a3821b2313317c398858d18fd459e8b383a12312100c2ef918711861e6444788b30e96463c37791650f062bd457885f30c19463e3a6909f22ca1e0c8c6caf50a462bc28c5c417087946268b38af6a30f177c3aa5185918e1d1c8c1c79b116946061fb8756a2ff17443aa517d96fa45f4459879911861d543ab85d107ee2dec3c18b70a2fb0e843a385970b1a1e1c5bc83b90e622dba8bdc71f0c5e1b6a8bcc45708d945de45e8846a2eb0844568516f8b76171c27a516381961dd432d875f0d8645bc8b147978f2e21128b9c227046d45be32d82ab07da1bfc1a48720a2c70ac4205840722ca1c9a3abc74d0ead45760f58a3a89e3287c510820f1459032e3b9865b0ebe1b0436180d1054e034c15684df019613c414d82af22c617248ae85530e3d458e3ba81e722c618bc31d863d00521a448b7807100da45b28b7d16f00fe12ba8b8c1f714a545be257807922db0bc436d47558e9a1d528b5cdc3037e06d46bb806f1bb945a63a683fd0ead458e1f4871f0e4215841af916322cf16641df8786a2c7458c1dc91658b2e1e1a8b1c1e703ca1dbc8b191650c6218cc36c86790d0600a4083916700de12ba8b3d16722d21bbc7338ddb1c1a0ddc53551699c5636ec6e98e07036a0ddc57551679c46370c7078ddd1b5e06d41618a26a2cb1a448b2863f00360274257858d0911459600e8461013a12ba8b1c22d0d0a18fc00e8266a2c30d141f64235844e08d237ec4570c8a11b22abc6db04e60fb2275c75f0cb6136c27587730b921bf42ab871ea2bf0d4c158515d8dfa172201dc3350c8e00ec11c515b8e361da28acc13702d5455e219820681bf1814219877a81b7036c00780dea15310ac85451558bce11c427a51538c021cec3bc515188021ac43ad514f9126225441a420783ca081a8a6c4270bfa1e0c3bc8681081217943b5869902e545262fe9148a297176c355909ea2931e0c8a3c4270ef51f5687b87d4a28b17ac3b541738ed21dac37d865b0c7d05b60b6801102e5450e0048005099a030a22ac22b008a198c1a9824a88a711541ec84528f1f002c3c7878c8b0b16142e4458780fa161a8a0c30321c1161e23085870d0e122289fc4310ef944f63238236a22308b489e4109a2221a2c2308109034a122289ec38704cd158e2ab85630b9144ee116867f04c944e632a8690a26f0e2c39e4327864e0fb289ac5e709f144ce18f839aa26301440b7512f80a215940b7512d803e06a2895c13703592076450881ca253117c1158053005114d629a85c8a24f0d241ac83eca24b22fc3e151239b661722421c88b1085448645f87de8fcb1bec39e42db8f2e1f92059c1e901650b5616d82d507d94416882846e8faf1e743eb511fa20e230288ec68904cd446e09e81a6a23304dc0d3485b90b6233c446416582be059401451178c6a1c8288ac4610911444e230868b09114446116868b04d1443e2f1852909e9443641f910b915e1eda3e2c7c502b144263f99107919e216a882c1592207210445087c4a2031bec38f480f8bc613d23d0c7a1101d43fe45f883ca1fb1a2c1334873911a218646788728f3b1e7443047f5918a1fd287dd09d111d43e643988cf118121ee44a887aa1ef1e6c43b50f590f6225440c50f39086222c3f150f1880e436a3e5c80b116e1f2a877c1e503d2040a876c70d07fa1d62875c6990d8543a640588b7118d439e13982f2a1cb1e7c46550e38dea22a63ce88a8a17b0ffc85e50e1880e112a86bc3fb21ad437e1df87cea1bb08bc11883eca1b709cc15b50d9881e1afc3b650ab8e9a42aa3d1c7a310220de286bc74d0bbe1c343ac50d5882a42b2869d0b50879434609f82069013231440450cf88c611942e450cd86320cfa865c6fb0e454326299854ea18f1cc42fb90c58a6615d2861c341217143061fb841905fe1ab485b50bf8d5a0a3285ec5df0d5a1d6a85dc31f217309cc20583eca16f1d341d8870d087a1d5c85ad09d105d42ce3a684010d5a1bd445188a50f461e6442d88c30eb6168484d50b18e621fee21e882d0f461fec40890af85a20f541bc50ad86320de2855c5df0eb142a60f28195040d429e3ee8899917a1f9a083c107002e042241bc7a1106d200e3d088028f171e2c44c86208fff22ac3ff50a5919e1fea851c137005142860f28208a13f1bd43ad88a5213b231446147d3919e1f4a3ecc8950fb1426e2d285188f9f1014225479f8f3e1f3a84cc6350c5a07941038197032a1cf284bc4b909e5) (ReplayFast.packedGroup 6 0xfb292ac32b069a0d3c7978fe10a9204b40ac525385ba44ea928c6310c6600a2927c2bd0209493622c837723be485c8ffd1ff109d13b627684dd0b91491e045802f1e5d229e2c181ac8d2b3f6c4538694a47748ec7f242d785ae0a54056827aa47711248b252258c9a3f82453d225247618647e6805f114e491a925c75f0e4245941959249886a0eda923c6410d21229e33f867b1f363f8c91488a6a44b3f743249224a48b19f434851658ebe459438f5243a13e021a8d1cdf7242211b42cb860f0c261304269917d0b92468c76b5203a4060f1a920c355247f06fc797523d814e043c08246d58c4e1a4234acfdb0d2a1b5491dc67d0ceb194c34843718cea0dc2047c6990d89023621883ec80030234000808ea4730e2413352378d321b6a0e3c1c722551b567ed86951f9a48ac7cd92290da948ce33d86908dab19dc114805f246e095c15e8459011232043d387af0f4a22fc41588bd1136214411d8fe30cf6487431a86f70c421b54919523780be48d63f388bd0f4a48a404451efa3de1b02915c653245d44e637d875f0e3d1a567ed84970d29427e84f883c8d2b3f747ed8fcd08b2017c91480890f5e1eb4415888b10a21fbc34a836b242e3e6c89c8fbb07120e1c7f191df1ecd44e67ed805f245202243d7882b10a211649158f6723be3f8c89c866f242944e602f8fdb245202249158f67037a1eb444587ef0d2a0dac90b8f9b103e1e9c45f883d22723202908c59f0a7e48d289ccfdb0cfe08b41b5845904ca48447d49139246d484690882dd1fbe145478452379fc210ec1db870f246b11bc912522b80be48a404487ad11161fbc34a836b242e3e6c33f922b1fc61d0489c8fe0a4671b6c7ef522f8cfe1a4290bc2290cee096234ac05f245202243d7882b10a2116434a8f6723be3f8c91792168d2b1e9c45f889b0f4a22f434a52318cfe444290bd2171f351a5634a8fe30ce608ec9178f9a8d2b116433d922b0b063e6c39e82290cee1bdc3108695242948be33f922d845a099a915c67f045a0e5c133522980664892913c4330c0a1de2912c4a11f89462611481bd06de462404652178cf6485a911c2c304ad48863b78fdea43f116439e876f0ad23f7c3378484a43b1164114867704b212141b585690e7946968d28484a4370af408552178cee08a422c87a70f5e1eb445f882b1116226c42887ef090a095c2b482bd242d486642791ff04ad485e39e86350dee1b6c31086951fbd48567ef92138ede3f92908c2df2275483e219920d8c0a081a905c55f02d50a4e151829307d9482687f8848a40f003400c92058ac20d540b751cb845206ec1b7818723960962901c4491fc9480639e8681229147fe44587eea3fb115c36e8fdf1fca47fc3f8882b10a2477c8fe51ffa3ca47f63b78fe2a3f700cc23651f98afa15ec2e451c1854647028fbc2c504ad47d6114866d0c4147ce3af91f18d8647be31a871ea3db1bec330863ea3d7016478451e188ae01a42b7818ba3be47840c551e980b6062c002808aa3cf06e404551e586ee019a8f1c459090a06248f0c3691099477e339856f0909477644587ac8077089c01d51db8e3e0c8c36540678452019a8ecc42721bd475e3f591d5915e1efa8e9c011001a069a8e8c00d0351473e1148257230e022a033c66d00ce09628e6c18b23971fb41b4c8a10f910d961b483db06c943f603f90fca39310b43bc41af8082027400b80d8835706bc00c81aa8e4f08ac02582448e4704dc0b446cb8e4e189c39146c78d96189436351c78a52178c27e51c591921fde45587f69a671c343878d32a38709b416848c385a2230c46287fca383029c06a4269885610bc13451bf8c7a00a28dec137035146ee45e8847233908de1138037051208da8dcc13702dd46de3028208a36b1bec392501fa042408c36e901ea2cf0f5c8b388c0a1a3079486885c8a3671a2413451b188be17842f18478a35f101c213845090530f5c41c8828902b22dc40a51ad814e035a8d5c1e901ad46a611782750051469e3b78706a34b22d40464c8180be32028d1c0ab097d0dc61b88258a343108c225519f8cee467622c8482a3370c7c1f65199839e06a28cbc1d502d546561ef83eb0561464e028816aa32308b4342863e9ffb017402f8ffca31f1dd41f6518984b2461e44c87a4a2fb04fc2bd853ca2f71a140388264a2d70b0c5435163a2c62a4c3858a90a2c71c343878ab0a2bf02243efc7df213f22fc3d34805915e2012719c7730b91229e11d88a70111219e8bb8866990311642418c61811222d642388a7917a1e92437ca3b0422294a3dbc019003e040a3cdc52314e11e662a58791918e1bce45b886e89d71d3484f423b88b208a43f3884704b21cc424240cb8cb61d7c36086c30982032c277876f0eea13ac0f286f30f321e0c2ae87270e3e18bc11d8d930dde1e446c6423b87be0fac11d87430f360ac41a98e330dde386a3cdc1e50f231b6c1828a3b14da083c529423b865609f473386ef1c560a84701803704761f843c887b7018a1b6c05082e31b691e6632d875f0d821b0c06584ef0eea13ac1ef83eb07d21e1c3cd879918c2112c150835f0aca45ea379c4ef0ebe196c379879b88e21c9a379c65b0de631e46ca46f383d2079c3af865b0d4e1bcc3cd8787094237ec150912906a60d747118e351b8645ac2ce843b03d62afa3cdc40b07d6)) (q (ReplayFast.packedGroup 6 0x3f8c114866d00ba09643f49283917e20f48fdc189091a4a0c7e284c108ae19148fd5295891a3f1289bc1890cda1eb444587ef236244da948d1cd1f7607540ab8ea5122a4a44949c05d00b63e6c7b3838721f94a467528157239a3eec0ea8189091a3f140198645122e0bdc04587a7117e20f423684c125063f8c34391b1024e288a942c66d244547360ab8189247247340ab84611d4a0bdc942807d026e46f40e28915144604a409380f3009200a2942c15703120bdc3a18fe30d0e46c494251cd82ae3a940c482f703923d9c94291cd236248e62bf928ea39b016c333868b23123e6a8d8c079222944de9118f0882af3a947e6805f031219ac22c929302ae3e6c8d88fbb226e15a4242884f108e473444588bd0fde1e9490b836b078a06e47b385831fc61cfc7f08355251544de8d88fbb02ae3e6c7e692931d4a48e47b39291247e48e47b391b11f763f3494981890d1a37dc09b84af0abe01440b783551fc244dc39f8fe2a26f0e2c7ed83c7035a109403a9136a5230004114805f031219ac17b87ad0f4a222c45e87ef0476485c12b92231fc60dac1628f091fb60f141e38fdf03fe10143b78450a473055c7cd8fcd1d4a017c901d24d252146c60c4868d095e06243a287431fc23f8c7f286610aba44e491a4157831208b494a8fbb02ae3d9c03d838704ce1a14901415783123f3433584591d4a017c0ab8569090a06e48e647018d1248e20abd2951f763f3475281890d1a1c047b38157095d1c0675281b9252a3eec7e692931d4a017c0c484590d1a47348ef84af1fc61a241c483c5078e1f9439e84050c4e1c0c38091b106cd4a567e68ea5252a3d9c0e2805f031247343a287431fc23f8c7f286fb0d120e5c90f529580be11640de91cd23be4a42949cea500be06cc8e681890cd6116424292291f76073c7b3856f252348947f1528f8e863f8a912d225031148a60c4874324514a2e797802f0f8706fc045415782ae0e1c0e7807b2515055e22f805f031219ac22c8387039e01ec6fb91cd090a15a40d681ab003e00440958137027a04fc0fa8f2f005e022c3d387a9117e22bc3e187db02ae167c30385ff044607ac76b8fe50c26172426e84bf0c4a11e20abc1891bee14fc238815702b207ac1958ed70786037421286eb080e3f7414d83eca51706b409b923ea507062439f86eb0dca3f947f08fdd1fbe4a0632d92618d3246de3af86c0a36306243358459239a12142b4845f1bee07548db80510b3e11e42fe91b10b92136c91ac6eb1fb948a67f192259fca48463b792038dca3f7a8e6c847117a1e9400051b788b214fc2af92251f8a00cc921846e8aab15542e451a383ea06a23ddc8bd0f75208602f81b7025a20827edc1cf24c120861bb856f239a485a34ac5fd0c2d195e0048186869b233c41083d683133f6c24b8fdb095a0622170c4a31f8906267ed869525023a940c48f9b1f9a19dc941928b0cae3ea4170807500ae003400c81bf1e5e0d3490151378b0646dc0d5434d86d60e0c1be834d077205a21a6cf090cee08a46fb83c9069a0fb489b825b0fe220ac428878d1fbe19e416c86a10db544de6fb82bd06260c3414981208caf01d47848057246a488a170d28b00ea3c2494181891f363a949408057003a3f349148087245219dc22c87a70f5e1eb445f882b111620f442887ef0f1a12147ef85690cf2488c7d486910c82189c31286570ca6484436d8fc51fba17f417091a3226e1de2911c22924454a2e7528f6703724a2a946c0011d494a2e752922903123d9c7e68f9b0cee116402b80870f5e1eb4415888b10a21fbc8ef84851fc615a490b836b0da94a0e94081cf1f9a06247cd8ea52502015c941528988920c4a941c1b324524a0c04546d58cf61b52941c1d51e5e48a47b3867708b21e9c3d787ad117e20ac445883d10a21fbc8ef84851fc615a433d921706d61f947f084a125063f120c4cea52502015c03d8077251206221a1c51524de1e320c4c07b1ece06e4940922900ee3c2403d8f670cfe3f3402b801b08b237dc04387af105621448ef878d1fc63f7c1c483c5078e098c202842305ce0fb41a183231e5e1cf42b48188a5133c247b38ea525123f320c4c02f025a06240435289836619fc91481d51e5e04b404381890ad215bc7f183890da94a062568fcd1d4a3eec02b928100f601d47cd8f092452071433b8459239e022c15e82cd0f5e1eb47ef882b111619e442887ef090a0dc490b85691fc60dac36d86350e794a069148fbb00ae3d9c94092891f354a060de9280a5133eec7b381bd2452116402b80771e12021c3d7882b10a2477c3c692151fc51f1e329808e8f1b19bc28a919c83131e9445e87c70f5e20ac42887a7117e1e3422c84850312120430f80e500154a1e0748c8086e718d436d418b8ade0dcc0c552859ece3c240fb8df71f52049c21d8a5314da109410152838c9a152423752818116461c93e527f8cee462293ec36f242d49ee021809ca4f307dc7845277836a3cba34acfdb0d2a12b475252758caa31e2939c06b0232044c76b8f09014214541669271a33a49be077926da3aa212a935c69124d3189436d46d58daa1cf2933c2bd061d499645e87c6a4c70dbc12c52258abe15849128fc4a4c3160c1c581aaa4bf0e2c1e3525d869a0d0c1f6437184520dc292dd0bb062949661aa816ca207440c23752578e06) (ReplayFast.packedGroup 6 0x120c45f872b113620f4349c6931fc91eb60ab818b03ae01c437b8fe3045a3cbc0c48fcd0cd637dc39f8fe109463f142be8f67025a15bc8f191e106d609841e283c7080a0d1421183ed05ca49e22bec15700e21bdc0eb822d1f9a0e1c13082670d0a3f7c2a2857d227d151615e8157035606b40fa8011013a03ec784878d0a2a212c8ea80f084131a0434c863e83173eec79781891f9a19ac6fc8df503163d9c3d68fc50c8a207c7cd82290e863f8c2c18483242a0964340836b1fbe1b941048fa8890700f422c87e90fe222fc415883d10a2120a104c1890e8a3f8437d8fe50b06055c0e6806f1bee06ac89c81ad0ede18cc311813d08661dc47ef82090dba3f7416b9165088e0fb2241c46d08de121424185450a8217dc25985b510ee15d240fc15703163d9c0c4806f1f761f9c94747ed82320a4c0d747e7845a0e5c88e47ad8946055a0c5cfbb1e5e3f340ab812d03163f8c3d68f9b00e21f9c3e4cfcd0d121f220c5c45903151f26116826704ca0dac16e91cd1e1221340fb88a10f92061a3f3cfbb24523ea2134c22d04d2080a3d6c18908b2055c9268c5d0e8a3f8c3f48fe1117e128c41e8fc50c8a00f48fe846f1fba14fc89b8fe4871308b41c4868904c51c06116826704ca0dec16a46f7845a1c022bfc8c510d9055e0c48ea50dee15a4423857f1fc616047b387431f76055c7d48df70e7e3f947f087ad1f3647941bb87e70fda22f445087a50f9206e48f447ad889208b403f868b21fa09941bd82d5069e1d8c1e4858f0d951bde4238ea5103e47ec3d686f71ece207c752818923d63f8c39f8fe12516073c8f9c56124b147ae3d688470dee3d9c03e881f1d4a0e2c90c91ea8f5b211c37b8f6700fa207c75281890f4e1eb48f988bf11163e6c44d883d0fde08a4336825906d6071c797802f24823f8c0c4872d0e7e3f947f092950d27062422b864508da188426086930d523f74923c65b236d490603e81c71e5e062434387e5091a3f847e28643247f15248fac45708dd1bde75286f7037247aa37bc84703121e9c3d688bf1116226c3f791f31f3608a433691e504ae019c7f1836b0d0e1f9439e8fe10dee190c9098fdf0da247d422b9294a3e71e9c45f883d103e211c0ab8fa91d4a06246fb822d00fe1a2c87e8265091a0e241bd82df05aa3f147f18fdf08ae1914019846f0a7e1b7439f8fdd1fca3f8432d82a523e5207e0c48fbb251e055c7d48ea5103e017402d80591f363d9c78482dd2365207e40f8ea5038a47ae4238ea5011600cc94a481f82ae3ea47528189103e017402d80591f363d9c78482dd23d5207e42381890f5a222c3f7881f251e1a1c90ac1892272484c1b583971fbe3e6c33491a58452096240fc8471d4a3d9c0de881e98bb08a43369262903f1eb4445881f03121d143a18fe11fc63f9434386fb2272484c1b58fdf0dba3f7432d924a908f3a947e6805f242a0624335845918ba15a42428847117a1e9491f884f11161fbc0ab8fa9234a160c9468fe30e7e3f847f2844925063e6c114825906d649041e151a59ece3a947e68c5d0ad206e48d242d78d3a0b5a8d2c1890cd61164752805f234948fe0d981d5248d44c620683ec98bb3f3490a923f1ece073c62e8fe31d4a017c0c4866b02ae3ea4346873f1fca3f8422492831f3608ec45e87a5251a06fc7978355026e158489884aea5070e1c1e3523f98ba3f8c7e692151d4a017c22c91df0ade211c45e87a50372022c579802f03aa3cba62ecfcd18ba484c90a8fdb0716181421981cf02ae3ea43bd923988920f1a90cc1c7247d31d6114878d059a486262ec1571f523f3490a8c5d1f363d9c75281b918ea4a3291acfdd0dba488263ac2291d4a017c0c4866b08b21ebc3d6882b111621443f7848304ae484c91c4c5d9ece3f346fb822d07121a241338263086201dc16f8f091fbe145463a8c5d030a080c5f9521583123eec90a8f9b246a3d9c9418583251d4a0e90a8f9b1f763a9402f92930f5a4a0c4458fe30fde0dc2949cfbb1d4a071494652838452062433584590f5e1eb4415888b10a21fbc241825904ae0dac94152918d0248da941d1390d0248e63698fdea46b3a9402f81890cd6462290acfbb03124a3c0c4866b08b23a9402f92150ad2121442388bd0f4a3eec2c18f67037a000290acfbb031248547b39235251d48567dd8ea5031206f49478ea500be055c7d4921510561ebc00052158d1208b442891cd04ca01dc784878d242948d634491f7872e44e28f5d28f236701ec11683972365473616e82df1e121e347ef513983121d1439e86fb1fc144de32d9138891308a48fb415782ae3a948e68f2f005e12247dd91fb226e15fc2c08fe31ece06dc8f5808aa26f3a940ab91cd1e5e12247dd802f037e44da8fdc05d252608b47cd51eba5061e9a89bc1571d4a47ac48a9293011644dc3d392831fc544de89b808aa3d7055c75281cf1ece016c00087a7117e20f489b91fb1fc544de34391371f3608b41c490fc8913062491c81c309123d9c00092911fc61a1c91a91b123d54a463a18188a46b1a1c89b8f9b045a0e5c87e448983124a3c0e1802f00b6022c2308687226e3e6c03f848890ef21dc45b8882a39b055c8e68fbb252206242bf8fe30e7e16347f08fe506aa1b2c3af9234a52347347dd81d502ae3a940c4929103723d9c03e8137035a0dac1c3838b1f36))) (q (q (ReplayFast.packedGroup 6 0x1d343ad40a59072029240dc83910351f4641c87d0904b22544124789912a1e22431c8951125216644a88629057225442c479590561e523d7c82b0f5d1e4e4458792909f222c42748579156215a405c8b71015208e46288228f6323143d84855918a215237cc8cf0df11a5e4678696904f233c4134811919e2042434c8af10d11f6e45787da8f6b22fc3da400b917a002a37cc8ad0df11a5e44f86968c43227431045b5911216d243fc8830b6921b644285b4904f21fc2da4825910e16d2411c8810b690f5e41383d68f6720941eb47b190460f5a052c7b301491e263d880a480171e2400547938f26002a3cac795001521063af865b23e120f633b806b0fdb141c8ce478d80ca1e323f3c1d5240d1f2603592168f7f08b48bd42378c9608da3dcc46522f91e5e035919e8ec3108c8a0472d80f644420a1c1e7028509ee117827a84cb08b41324263845a098a25fc463097d0936115824c849708ac12542478456091a124c22b04910986116826088f3117c23c432984620ca229ec4650a7909161158244840b0794102420b83ca082a101c1e5040515f620190aa88db01ec3f342eb80f648c216bc22f05ad0b9603b9252840310b48a941cb8bd643620c5c06500d63bfa0c4c1cb08da3f340c4806b1f3608b40328f0902ae062c0378df7040215f47dd838704c203ec17582e522360fb41e28405078d15f60c5846d1f9a062403587ed1f351516014863104c9120e11681ab01f60982100c46d1f9a06240358f9b02ae062c03787e703960194784809d001e040c082820105de44fa0e5c46d1f9a06240358f9b0316055c0e587ed1f7511be0c6802888db12640ab43838f7620ea1adc11901390b860798028857707d407842b5856a0f7415d418b8316055c7b3806909323f32133c5b507ae21b4443423b855e0fb20c5c157093206262418fbb06b6062c0d981891f9a19ac22c81571bee0b843e48f2f04763ea42518fc5007a11bc7f1873f04ce3f947f08f9b08920f1c1e4838306fa0d3c1f685450232044c9398ed71e123f7c0f580a105b21a8418680cb04fa3f74060872d0f721e5c236454589063eec0c581b306b608ec7d48fe508920f241e3837d07061efa237c38b1fb60f1c30292130892451a11dc35b09063eec3e48f2f05c206247e6866b08b2055c9128fe30e7e3f947f084a31f8a00f41338f9b0dca08ec7ef88bd107611b437584c125023f721a2c6990d81099e1ad84831f761f24797815703121cfc7f084a31f8a00f47f282e100de062c0d98fcd08b237dc1168841070e21241e383c504c2099c45f843f088a0d1431786310c4618b4342883d07da3f7c237846d04f2151429f84c10e3e12fc3b091f889070d6c0ba818b03123f3433581571bf237d43a183ad05c2128c7e287ed1f3615f490b84831e5d1fb63f6818886b7062c7b3835b24ed226e904919c86b722847d481571ece062c0d981891f9a19ac1ad8f9b0afa3eec9268fe31fca11241e383c9063e0e143df927324411efe6fb889a86b722847d4815700863d9c0c581b31f9a08b4038835b10960274457811902261efc76b8f09014207dc07580ed057a14548bd8fde91433d9c4508f9b24063f32450c157031606cc0c488a11f760e547f1873f23e63f82450c1890e8a1d0c3758fe11fc63f947ee8561226d0d6e7e6835b10823eea44dc31321720c5243bc429217521b644a88268d2701c4116917b0d0a0b9c1768692908f0cac0b7484182ae0e547f18071045a062c0d981891f9a19ac22c848523be15a47b3838704ce098434285451fbd0e5603886f68317062c0ab81d31f9a0e547cd857d1f761f247b3924d1fc63f949128fa908920f1c1e483851bee210492d831290833d9c0ab8df702263c24101881f83ee2b323f8c82b0fe11f260ab81d3008606240378137240a3f8439f8fe30716160c0e3457d83121d143a18fe11fc63f942b0913724690e560ab818b03a6010c7e6818900e215f47b383951f761bdc7f184a30e7e3f147f0856106aa0f140b7836b025647821cac57d1ece055c038822d03160b840e981891f9a11643a287431fc23f8c7f284a30ac21a247e2835b109222fc41e91371fba1bac7d487c904ce00141ca838f0e5a11b21adc1890e863f8c34487451fc21bec2b08fe502ae01c411681d30cd611646fb8485243e15a41ca838f0b3e1dbc3bf8fdf21961e341ad8f0907da0b94132457d831215f47dd87ed8e863f8c344858323ed1eb625d84f88d27099c1bd83ec85c3055c0c4864505c10dfe0f580c284b307ac0aa418b83161eb47cd81891f9a116412c8f670d263f8439f8fe31fca0dfc9088fa886ff3f840ab81d71e5e11241e383c906fe0d9c17081890c8600f42a4910324a91f1608981028e5b055c6fb84c109a61fb476b4693a4063ea49268fe30df6055c0c484a31f8a47f47ee865b247509660ab81d71e5e11640c4806f09463f14322803d04b23f8439f85491fc611bc1c5858310820f140d688a1065604ac3e242599e5e055c2518fc5007a06240eb82290cd6116412c84851092213c45f888b113620f43f7921702ae128c7e28af30b063f8c396869284b3055c2518fc5007a0624322806f03ae11642b4825906d61cc41e283c7035a3f8c195812b0df648042cf853f220909660ba8229031219ac12c815709463f1401e81890c8a19ac6fc8df50fd2) (ReplayFast.packedGroup 6 0x3c1c782818b06de140408c835b00de3bec52f8f03070a3c242848ef90fce3c4439f81348a1306d451143858f2e21443f883848a033b047e6883b113245dc3cb8f0907063c0c1c2d1a51e2a0dac91c43838e8604d21b7c1cd03a6075c77d8ef922a63c0a0f6cadf1666083c56341359fa23c4a099c6e31e1d00d62568189006a04cc283806506de04d47ce90bd0cd6128c8ce8f971092212c1c190ff23aa3b34076811900061bf426084cb035e0a9c7cf413580ca0624283883d1092212c87f91d5094604d47e390bf01e203b48f482bd059a000c08c8fe9239e07b429f8fe70b3e132c3038f6a826b128c0c4883d10a21fc442591d5109243fc032850708f60e143228fcd026a046476481f701da000c8fa853f0b3e181c86c8fdd17ee05f48be4135831220f442490ff08f6141c032884b23aa21443f884a3070a19142808509026a07dc076800323ea14fc2cf90d914a504d687e8135000603bc15e92891edd04d609a84cb0df9142641e884b23aa212487f80650a0e3b447b080f101da0af400186fd03da132c7df45019fba0eb451143859ec644740fb8c5d023203c47db82bd25123f2a1b7c50701360dbc85e913c86df026c0d980650a0e11ec41e8849109a43fc1b484a303a6075c2ce83850a023da485f8f311f7a04b41b781868a0314048a5913c8a033c8401e86fd0a4a29da1c2d1111ec504ce01a81891f863e64031889b09323f3c6f78df31eca07dc1c285010a1243540998ed5008204641ad8019118a3cb452f8fb9115a3f9252fc1bb144523167b281b5025a288446282031f723f642179288826707dc0318132870b3d940fb818907063b54020811906b6459451880191f7206d479688ad1faa1cfc7eb8fd908920f1c1c2820314bd226e01a818900c612640e981d71f9e3d94796914b1f7204b44624035831201bc0e6835b239a141c0328ed3006a3e7444d8ecc806b119c03281890a0e1164037835b045219dc41e88491096214487f91d50fe2478c01a8645234603b40788003059a1bf48fa8edd099614fc76d859f1f363b0c2a48ee301963b7a769ced309463e5a769c0650a0e1164037835b045219dc41e8849109621448ea87f123c6128c7698035228547368e68f9989323e628e6cfc308ce073403784991f9e473476a4fc389323f0a8f4d0bf1db2450e05080eca157141c5384f6b8f2e219c2934f2b8a7e05aa133c64118f107be21683ec83db0a9c187413582323d8c7b586fd054e13040d74035a1fe018c11481f5035206ac8de812b06d6096c071878f006a3b4c01e8ec2806b3f3401a8f2a826702847e690ab107620fc09a81330f76442c075914305960b240f681ef04cd42ae22b8063045242aa1c1c0a107063f328f1c06f06b63b6405080ed03ea06a48de812b1e6200d43ca437d86fa06b28d1c45701423f3401c91a3107547863419114a3471eec00580ed0256468a7d4c0631f513f0e2518fc2a3bf01847d38895116e47848ef8faea3c3018c7eb8fa91f65477e3b78fb4a3af06043c74fd18ede3c5206cc4c101b1213e219860521411fa63f487ef21fe213c41e8fc31e5a191401e87430dd247d47eb87451fb23f4429f91371fa9473e23591f50982132c3208fe7054e023a8e6c229239e473422b8fc2a39b0284031917b239e3f0c01c91cc913b1a6444e51cf80c60284283883d1fba212c1b591d5035607d407651cd9f9a20ec44c800b234a04ac1b581aca157028401c90aa9da33ef4768889b1f6d3f3601c8fcca3971bbc7af51c18c9a47d27e2c0651f8a45047d1519f8dde06227aecf650a0e3d728becacd21b22bd22dfc5bf0c2d45ee33686771f9d45960dd8a30a2a701a462e91410fd243fc2518f05007a148437e5151840610ac2178260a29b10941014f5d9eba018c7b28fc51ebd452e7b090bd06de42fc85e866d00c646943f7884f107a07dc7b2514186de3f7289ec20514bd44e630d9178a15742ac7e6511d80c23b4c7e38fc3014219ac0fb8507233a49b4076511b8c3245e2888cf9700c63cac7e38fb7025a07dc4625105807219ac7e69209090908163028204913700e47e6866b1135440e0388df8a1fb3b247b48f651ec619ac28380650072226c7e650ed8e863db286cc5ff0409435628585071fa5432e6f885c8a17f07dc7b450bd83ee3d727b0c1f71ec142ee2669178a157002c41d4383870603b27f2cfd51fb21cfc3b78fd69fc7018c9424fe18cda095a7efc6ef0dce3fa27eec79723fe1f227e6c4cd0df93f1633b82c31d4b3a943cb4fbb8dde1bb47f34f2783163ca477c8f271f5320f433b82c31d493e6e09b91bd035a3d9e2158f2f8bfe4282784c5070a0a3c3a76bc0ef23ae095a752c8510fe2095a6fcc2df1bef1a141324df59f4e1bbc7e74c7586d606aa570cb3515c2083c56448cf80d64872241c07b0905231633691ca917f01748e748bd8e9a452a134c1e504d122de3378c7481971a6406548af880242fa1adc04106b522b60ea92049157016494248a180ba488a44fc10f2381227622f91ec912b01ac926489388b2477a445c06b24f92226113913c910f1d348a84885a29a45223aec74d0eb908e6113823883e707740f9446b88ae11aa441c3a321a907f60ef81fc84b708a412d425584520952242c4590909095e114825691031d3485e48398e9a43b23acc74d0eb1120622c84808eb7)) (q (ReplayFast.packedGroup 6 0x3b64846811d1d7a39fc31186591fe600c477c90690e0240147838f1f021e0c52380c07f0e013b6608e8ebd1e023b647f980311dfd3c1e338805d1e0b0b34781c089230e095a780c02b1dff3be477dc49720d13be6846811d1d7a19bc771c50519013b8612b900487830dac1e04edfa47e424276ec49f20bd3b6e08e8ebd037a06dc82883511ead3b6614e834b04893b5634582649da70a441f64ed185d63e3c172867f211a39fc380807f20d231d478f811d1d7a22d602c88b498eb04740dc8ebc909b19649174727909a0a7c12487270c4618941a0870105aa005c131827b07020fb245ac78d116a021a426c34b18e9047608e9037095212b44264ecd806e0a048b94ec9807a0cd411c4ec38de621fa760c663049537de06882e08caf1964124406180c21eec932865701d537d642282db047137ce322905e98eb0aa4122489b8ca245cc87991f4909b42143a0c6ef20ed13de33f865906d348b4132824b10ee09221adc665049506be203844b07c60ada0c3c49520d104760d790052206423403884f71e3e126483480650f1a145442591d5023a3bd405084a90e8241da08ec4a9035e4014038835b113604740e68f8e823b13dc78f81af200a440c846849920d21e344268369023a3d5c0968186913741dc0d7900500e2440c846836b245a19fc423c6e32109061e0d9806503ee061a409c29f04911f0677a915d1ead1efe2249094835f13dc78f811d1eae128c24c84a9095a417c8349077210a00f4283883d109243fc89086fd1f9a130477a81190f7e1f040d747e784723fca3e0c1d7039a41448a08f8e8f7f09f414f88891fe5074e3a29050823b047424c9068823b13dc78f81d3023a046483b8ef50f82401488187bf0f1a42323e0c1d3023a41dc27b8f1f02323bd441e87bf909243fc25184ad20be3f3484241d383a6010c3e087bf20091f06038809c8f7f12b484284a920ee13dc78f80650cd6141c8ce88510fe21efc0378f8f18ba4144032866b233a21443f88257057a4a2484a47bf83a649ea3a0c0ef057a1b8c89d90848e5f1b8c84644f789ee128c82f4509889209f418a44f789ee12b484244f78a1213dc25490768d3b185484a45098952142483b46938e8a42422adc29f01a9155617181048a1301b437790370dc6423427ec2e3247913de28e84671dea0b8426686ef206e044c537446d807e47d411c853f108d0e3e24983838dc641da1b7c7a70f4a448444c823922e6095c8d283f9066209b420d87b1069f204c1bc42e189ee16e427e42bb8cee01ac16285051d490a4e33b806b1132493c12b4135826e0b848de413385de37da01ac55b0aa900160c48035000a04d46d084ad1e160a4c78183951e261cfc7888f15069e1a4c0994293800a12b47858189026612b41c18f0a826b026c002836f1e0e12b40eb8f0b1e060e0c0c48f0914e103c61de844a81530a6c34e80a881b301943c682c724dd027e18f835e800b12b40c48035000a0e5444d80650a0e01c40eb809f01b21a143df922d057a0e1c6f980f1233a1204335872f1fd903c6283884b23aa04d414940d98312019428380d91f663fd43c682c71096475407881351ed9036603285070ce6467442591d501e2454406c8f5f05271bbc7b4409f800a075c2518035072a062444d80711bf20d6c04f80650a0e11ec339919d10964754078915101b243f2078c38704c206ac15e82ba81b307dc2b78c34813f3fb43718ff4800b12b40c4889b00ca141c01a80710946027c06c8fbd1f8e3eac1498fed0d1211b4132922d1ed242fc15e836b037603c43de87c123aa43fc1b4884b030e46740958005025a186479891f50086074c79542938a12062206cc09f006a01c444d818905261bbc06c42938a0e0194335919d10964754344846d04ca0af409a91ca81b33e8c3a18fb2813f00d4038889b09460624032850708b237e404f8fc71fd21e34424884b10a243fc8ea8c7514e1027e032850708f601c4335919d1092212c87f91d50e821a242368265245a0af4214838f01de03c409a809f00061f9c87e8dcf0dfa010408c829301b11d0603285070e820d6c08c81cd227a07dc8768f608e8319ac8ce884921fe3b443a18fc91f9a3b82284c7410a1137ce0328fb31ebe04d493688929bdf219c8ce47638ec61b2a63ac09b023247a476c91e30072133489c4a5f858e2a1a456c62d0d81226e0c4889b0dde22b21a7c34f088a0f22462c6a1015302a413d413580c204d244dc89b115b12642568fce913700d4038818909323e9c6fc86e31fa50dbe01a8071222500d60c4836f006a3c0437786ed0dce3c2c78683851e1d0dbe0c4803506de3e543778f9d03121bb43738f9f070a3e821b7c4ad06dd1f9e0fb8f628a0319e491b436f8fce06247d487e7031200d423d836f1f56128c7d291df1eba01bc41e88510fe2212c8ea884921fe19dc03285070a020b347d786450dd23eb47da8fdd0d32226c1b5912b1e4d140628080f0913700f48bc91f5098215249238fb08fd319240508039050a031488691788fcf12b401a8189093237d2284cfeb1fde3eec0658fde8a0307d463a825a86df062404d90ab1f32075c01a84ad06dd0e163298c7886df06241b7847b0a0e3f140e68f5c86df018c0c48fc308ce12640e98fa722f63ee47e787e9244504d60fb80f0806b00d477f8189095a12642518f0b22f6) (q (ReplayFast.packedGroup 6 0x191c2b0832b06aa08e482887e3037a477404245619e3e098c81b884d1fe61d04393856102dd1d0608e8ebd00923bd427387e323ba0e3a393c01904d33e3c08e8ebd02121a1478f82690372207a34ec2630e8240da30fc11d1d7a19ac78f8c810a0e3b8a288c4c1113e02d484a850d8c2a047c29844e78c8e3b32240c66500a611e2221c6a104f50e4e8ce848101da187c8eb426382120b7c3428263210a31e4149d2690211098e78f8263023a3af402c838f1dea0a4c7f9838180620222149c10905be1a1408e8ebd1cfe0a7c025826504921c9c03d866520a23e3c82f81bd0066022a131c10905be1a1473f82931fe60994131800d0db610b431286a10492092c14e919a8527042416f811d1d7a1a1432380310f4e448411c832b05264144151909100763d5c08486db0ac20b5631a86250e490a4e3d39121023a3af4018888904fa042416f86851cfe098c1c0837b0db60c34350844307d9042608483931e3d04260848293210a423437190770dca40dc2868df282131a747c7908d05264214372903705aa401403d86e320ee047475e805900be3c7c83482dd022e042216ac11d1d7a423402e83151dea0f0478f8293210a0b547f986470dc641dc08b802d212a37cc3d387a522422264444823904fa139a1c9c293210a0c5477a908d023a3af41c786e30f4a41dc8bb8510871f00b402c808885ab1a747c7811d1d7a0c5477a802d211a0a4c8428e7f071e1e9c3d590ff103a1b9481b8f0720be19148fa853f1e56401403d8393009e3d5c2a490910cc63b4c1238725053a18bc37f82d504c93b4e0278f57023a3af473f832b047a0d4c1ac834920a20b540e18261061a0dac92443939e4e42443318f2721220a4c842908d0dca40dc79590050d3a3e3c03d8e7f04960d641a482d504c209241c98ed29e57423414990850dc641dc3729037071e0c5477a811d1d7a01741e0850d1e3d3c9e14990851e0e417c322811d1d7a0c5477a802d071e1e9c87f91f50a7e1a747c785490e8a3d5c82881d5026e0d440b74f07a11a0a4c84286e31dc7127483b438fa11a0a4c842811d1d7a37cc02f838f20d137ce08e8ebd062a3bd4397c02d01111a7608e8ebd062a3bd4016805b23ce0a4c842869d0e5e41da426c04f06ba3b023e1c35304951a761499085211a1b9481b87a522ee42342868f1f0a231e3424990688a1b1e9c87f81170d3a0a4c842850d093a37ca286c11d1d7a0c5477a802d0a62130424e917920bd0c561499085062a41a41c7908c8a1313048bc44e7a11a0a4c84286691fc2469415e83a7062211248284383823a06fc75e4315a11a0a4c8428669023a3af418a84e707063202273c5150a0a3c7c0889076862b0c54015804d0096012482f8ff31eae047475e805f09ce47743e144e78526421484690950dca40dc32287e31d9222242849050862b047475e908d0526421433483151e3e1454640908d052642141c1c84d07050c5608e8ebd062a41dc27380331e0d139e846811d1d7a017c14990850cd23b8c8ce85110a1a121418a9077016a39f474084e71eae06fc04587a721fe227c783d05f09c646b2273d08d05264214334811d1d7a017c77184850ad24674288850d062a41dc05a8e7d1d02139c2b0849d20be227c42287af011606cc34e859e913f191479044e7862a41dc1499085212242343728745206e4254828889f0c2a1124298878709ce1db2771c31520ee047475e805f10a21ebc044884d823a3af4423c03309ef127482f4315a11a211c149d08d1e0e41a41499037109a417c18a90050576127c83b4315909a417c8468f0720d219bc08e8ebd062a39fc03b84f71fe6127c0188ee320ed13de02984f6909b423478390690cde047475e805f052640dc73e8e8100663204044850d0a2214143d387a521fe448444c917709121214802884d1fe619447668f21a3ea45e42ea85331e2b135c42b886c9e273b8482f44898ce2122218ac3151e3d3c463d280889e1f047475e802b006200bc7f98f571e1b1964785c35104950c5608e83151d793c26250905e85470cdc1514f07852640dc84684950dce41da782c11d01123af276cc65122f10f06338802d1e090a8e327823885270a8c7f98f07023a3af41498ef5005a0f0484680890f4e43fc7708ed920bd3b8632890ba85473b8433e82a29e0f41dc24a82a3a0d24234337811d1d7a0a4c77a802d0782022464087a50a2a226478f82e505453b8632c86909db3123c8348ed18cde00b477146a589721a92752c31f07390f0608e8ebd00ba016480282e51e3d0a4e253829285471b4c7704293a0ee0a8c14983c120091c06247905e8783047475e82e51e3e0c5602c908d0942417c01980890f4a45dc3c68efa8527423408e8ebd00ba19c41498f1f0a160b3412b87eb23aa03bc0018f0685274234338829286170af47524293821e414408e8ebd038a029c08e8ebd00ba41448c480011f1e1e9403a82931df50a8e3df9077211a047475e8e7f06160a7c1518ff300620c54802867f05ca0bac3808f1f1f1e41a463a88b4862b047475e907706160a7c7f9803104fa423402e86710112047475e805d00621e9c3d29121113208d48d2832b07810c2e76c83151e023b4418590049e03047475e802b006209247f9430ba11a19c408e8ebd00ba3c1c78f810f06163bfe15e8f029df31fbc8ee8088862b) (ReplayFast.packedGroup 6 0x40140178f1f00b204bc04287a511321be4911825724ce40da37cc061200a187e33b85618cda1446834846d892e42121b7c2e721090db633280530491098e3d39121023a3af40178335007608e484286511db9061e89090ff023a3af401786450a2247d4126854906924242097c27d025e10d47ab811d1d7a039c82881c300c240140178f1f00b202143d48805030e40dc1618300830f3d5c08e8ebd005e039c828827d1e3e01640e180850f4e44840c38ff3053e1f0211ac11d1d7a3d5c0178061200a039c8288f1f00b2070c04287a522ee1e9c3da827d053e3bd405080c5099a417c0f8c83d091a41a20c3c335046904be7ab811d1d7a039c82881c3005e3c7c02c808700c240140c390850cda04bc83b8263206e3d5c08e8ebd01ce41440178f1f00b204243668e7d1d021e9c3d287b52242226401d8fe1234a3fcc15e82c905960db4188827d053e3bd405080c103e2438c3d94187825e41dc13190371eae047475e802f1e3e0dbc3d2889906260af40c3436f823a3af402c8f04830f0184802811d1d7a3c7c02c818704ad098e7ab811d1d7a039c82881c300c240140178f1f00b20dbc04290850f4a226491181878cee061a097c0e720a20184802811d1d7a3d5c0178f1f00b2070c04287a5025e42148bb8131907a3bea097c11d1d7a3d5c0178061200a039c8288f1f00b2070c04287a511320dbc7f09037057a0c4a073cf5704c6421403090050cda047475e83a1005e08a478f805902121b3474080890f4e1e9487f88991fc2469416482cb01ce41a42499077025e0dd4098848d20bd04c622b864523ea45e42a4854109861d1c45886970df21e2a097cf1f04c6421408e8ebd005e0164030900501121e9444c8fe104520e8433691a50596039c83481090d063e3c03e85812229039e017805901121e948bb87a708b23204242851301ce1e3c0968131025e0de41dbd0f50ae90dbe0309005023a3af40178f1f00b20d5e77c8fe284c7047475e802f1e3e016404487a522ee22643d38061200a047475e87231fe60e8401782291e3e016473e8e81092e41a422c8677107a1e5c12b907701ce1e3c096849f06de194482f4061823a3af478f80590212018484283b720a23c3c17592751f1e42441318f57036e0d5c327833b010a1f7c11c426380c242141db905105da098c7f942ed809e3c32131c061210a0edc8288f0f023a3af478f805922be04240309085076e414493a90910c9e0bac7c78f0f023a3af48b981b90dfe098c81b810905f62b9c1768061210a0edc82882eb1f1e1bfc78f8203103d0ede37f8061210a047475e8f1f00b21c9c7f980311e0a1e9c87f846d1f1e06f425083b720be0cac19a86511eae187c0b6446d823a3af40e28061210a047475e8263206e1c9c7f980311e3e016478287a722420a8c84890ff0dfe0edc19583351eae04dc2368ef5056a3b341408a250ca23b74091446d8ac2012482f865108d91d0630190a08e4f0184842872385ce042237fc061210a3c240d98061210a047475e8f1f00b2042401986ff21221934391905105ce3fcc04287a7224208e419d81d51ead1c8e08e8ebd0066042478287a722420a8c1ab46ff80c2421493a81088d3b049c06d461f823a3af4019853f23e9159637f83288ac301242b28170876f047475e803100b202143d391210f4a45dc11c86190ca2417c24f838da0ee047475e8059091e1fb483443579fe60b9e32c8c788553042438780e598f219548484061823a3af478f8263206e04243428e7f01ca06cc00087a70f4a1eac87f881d06ae099491682bd05da0b9c1b582a90d3a127482f864523ea14fc0308f8f0e5a0e3482883ed08760edc195870f212a1d8c848451182de3b247f9406183ee0182154c1090d0a047475e8e7f005600c40198ff320be199478082a904950d5e08e8ebd1e3e03940d980010f4a45dc02c807f20d219ac8ce850720ee211c78f807f20d219ac08e8ebd00b2098c07281b300021e948bb919d0a0e41dc28784850bee1e9c87f8e7d1d02187c82f86450a2245e21aac6150a610aa61328877245909a687f811d1d7a00b40b787b5048e092c13e80530182417c22b864523ea054c0a489a50f1d05be32086650cc63b7c82f40e5823a3af413181090d0a39fc0b78f5704d23fcc072807b0e5a0994916905105da0b9c1c681c307da047481b8a23023e10ec02582a915da101412240e5823a3af478f805902de3d5c01780890f4e04247c781b7025a244c48b878f15e203940738acd15ce0bb41014269823a3af478f805904c640dc0b78f57005e02243d3912102121a14323803b04722224828832b0e5a3e3c0db82fb15ce0f1412e826882df047475e8263206e3c7c084868500b239fc0b7807b026e099491682ed05ce0e1c1c683ed20a2074c7f980310c8e1d0404487a721fe448423682a30472417c848832b225d074e02783570e4505be08e8ebd1e3e01647c7835503a605bc015803100663fcc1ad905e82df047475e8f1f00b2098c81b8f8f06aa074c0b78ff30e8209a400c816882df047475e8f1f00b202243d390ff1f1e0d540e990910c86013c125866520be47d429f872702dd074e8488643065615843d391211be608e40e94df3a122047475e803103a73fcc1a881d28ac3047475e8089000200c476d8ff286ab3e3c08e8ebd1e3e01644268ff30062))))) (q (q (q (ReplayFast.packedGroup 6 0x3af4072900500ba00247f9803101121e9c87f8495091e3c4c83b416f823a3af4084800301ca401402e80091fe600c404487a7224204cc0b78ef51d9a139c3288701210905be0ac811d1d7a042400180e5200a01740048ff3006202243d3912121fe04cc03c80a7020a044483b86ef210a123c82f865123ea0aa411c4159823a3af4084800301ca401402e80091fe600c404487a5113204cc15e8fe108d904ce83481330212000c07290050cee047475e80091fe600c402e80e10d9a39f474080890f4e1e94890889922e608e43e4825707f20c6420d826d0f621ff417d82d0826700247f98647210a099c084412f8bfa1de2004c12f0212000c0729005001241a4341911502663d5c24b90850b2a163408e8ebd0b023e3c336805d231241441a8816c826704bc004906902121a0c88a811d1d7a124c2c085950b2241dc7c781b7231904ae0948a6e80130424004836e811715248e04009823a3af4084800301ca401402e813302b200247ab804f109a0d44848824b0c86199482f803301161e9c87f91f503aa1c3c574400982b204cc084800301ca401433b8459025e047475e805d1cfe00bc04587a70f4a449444c917704ae1e5c24282bd00120cac1a0834b212a1dd41f686a1015a09ec36d823d052e18c48d48ef502560962004c5f7023a3af401790ff02de042400180e5200a017407086cd1cfa3a0412580530096417c77a864523ea3f34134853300120b220acc10900060394802867720a2047475e813300ba05647ab802f01161d1484887a522ee1e5c44c87c90f4e43fc0b787a90fb622fc15e812f1cfe0eac84a877503a6041408581f5044a088429181eb20ee044477a41d3801e02b4893824a82b321343494133823a3af409981c520a104ce08e8ebd02660d440df8f56826706cc63a8f8f02660e0c7ab4133825e08ac001804f026e074c12582450c5200a48d480a7056e1efc1e4412f823a3af400180751f1e06e4001807500f241a408e8ebd0e464214097810901ca401433b8f8f00ba04cc83b82cb06a23d5c017808b0f4a226412b812d0f92106c08e8ebd00ba0d447ab802f01161e948bb87970a061e9c892835321220cac0ac854304dd0b2e099811d000601e4391800d04961994257426f823a3af433b845900ba08a400180e102121b3473e8e8106560d441a98f57212200bc04587a70f4a44943c7889922ee056412b87970dde151c13784ff05a2200c2da4133823a3af4001807920d21c8c842810901ca401433b845900ea3e3c02e80e10d9a39f4740851d02661fbc3e480010f4e1e948bb8797090a15b42b5818309ee0b2687f805d045200cc322878f23ea45e425b82938baa098e28c82358f3a21b2099c11d1d7a4774423808a825f042400180e5200a19dc7c7811d1d7a01748c4905081cb01dc099400381ca04bc0ea812f023a3af478f80590006417c01980890f4a22640309005046a488c8d2903706d6098c842864505261efc1e14293825e047475e8f1f00b2000c82f803301121e9c89080e506560d443f3426380c2401408e8ebd1e3e0164001905f006602243d28899046a46941b5812f0f4e448407282ed1fe60f14328832b047108d6097811d1d7a3c7c02c800320be00cc04487a72242039403090050c3219b484282ed1fe608e419583c5023a3af4001905f00663c7c02c808900c2401433690850cce1e9444c836b04aa0af41498690825f047475e8f1f00b2000c82f803301121e9444c8061200a04bc1b591a50f921582097c23504c60b2409790a10c0a04ba164c0e50392098e828811d1d7a3c7c02c800320be00cc04487a5113201848028f8f11163174288423582121dd484a412f81ca04dc08e8ebd1e3e0164001905f006602243d2917700c240140d381ab00fa15a483486770909000e0309005023a3af478f80591cfa3a0409784a1210a000c7f980311e0a07c632380310cda01643d387a522422264444823911563f848d2831907f20b241658187869a1fcc146400380c2401407284a1210a19b42af812f1dea047475e8f1f00b2120424684c109c641a483b883d0a0e212c4288c811ed647543d7800301da0854000415b865604c60ea816c825f0184802811d1d7a3c7c1c787a522ee12740f840e78c5e0dca072c061200a187c78f811d1d7a016403090051eae00bc0739051038604bc04287a522ee22643d39125244640dc0c39085046a417c072813120ed0396084811d1d7a070c017811b1dea07ac07285490672056a11acf5700c2401408e8ebd005e3c7c0739051025e01640e180850f4a22649119037030e421411a8ff30f4a45dc131838c846b047475e802f00b2070c04287a522ee08d41c6418780c240140739051023a3af478f80591eae00bc0e1812f010a1e9444c9223206e45dc3d3912100763fcc0c3905f046a07c60f89076846b047475e802f00b2070c04287a70f6a046c77a81eb0142030413e836c830f0184802811d1d7a039c8288f57005e3c7c02c81c3025e02143d28899244640dc8d282570f521f6c1d5818720ee046c2498ef520d207ac9438220830f039c828811d1d7a3d5c0178061200a3c7c02c81c3010a191484a87a721fe47d42a490910f4a2264890803b1fe605bc12b82bd244640dc0848e7f1f9a08d477a804b118a09340c38359231d04be7ab811d1d7a039c82881c300c2) (ReplayFast.packedGroup 6 0x36642e385bb16d23f2c6e3805109f6391c7e8c4d318853f2e0f58d9893ab042c89149cb85060f7c1f582b70b8e079c2dd81e92252013c27d86e11c8e36646e384d3050a15160f58b8485070f7c1f582b71fba3f2c1ef83eb056e079c1f281e91faa0a0c7e389cf0a8a0bcc1168029139627543708d9893ab134c7f649cb9b2e3f446fe45459f8e079c0f489cb13aa39e41628e11045a15124eac9cb03d2079408581e703d20b1c116802908be27527f6c45f0dc2391a7e3cfed1f8e365a141cfd51f960f7c1f582b70b8e079c1f285bb03d213ec22f8029045a0bcc7f582c713963fb41418d969fdb0a041428dfc858f3fb416382c31c253fb62e385c10b7617146d182c522453fae0f481e502153f567e583df07d60adc2e381e707ca16ec0f481e51c4a36347138deb1fda0a2427d845f005208b41798e0713960b340858da49f970f7c1f582b70b8e079c2dd81e91f9638946c68feb1bd60a247f68fd509f53fb66f5828903ce07a44e784d31faa38727f5c3df07d60adc7ee4fdf9c120b0c6d442839b16360c6c482c30506272a7eec1e703d23f7a7e5cfcb07be0fac15b81e703d23f7414182851fbe36227f3c6ed1b253f961f583e522d93bfe0f481e51dfe042a7efc249045618a40144fdd87be0fac15b8fd6939f079c0f489cf13a200a27eccfd9099e132c6c74fd99b26134c72049d583ca27544e8898301d236a42698d829faf079c0f4899f134200a27eac45f133e00a27e5c3df07d60adc0f381e91b2e3f2c014822b1bfa0a044cf4fcb87be0fac15b8fcb1c22365c0f481e508be11847228e53007219dc0358fd71bfa0a0432891731faa1f727ebc62904913f5644c92231fa7095c90d8db09f97079c0f4822d005218a47e58d971fa209246fe4fd1850226827e5c5bb0b8e117c27d8fcb050627447e88fc90c5231e27e8c62908be134c3758c791c853f2e314845f1f960a144e884d3049237b27e7c6eb1c853f2e1248d889f931bac6ca49cb83ce07a44e589c900513f1e1418d889f8b17a4206915a9f8720544184f9d843a087c50f41a3833e068c014435d86ba3e727dfc27905e93ef622f846309e53eee2e78c748e2b1c5438c863e9f7310ac30181a5040d3ede31786230e493ed6215819504053ece3ce88789f63180c0cb820694b729141088a5a9f2f1d347cb4fab8bae1c443ae879121913e8e34d84be9f431c348494e7d8bb60b2c73e4f9f905e10f27cdc3f305f23e6a7cec6630499221e2e78763110d3e6e136828c9f3314cc4134f97904a1d6a0cdc73b033516d641b85b49f1f0fcc17f843c9edb17942fe877f0c2d3dae21387831e613c262f28f089ed3174441c4f658812109c3c084509ec71c4419f4f61862e0fb23e0c783081217943b487c11ebb10243c282589eaf10243b54f31880a0efc2274f2d85f609b43578f2b817e0a32793c26d01d20b4248bc917118d066e0cd839c9e3f109c3c0844e9e2740343af90109e1f108c183844a9e1b197c1244ebd81d20e36168838d0a311f462118ebc88db0ffc23687110fa2233473e4f098f0a1daa783c5db0eb53c1613681869e030e1c03d91189df702fc63a4ef5a30a15f234ac7830d293b8e1a687f305151f663ec88009dbf0cc40f9433da1d20cf276ece7d21ca07ca26bc4d70b52183276dc8c90fee3a02769c5cd0c193b26204878109fd3af618390de9d0309b417d828c9cfb1ac42ed875c9be7176c4434c758966135a62ec70b0e8d269632d87250c6a1b1248bc6f30a9d244e3c9862081e3108407848c59196218c45fc5250c19222e06680c7005121c618f8362904b2094465486d8e62220a423d0d30eb1207e3d088708f7f1c443df43838bae1d1c1c18758903b10f485a875a89ab12cc26a480d86321efe1fe87be900701dc17a45378a6e050a3f6c25d01f20bc23f3c7d110e11f5e2fd80e903f91f3e15887cd8cbe092a3e0c5932292109c2fe87790d021f923dfc33f1016231c3ac44f7880e0c0c27b47b3896614623d5c077005109be313826e8f13101c2b0476391961d56431860c8e4f034415b47238bae20e2380c70b0ea91bfe3eb85188df317fc85446a1881213fa1ebc42f07ad1a4e20383090ac1190e1fe871102a60cfc406880b0f3e231c0f9875d016a1a9c15b461fa1d20cfa2b6c0b503e51586213878308a1154e2eb870b0eb1151e385857c86e7480434083728a87109c22745118de6152a27fc30709ef108c22844e38aa6172225bc17d06f1120618c834c88db0fe42ea80bf0873054c0f943d781f63cba1b7c4d706de07ca1c6c80310c90e0e8c188c686df215c3e643599056232a19cc4bf0b910b2e464885709ad0aa615882770d810a1e32d872104df18d4360426988420ee43e7425988420ef422742458ca23b320e9c1c31d921f7c000416f80ea428a0acc67704ad04e6392871f063e44c2099d15f1d99047609c8328814b12dc052878910ca16d41eb85190c1610e411240098c8e00c43d387a52242226444482391fc20fe41368008821300c48af84e6801319b402e8fe1048a4692001c00301c20424366811d1d7a39f474080e5200a01740048ff3006204cc03c80890f4e1e94890889902b205bc81b923d1dea074c842866d0c8e22247f091a504720a1c13f82458632106c110c2d10ffe1eca0e9c109000604cc0ac807902de40dc91e8ef5023a)) (q (ReplayFast.packedGroup 6 0x13046b48d7d0cbe46da270c037000e0fac0f383df03d244a415886e51af61a6432e86c509c23a3e3778d749d1b11d40144e0389c2023a6dacd9b1c060424372805d00b23a1c70b8ff31b693a2e74586850d02385a745ce870d12384a71ec05d011136de6db876f1b6912ae02f848487371dbc71e42a383ce013c0b5415b82b63a14745876f1d19056e32d815b1d0e4984747415b8cb61bec89b8e891c3204c634c91908077079c0f28581035100de2558e23006e38b40158d8d0b8e16ec0988047008a010c2548e1d1bd636ec71084f51f9a133442282db047200ec70d81d715de05345b941318956388c01b8e2d026200ac0038d6d054602241cd815b1c3538b632286471c3a014c6f5415b8f4e448487f802b1c5a38ac3f08fc71c3a056c0278dbb011638a437d83530e49056e0158deb00aa056c11c4fc78056014c0288deb1b7608e4195833b236a38a23f0d12121fe00ac29f91f51c3a014c6f587e1047138b63d390ff00561cfc7148e2d1f8e14fc2ae91f51c393f1e3af83eb07be21043658f01847a0ac21cdc7a7224243fc015839b1c3a19148fa853f1e021d0c7154f018e8a38a489b8e2c8737014c0288deb007636ea151c1e703ca017c02e805b1c3e381c6e9858103620e5c1c38e2b0e86386a098c0370056004c00a8d8d000e07a40f286410cba197c32d8e1d1bd638a47808d6d00aa04c429f816523ea21143d782db0546386c044805d00b60e6a098cd6d1bd63f1c3f1823905460cac0988e1a9f8f47744218ee11c42022402f84931c3d3c067148deb1c3a0f7c2dd83e90b8a010c6dd856706ce152419d8c54806f079c0f48fc7005218a40f481e71f8e00a42308e1f006e12ac711849d1c3a12a46b6805f0c8a363401c8f010a7e3fd48fa4f01806e12ac7118007093a38740f481e71f8e00a46ab8d8d1e0238a42308e1f095235b402f803903ce02243d390ff01161d146dd91971c353f1e01b8d8d07d60f7c11582b1133e253c05f88e10a5626c2780c71f1d9b1d7c7164d5783ce07a431d91be8fc3157c2ae8dbb067638a201bc007095607a40f387e1005218ac31c83df07d608ac1588ecd1c42388c371822b1bd608b47038d8d006e355c0ed84a31ada01744708089024603840044ecd8b8e16ec28647e19c4236342e385bb08be387427a84cd1365192633a80068a1b13d436244cf83ce07a492844ab800e36342568d6d0ca61a441f583e50cf219fc33e8e271c0e0bcc70f805d1fd6369405082cd06850e6e6e98f011c0d0dfe24b84a71c3e3b44710428383ce0f941f481e5035206c40e7839a800f0a0c0428e251b1a0dfc70e80531bd60a240238d6d005608dc3f087e32216477424e8e21099e0314003808886ff02146c68e250506192426984ab051237ac0278dbb008a35b40159179107e211488587af0a1a021c003837e8a1b013c6dd8045037e35b2255c5bb0b8e119c27d80851b1a38941ef83eb056e3f42042c28307be0fac15b85c70b7602146cb84ab09f639142868d79008a3f1c04b864b09523982325c4cd14f9040e0f481e5012e040a286c085050612ac6cb802b0c9639bc28687e98fd21b9473c47e99fd60bbc7ea8e108a1b021414184ab1c8a00ac6cb85bb0b8e13ec3258e6f010636c41c787a721fe3f34730850d1d05192e722864b1bfa196476687a511321fa424b8e531f9248bc7084fc983d2079433b88a11fa53b3604487e980be125c729464b848a1f8c8ee87e91cde192c729805f01111fa612287e323ba0e3c04486e51b62017473c8feb05de3842325c2450fc6210c77084951cc112ae6cb80471af2014c6fe802b09561e9c89084e7094239ba255c08900be1234729408585060f7c1f582b70b8e16ec042864b050a1fa402384fb012e3b342558fd914f912ae2558fce9d9b0a142698a7c9397028406247e9810a192c3f485c70b763b3423384d309f6272a766cd71093e1bac6bb49cb810a0f7c1f582b70c961fa414289cb023e29f24e5c1e517fe2e140f481030a5e41a23f4c28507be0fac15b85c70b7613e46ba84cf1d99192e6b086eb095a3652042c0851f9202143258d91092a3f9a325c085050600ac3758d9500be02243d390ff2242272c6c4864b0fd1272e01581e703d244a46c7864922f2129c7ec47e99f8e45cc6c442e780be07a40f2810b05de1fa46c5408593960a0c01583df07d60adc1738fed206e017c04286eb1b5e3fac1778e0f0fd319dc77f408580be1164142802b01421bac3f48e4300a601446fd8dc3044e08dc3ee87e10fc6002c88591dd0182051c0425037805640dc3758e50a06f0a142e385bb03d2079424584fb20a240dc08590ef05de14bc82f84d3170a2ffc834c2111941417e7218fd51c1141463f48fce900f477440350378dd636ba7f6c2e71fda133c3758e5c9fdb171c2dd84f9050a020c1ef83eb056e3b327eac05d0cda3bfa766c12914f90b9e141802b05ce192c7f68fd50056192c76687e122160a140998007018a133c7ec848f1c9d3fb6173864b1d9a1f8c8ee89cb050600ac0f481e5092a04cc1c7805f00ba36ac7f68e0aa00b45e47fad09f01110b9e14289cb07be0fac15b82e714ca49d41ef85bb0eda312437686ab031214ac62142e785ce272a7f9c1e903ca3fb6177810a8fd3134c3f44fd580be04ca7e5c38723a5272e14183df07d60adc4e586e11f8e) (q (ReplayFast.packedGroup 6 0x4ac2358ed1016e37fc3e3916f06ba186e6f4883d0cee3bfc6d0435d88be079c0f4822d1d1902de768845921fe09f401685c703ce16ec0f4912909ea1f1c72391790c361934742835d016e371a235d0ff050209f42e381e70b7607a46f8912909ea38fc22b91790c36193472b835d1b7e02de5b980b708d504ae123868b0b8e079c2dd81e900be37c489484f50255070e01b828104fa091c01d868b13961cbc02f805d00b6382c6f88dd91fba0bac0278e311b7e070c00049cb83ce07a46ca89cb05023f22235d0ff0f1e052423549cb9b2a35dc72e8e5103ce07a44e58fc99bf644a425749cb9f92017c01681e903ca3b4404481331ce21e9c30c87b5139636bc77f810b05de383a7e4c05f005a079c0f484cd1c8644a46fd81330c321484640468b848e00ec01b868b1cba3f243738e709f9300dc123803b0d1639746ca81e903ce11847e4822d005200ac2e385bb1faa13d472184cd048a37ec0278dc301ca048c0f58a469fab001c34c81e903ce11847e4822d00520fac1ef865d22520ac423a86c48d17001c3298fc90d161a427e8c6e71af53f3e3738e409f93125c7e44245848a43cc7704fc9848e00ec01b83eb03ce0f7c0f48d951aee3974707802d00ba3f247219129056237ec1408a65024604cc30c8efe9f93017401684cd01121e9c3d290ff113245e430c88a104ae3f646d74e779df21222123c493048d201e08f8a66848f00ec25380371b2a091c00383eb07ca39447e482bd05e60bd424e822d1ca235dc02f802d03ce07a47218d5501121e9c87f9121048a37ec32f8e771f9e38d40e2843b100e09f436386c50ebe18dc73980290116013c6e14fcf8b820f9437b877c9f9300ec25382471ce200dc6ca81e903ca03640858dae9d1319ec3be4e659b16384c70580d91b4538be1798fea9c0300b40198d8e900f000440383009baf327c5c1821117f936d688b86c29adf295c1088a3e9aab14ac8774821a14e095a123c007070a091a149c031005a3622123c0070526380c01d80371b2a35dc721802d048e37ec12286510fc64774099838f00ba36bc7f98e0e848f35dc12386670d061a147fe8e0f01121e9477f8354848f1a6432f82470d850d76027835c86ab22644508dae848f08ac1ef85bb07d217147ee8247002a1c5431f91a70ed10a4e003803b006e0fac1ef82b106aa0a4c6ca827d005a124c728805f1aaa199c26786810d0a013c73a8e0f1b8620840448ddd0f4a0a0c8bb8569095535562498e51005a1a642708e750ce6017c0f381e501121e943d49177100a1b6c44984ab057a37742b483010352073c21d8e3489c31dbc73b42938cf2001c1ef83eb05260ac21aac03b000e0f7c1f582b11aee19e4149c65f0d2103063728e46807700dc0f381e909c200ec6da91291ade00b40608d55115619ac02f8c8101121e9c3d290ff22ee12ac14986e5023e391c322917909820d5474442938bee14740ed80e10dca3574723864523ea45e429984c705253556249803a91571b9472a40c1807607a40f38db5225203046a884e1006e35bc01680070cbe35542498dd70cce1a14705805d1dfe02246d587a5113222aa6ebc6450d3200b436d876f1cb2375c3d390ff22f2130439f86c10ebe395a6ebc02d071e02246d5805d05de382a6aac4931cb535462498e3e8183138401d8db51ade00b40f481e7225219ac02f80890f4a45dc25585690182079c0f28e4d0ede392c3a188931c5e46646eb40c189c200dc01d8db51ade00b43358c8100be02243d29177095617dc3d488050f7622643d387b521fe001c34c86cd0cbe147432291f522f2175429984c1098e1b14360827d1aaa354405088ab0182380434286db057a0c0410780ea9c0338643b7875f1c2e1cfc70a4d5183b614646a882349aab1b340ed81e903ca03840858eff0a320bbc42e8d55104535be0f481e72252001c3538d8f006635bc6cc84931c023644335805f18c212aa700c0330a3a124c7008d909b6b00ec28e803709c2001c35383eb07be0ac43728db51b12366401884931b2219ac02f80890f4a45dc2558e011c0b363c701c65d1c05380602f866b1a9e076c64080890bee1e9c17390ff1b06143c44f4db5806e1b941ef83eb056200ec2708007005a124c7e7805f021202246ff8e050f4e43fc24e8ded0c8a47d429f88410ede380439f8db4807700dc01d86ef1b2500ee34681e703d23f4489484af0b8e16ec0f481e71fa244a427a80070cbe1384016803708c23f5434c86c100761e9c87f8fc90dde3904735808b0ebe39927ecc2bd1fd53f5601b8fd38dde1b947314fd1806e13847e88fcf1fa6139c37287e323ba1bbc01d8e629fa7467c01b4fd1805a07a40f2866b00be320408481891da2141c6ff8da11dfe042c1778de89f9f171c2e085bb0b8a432c08486e500ba016472a8e0b01ca36aa7e4c1e703d208ac8948029009e37047e68dbc807700b4000838f011206cc02e805b007637447f98d9e9f8f04a48774d6f8dca00da270c03709c21b946bd40d98142145406c44e1800e36042708d711ac200dc747869903d207942498d730cd61dbc6bf8fc71ade042c91b8d630d0a019444984851ace15a41414d6f9ade01ac0328d6b05de358a6b7c1e707be0f940f28893090a359c2b481a9039e07246b78d65089610ec0f58b709f8f00e4322884921fe44848bc84e70e7e) (ReplayFast.packedGroup 6 0x1fc6b582c307ca03841f582f10f2d238e34192368d1700dc345807b1ace03840f2811f22e1192613e86488f2f03840f2811f03ee295a345c47b01c235b401b83eb07ca35ac1788081058635840f2811f147e295c0f5820d1aca0724513464985023c346b442a383ca236c46f820f11dd040e52d8aa2807718a43158028806f00ec2548036816f08444e240378076040c116803703ce07a405b80450052079c0f289531302238c04d8919054626ec2c681a9137e05ec6ed42a38a7e053c1518dc0816f00dc05b4545899a00e414084a58ca2070e8b990f322f100de01b86ef000e040c2e385bb007608b44e584f503860e140728037094a0fac0f383df03d2390c266864908c200a40228043056237ec6e182810a8919266d781e703d239442838a03154e025c01444a58386001c25283851b2912963778036848f1b946cc41c3848e00dc0e18e630dca39720e1c03b020608b44e5800703ce07a40f284a50cbe011412584cf005248b423082690c921a2c26681c30f2d1a2e23081e50d161e5e4b4864b931a083c4f946498b8e16ec27a89b2894b00dc01d8103048e12942e385bb045a272c27a800707d60f7c15886490f2e192c7e78e468d1738fc2828e468c93079c0f480290c5218dc36244a584fa1a2c32484a48d1701147ee46498c9236543718d988c930a043738dfe894b364c1408188848f040c33f864883a308444fd418b82a23eaa081c4a521de062c1ef83eb0d160ac401d80370206124428689d48207129401d82470316171c2dd84f503a2079c0f48103135e00a24d0c1e5134114362e385c10b7617146c88281219512961ef83eb0d160ac4123803b006e001c1f282f1094a1434163850112b60a044e784e70fc6210c4ea8fcd1fbd27560238fd6939f36bc1618e0e92b737a41618da08a1b00dc25283e507d60bc40c583df0d160ac401d850d1392256c14080bf1be22774248916e8a1b00ec28689cb83ce07a422f80470051143612384a507d6062c1ef868b056200ec2e381e70b7607a427a81d113be00a2252c3e507d60bc40c5803b006e36446c58d83058611840f381e9094a268c01444a5812e299a0c5c247006e0fac1f284a505e2062c6c58d830a0e0b0c625418b87ca0fac25282f10b8e14341ef868b0562091c01d80370b76278427a89cb099a273c0c582810c97025c325418b9bd2062c6d086770a0e02841619270939f079c0f48029139e275450049e187ca0fac17881e703d2011c26780290c72268c36d82c693ab0a042838da0939737b46d48e090502141c1618c86894b14341ef83eb0d160ac4123803b006e001c2e385bb094a275427a89cb13bf025c51d8a6f017e29924e5c1e703d2272a4eac1e703d2011c4e5c02921de26be0f2809b134324544a7820d12f91f1e1f583e51c5d12966c587c722de1bbc2528d948f8f0aec6cc87c70f2f1bbc6ca450d87be0fac34582b1000e171c2dd845f0c5218dc286468b848e00ec01b80070b8e0fac0f383e50b7607a41159129008a13d4267802903a21a2c1788797134248dc16349a193be278426685071b511e5e6c58d830e5f141c16189e08d1707a40f3822b0076011401481e521de026c1aec9531302083448c42e7928225d4106899683a3118401d83df07ca07946c88e3f099a25944c481eb041a083c6df892f13de074422542478076001c0f383e503d2079405b822b0cbe0114014824b12a62604106820f1232437c4d740b79b2600ec01b83eb07be0ac40c482811fae010c6e081eb16d100ee01b83eb07ca07a40f282470d1602dc72782e71cc600ec1798e0d02160b140918dad0a2a2a1a01dc037048e00ec34589cb0cfe0b9c1f583e504ca3f1c17a42e7800e00dc01d82470d160e144e540b7816e0d74397852105cd070e0e18d908e5f079c0f4829322523802173c35d0d161cbc6c88037048e02dc26080070076272c32983df0b763204333866f0cee19cc6cc8d8b1b361a64173822d0ede1b0409188f502e51cbe01b803b048e1a2c4e580b7099a1cbc00380370dce0e14723472f86ba00b401b8247016e130401d868b1396001c1f581e707be07a489482b10f8e1b9c6ff8e5500be320430c813286bb02dc26080370076091c34589cb000e0fac0f383df03d235842668d7122520ac43e38fd0816f001c01b803b048e1a2c4e580b7070a3f42095cd810ebe35f205bc037048e00ec34589cb016e04ac6c841c38a0a3662095c05f006e079c0f4812b1b1244a47008d8f01121e9c87f91790dce18646cc8c810a0e0b9c6c1412b80be001c01b83eb07be08cc01882b101121e9c3d290ff22ee3b646c786e71b321f1c1ae8d8b107a19dc77f8d82816f091c05b812b07be0fac11982b103ce07a44cf8c4313423a348b7412b806e091c01d868b1396001c2e383eb07be17042dd85c503860ac4865805f005a3b440448dff0f4a1f1c8bb916f06ba04aa0e1c0b7048e1a2c2e381e70b7607a489484f5038607a40f3822b18862dcc4d98029009e08f46df8c53029a054c577859b18dd186e9178e0a838700b402f8c61048e00dc01d868b1396001c02f81e903ce44a401681c32456186c3cb919d2236382230dc5050a0e0e14235c5c707d617041f285bb0b8a07a40f282f313a9070e02f8ff48257017c30d40b783861e948bb87a7006e0a0413e802d048e001c01d868b1396)))) (q (q (ReplayFast.packedGroup 6 0x91402f80891c221e94116807722ee00a402680491c8a12bc6e2865103a638dc1758ddf01ca1bdc4498314848b001c6cb851d07d600241ef82f7056606c40868d791bfa00c42e385bb03d201ac33b8eff001a037414284f28363171c2dd81e901b6035402684f282ef16ec0f480151f7a0372004c0071b2e14742e381e70b7607a4115804b001238440bb91290052391427984612356394c0358677036204346bc80331dfd06c60038d9703d2012c28e85bb0b8e079c0bb912909e6037414f8e25045600a42308e53001238441f583e51b620bc43974177800e365c02581b10cca05dc6ef8255102638920bbc1771ca6002470880071b2e0fac1f2817505ca36c4040850705da3894178824522d50bb602581e9053e046406a42e5800e365c02581e905ca3894087855a85cb06c4142c4a10dde39ba0d8c0071b2e012c28e85c70b7607a427980dd053e389412a81b11bbd09560bb8e530012384403a8fa91b6106c60038d97009614742dd85c709e646ac722817700ae00240ba82451b6204346bc8285095e19640d8824a848b0384049808082ef001c6cb804b0a3a171c2dd81e9091a13cc06e829f1c4a1bbc737865924890026004807700fe01ec6d881771bbd06c601982ed06a6371473d81b72486022a0bbce530a0e0794030c1f717e5002600481e903ce08ac0038d97009600a42e384610a3a07947298db10a0e26344b485bb225213cc06e829f0c52133c125922d041e09a44f94009800e365c0f4804b0a3a16ec2e381e7225213cc06e829f045600a42308e530c52133c0f280e5049639e4916850512d209a43254007816a01846d88009000e3842004c009045606c46bc80611b6214742e385bb016a13e40f381e9048a44a472284cd13662dcc014804f02ed0916016805d01121e948bb88990f4e08a42e385bb016a13e40f2807900ea394c6ef84590cee1f24242818503062fc45a880b90f1d00260d88d79005a01846ad81db1bfa091473782551c22017437180890212002212ac0611b6202d4003c077000e0b7453742459bfa09142508e44848b06c46bc802d00c236c41228ee11c4a211417287af1c7a38420d8c0611b6202d40f481e500da1f1400340618a3a171c2dd80b509f2079c0f480a100c235e40d885071ca6118403984911c8a126c01c84cd1cde3f3441f910b018a09f44ef8029135e23c20d8c0611af214742e385bb016a13e40d881bd094639120dec4cd01262a9a0d8c0611af214742e385bb016a13e40f381e9037a39142668a01036106f605a83eb03ce0f7c0f489cb2252259c50082b9017e274a0d8ca03179200a4021817783d63712030c0e10a3a171c2dd80b509f20fac1ef80830362018401b82b7024601fc48c8e5280c306c428e85c70b7602d427c80611cf2142c0bb851d0b8e16ec05a84f903ce07a463684cd1c8a44a403f8ed11ca505de05a83eb07be0ae46368b75017e3112077c6e31cdd01860308e37036200b405080ed85be01646fc89bb00f6394c6ef84590a0e06f404387a70f4a45dc3dd839280c306c401680a101de018416f8255137611647294061836200b40508e790dc639bc24b8e5308b2142c02c80e11ca622d41a1878d057a212c1c491d500c203b40bb8ddf04c301ec1c3826082ef17042e281750ade05dc2c48a0f0f1d095602c80e10b8217140f2868505be1cb44dd83891bbe162472980610a0e224c2b78851186a283c3d7879502ee021a077c05901c221240778e790d0a0b7c39689bb0712377c729889300c103be42487bd00b2142c07782bd13761e3472941b1871e461c05080591c22095473c81b11bbe00b41c787a70f4a43fc8bb883d1ca60ddc033861d1cdd0dde1bb80030ede3a0a30ec683091e1a447228641217506c6708802d00b20e3c3d387a521fe45dc41e8e530c3a22648d2836b0361187630c866d1cde123c85d8e4483631e948bb81e703ca20f4729807d0b0206c212ac2cd0ce2142c76b417f84521eec44c825704aa03ac30e817f00152bbe5778c23041a2cba577c219041e2b6a48cc50712312a1e006810a94ff08446104a6f83d2079452bc077021527be6348b7b0d17083c5fc410383ca1a2c0f2810293c329841068a4e93bb388473184891c1927562ef84030eb5273e71085051c3d26fe3f5850b0a0e39524c2c929041a26124ddc07f1da924665248a7f017e2a9a402c3e50b821dea3f5c5c70b8216ec2e28dad224614146d5468b8d1628e410b8a4e8d1708741078a608c93079c905430183ca294c2e383eb0b820f942dd85c505ea29c453380e91b4a36b489182c70a0a01fc6d542859c22377c729927f1c6d08de01b800d1ada1a2c6b1807706020f7c1f58649056e015c6bc8d61050a01e46b98d6b0cee01d46b381e517ce195c6b482370fba22648bb87c9030a1212324c301006e1a2c6b1807900ee35ac03a8d6d07d60f9432987eb1af60bcc16292330c911fae1c283008f2f1dbc0b94301806e1a2c6b180771ad635b46b08301058a35ec15e8d7700ea359c03c87970dd635e23cbcd730d32225436d86811afd0c066b18d6d060235da324cd671ad635cc2e083e507d217146bf839f0b1215bc1bb8cc0860301dc6b5805700f235cc33b82570fd620143758d79001a079432483010f2e03e4529820f14751e5e0f28be9041e2daa345c0370d1635cc03e8d671ada) (ReplayFast.packedGroup 6 0x45dc44984e11ce9023e16f803700ae0fac1f281e5232a0a4c04487a70f4a44848bb839308b2023c15e82f104ba0bd403d80eb1c4637ec6ca8daf1bba089c099828101421e3c30c8be703021212075c459006e015c14980890f4a1eec8bb91950cd612140768da11b12373c05080eb030206144d4800a81db00dc02b80890f4a45dc335848508b21eec3d3822701da36946c68dd301421e3c0c080ea81db191c335800703b604243778d4f1b0603b47028d928727394470f850d111237c21bbc89d1ce5023e16f8293011e0d0c2e385c10106465401b80570b76171404487a522ee0ddc40383930712432a1c9c03700ae0a4c04487a722420d0c36982fb111239c21c4cda10f1a37fa1bbcc4505f6312a1a1ce1f1b4a388c713866906631454640408f81060cc41499195006e015c00386991c060d0c7118e1d011219143d390ff22f21b6c2608623011d0d0e0418807232a020c08f8314866307940918a7114a6299c0748da51b5e1bbc6d6431585f62992166c6710912095c1668da48617383c176c6e51c2500266d68ddb1b263834172802d01420b0c00442e580020e3c0c342df85ca363401b80791b4a01fc703805707820b7c71342e5806e0f9403c83eb00fe0bc404182df058e201a16fc3e5006e01e41f5807f05e2238c00342859c1a0b0c6d642559cca381a0bfc04b02fd09161f583e50712200c37b4223809a13bc06e41fb8ca60e140e8d2330ef906f62ca911483631a1416f9236830f06e46c3417f8cbe0ab4124415582aa083c10b897482ab07444b1414b930e253410e8996825b13a48d540efa1de043408980368077079c0f4803a81c70f7c2dd86c70d8a196c3b440bb83ce07a431b8639005101ce34086da80cf171c2dd84f5006e01b40398e211b4a363470e8e1f0a0e06f2003c0071cc205fc0718e4500ce37f4328803f044e115c0038e611ab6076c0778e5300be04b43d387a521fe44848bb91f522f217542538e6f0cd632042428177047217dc25985330e1e209c790886b0176153c0a5878e825b03bc729805f01c639140338dfd007e0222077c00709263982033c0071cc203bc033804f1b8a01146bc804b1b2e00ac0718e45000e39846ad81db07be16ec02f84a71cde191433581b1011647d48bc8e7b0a7e17542a084c70cc607ec3d387a5224a45dc8ce84ab0bee15a4413888d030e088c09688931cfe1bec392871f065608f43b581550c2a02fc3068c468447356c0ed8067009e37140718e45000e39842538e6f0c8a00ac0d891f50a8245e42ea804b1b2e131c0228d790cd607ec3d291770956017c8ce85f7104621d42b4800d03ce07946ef85750352073c3a18e36830f019c0278dc5008a35e400681e703ca061a0fdc067008a35e402f81b7805602220d8c0071cc2129c737866b00ce01146bc805f009e3714015800d03ce079441d884522ee1ebc2558569010e061e0d981b70352377a033c0671cde001c2538e6080cf001c730806702ff12a46bc4067800e398403380ef8926394a042c6630f85019e02f866b01c639140198645000e356c0ed80ef016a019c1c78c810f4e1e94289850f0a2a43fc44c91771cf247d48bc84ab0baa14cc41388a302fe38440c382f7010a01ec7418ddf0ede224c0014187800e1bd20bfc8a10de9019e05a80e300be19ac722803308ae001c7308d5b03b636c40bf81170112320401b8e250f4e1e9403a8077113245dc6ef8e1109561b94033856b0bee060c164417f80be038c72280331e22017c0f2889921de041c03b82bd04ae3842077c05f01c6391401980071cc207a40f28d9701de36c408880d71aaa130403b9179020e384441d80a3857a028a077c0e31c8a001c6ad81db01db017c019808919021e9c3d285130a1e43fc8bb8f210955038e003849d1cc1028e44c8256801305fc3d24007800e128c0514007800e365c051804d08be03bc6d880091bfa356c0ed8d790062016407181191c2202240f8848f1cdd038e0c380ef1b6235e40048dfd0062394c28380e31c6e320433786770ce639e47088e7f05be0e22071cd791ca603bc6d88507030e00246fe803103ca320433786771cf2384416f8bf31896038c076418781de00240038d970a3a0fac1ef82b3024e06c208cc1e703d208b403f8028814700246fe8e450ca200fc22b851d0b76171c27980ef1b62089c0038d971ab6076c0f48245023235e402c808902ee1e9c3d4827d21fe44843ed80dd1db247d411c80490992130c1fc8dc50a820cc40a8815302961e3c051812705ee061c14681fb0fe6088c304882682330fac1ef81e90082046415980dc848b14742dd85c709e639140778db1001237f40038d97036246ac13e80411af201640bbc651007e457c8b940ef801237f40038d970a3a171c2dd81e903ca05dc712810f036209f4122807901de040472284f3057a0b8c16e803f0ca246ac73c8e11008219c46bc805d104245ca122c0071b2e05dc712810f21de01dc70881771c4a001c6cb810f03ca09141718106848b394c33b806b02ee38940038d97021e079473c85050616041a077c0071b2e05dc712810f03d2079403c810105c639e424780ee82ef05dc03c80091bfa001c6cb851d07d60f7c17b82b3036204346bc8031092e1fa47374177801237f40038d970a3a0fac1ef82f7056606c40868d79006205dc0f381e91ca6)) (q (ReplayFast.packedGroup 6 0x7a406e82ad0dde37aa071c02f0102001c0198031091a023e0bf8dec805f02040418007011e1a640718181005600cc018802f030e147411384ef095d089e0f480dd055a37b46dc865d0abe11e20c3c083000e07a412380dd055a0a4c0ab41818dde061c003822700be02243d390ff03020b1626086fd048d060602f80890f4e448487f8007016a07a406e827d055a22240c08189052712746f64227800e07a472784e9025a044406e8dab04fa0ab402c8df101121f7c4444187800e1a640068293030e1304067822721fe1bf437782468527012c026800d016a171c2e085bb0b8a09f4066822721fe448444490cb030237b2113c2270f4e0222113c1e903ca017c02e80591c1636ac1778100830f012c024804d016a07940c387a70112000402f805d00b606cc71f8dbf1be2382c6ec864503a63f2c7184187800e44840c38dbd1bda191c11c86c50676196c7244187a1fe001c0c08dbf0116395c32d86c48303191422b81db00be19ac0448c810f4a45dc24282870e9e1d446a982270f15038e00381e91c3e017c0c080890f4e43fc8908187048a037402680491c5a38746dd91f5011614fc714884101c5091626084ef0dfa38720c3c00704fa0ab44448dea830307a40c3408f8102023c12288ab016a001c0ed81e900be19ac64080890f4e1e9487f912122ee12143728d5d05260a1c723818109de222413e80dc850f17dc32286ef050e45e2149cd5d0bee02d40ed804d0096391c6ff86451db21bbc143c4b31e41091e27484ef1c810916003802b006600c4372818183d2391c0c08dfe811f023c040800703d2387c713866b01460d0c0c3c02b030d028e70f822d00ee028c64089cf0213044487740a383ce07a401580330052117c70e408f8102001c1f583e503d20bcc047805d0cda028c70f8e27116e369406281091902061e01980311c3a37ac0c0c4ef02670ab406e410983ca273c0888106818b0174006802b1dfd028e047805d010202d40ed86e51aba028c006802b009602246ff81f108d5028e3728d5d00ba02d400381db03d23f4c274812d01ba04441568db31bfe00c40f88088811f0bb47034081806e020403b808f01460c2c70340a3806e020403b808f05be028c062802d048e3632062c66d006e015c04487a511323f8406282c51c3e1b4c64040c5806e015c33680890f4a22648d291770f4e0fac1f2807705e601d4070808303b6079472a8de11aba116464084850bee15ac0c181070252147424e82c91c8d028e01b80571c4636547078e71005a39da047c081000e1a6401b807500ee0b7c02b80a3011e36447058dd9005a02243d288991fc2479415e80731cb1023e01b805705be020403b8075000e1a6406280a30212023c3b78d9c821319ac003869901c217041f281e5005a022464087a70f4a22648bb81331ba637440848fe11b9e0af408380731bca1de439f83711bc63754295875f06a60a1a099c66b090a17dc22c851d000e1a6436681db112615ac0998fe10f920af40c180731abe0b2424e8e4a8267385c3b78e18814739446ca8e0f1bba00b433b8895011239d43d280a300e503160038699006e020403a807705be03140998e511c1e377444a80731ce904ce01b8057001a04cc3f791dd01120004700802d005e06cc3248d8482670b7c04080c5000e1a6401b807500ee01cc0998e0b1bb2479472c4133806e020403a807700ae023c01680890f4a45dc07586ef1c1a376c44a8e6681d7374c4498e2a818b00dc03a807700ae0af40628e511c1603ac7f040c5806e015c0628d951c1e00b433b8f02818b00dc02b80c501d63f84076c6ef1c0d03ae01b80570fde47740448001005a061a062cd931c1a00b477c8fe0811f361c6c588951b35020616f808f0102031472840d98f2e17041f283e90b8a1c1c3af8778818b36ac70f8d91000e0e3c3d288991fc6382c3d387b5005a028432f80370036003400e83e90b8a22ac34c86852322092c124827d018a130436081331cb50206003808f0cbe0b7c01b805701b219ac040807b01d600b40448c810f4e1e9487f87b522ee06046d280ed0dca36ca076c07b1b3e369436686ef01d9060601b807b000e197c00d800d003a0fa42e280a10a0e14540768de10d321a148c8824b049209f406284c10d82379c099c715234d03b602b889301da04cc7318e670ede39aa099c49d1c8e392c3b78e4c81db093c74580070cbe003400e83e90b8a19148bc91f5098214fc09980ed04960d4c0c0870702623a1a0c0c01b003a0f7c2dd824502b71dbc34c81730d8104ce003874502b503b671c839b1c7503ae33581db1a9e360c17287a70f4a43fc8bb919d090a143c28985071b261274700889f1b1d02060408e01005a36346c18d8b1f5212746c94081810600dc040866b00ae171c2e085bb0b8a079404487a5113245dc242856901d636946d184890f92448c1b581ab1b6e02243d2889906e2073c6d340eb8cd600dc02b80890f4a45dc242856911321e9c87f83e507d60bc40418081000e07943c680eb1c4e381c34c87c906d601cc0d58e2b06e2073c70d40eb8cd6320428380070b820f947f18e651c1a1a6436d80731d161de439f8e150ebe12743608e0909821bf206cc03700ae388c6ca8daf005a02243d2889901b2377403d8e0f0cee228206cce231b5e365401b80d91ce2015c01680890f4a) (q (ReplayFast.packedGroup 6 0x1e40044159a2de02940518001000e123c1c280eb8dce3952052c001014a03ac2508e0081d700040528031006603ac2508dec82671b04083863e81d705fc00340c5806200cc0f4849f1c0237b42748132814b017c0608001000e07a40758181014a127c274812d0222037413e82ad01121e948bb838902ee36a43c68e46814b060407580a30002055c05a805f08b2076c0ad80c501c21f1c03a808919021e9c3d287a9113245dc3ed89dd090a14142818d5d1c26378411481590f9206e42b582c1057e0dd40c18185014a1e3a062c15b08f632043f589bf018a38320c0c007070a0002069c6790d3218ec31e80d2820f1a6406940eb800e00041c2805f01121e9444c80a3000e00043298107245e03aa083c03700ee07941f583e505e6041c04184a70251056e33786771c2503ae23d8255058e056206cc00703d2035c06a84c104fa0ab42528dea8147036471080c1011e387c00084a11c3a00cc051867b01d6133a051c1810002128470e803301b2023c70f81870146056c6d280771c0e19dc0db801b003a001c32983df0b761a643b7863f02e61bec36086c31c52130413e82ad0c9a070c6f5415b8036007401980d91c42001c0478e1f00be000432983df0b76141c0448c810f4e186433790ff22f2389c260815a814700040c381810942387401980d91c4203040478e1f00be079c0f48d5701121e9444c9177119e381c1168029014636940dec507136d028e0478e1f1fe6389c33780a2830f00042508e1d006603640478e1f1c5619cc0c381b79c4e273c6404187811e387c02f800701b2388400084a11c3a00cc07581871c5619cc34c8c810a0e1b6c1778da4830f38ac33981e703ca381c44a8dd3050615a42ca8485034e21441b587f10f9103ae715867300be022464087a50a0e45dc6d2807501d5060600080071b1a0dfc1c28e2681b3129c00040c181b203040478e1e8183003401b80d90026005400380010ca6017c91580c11c0e389c3e388b71b49036600080d902af19fc0404109843a085c55940e384222afa06cc0d9011e003401b8013002a001c000865301820034705802b1c261f1c33783311b450366047800d0002001c127805d01b21f1c16381b70f4a226424482570cee395206cc00d006e004c00a865301831a6433c863f01821a64009801501a70f7c2dd80d8818b017412780890f4a22648bb848913ba20f472a40c18d82034c361408f800219f4040c675000d00be0178a29029e2902017c15302a2287a000c0810002388c0178e430066030470780e31ca2023c33b805d011203141aa87a4811f00040608e0f00ba0204003808f02fe37ea071c0010182383c02e80811c4600bc7218033000e07a4071800d00f2023c6d780891bf61e9c3d282ad21fe226406e922301db130488d40e388c2000404081e703d2038c6fd822b009600a2071c081018200047078e2300ba00bc721803301121e9444c84891ce21a0c3d3912121fe194404791f5047201246e1815102a606f455a40c1800202040178e4303ca038c23081190092012c6e18dfb0ca2074c0768e3500b60302076c001010200bc72180e308c204640258dfb0ca201246e18033000e02240bb87a704fa43fc890917923ea022c11c84c10a7e39cc19589a481c700bc041800703d239440718dfb055a012c06e84e9095d038e02f802f1c86023c0248dc30ca2017c019800703ca02240e987a70f4a38d487f912122ee47d404582390a7e39cc195865b0e4a1bec73a8893018337740e78fca811f00bc721807f8ca200cc0f4808902ee1e9c13e90ff0a120372017c00703ce07a422f865d009a13bc23c80dd04fa0ab46fd8031005e383c11681190052394402b807700f602246d78ddd0f4e1e94890917722e61e34449864f1ce239d47458376805f00c402e80890f4e44848b9864f0aba39ca000c0810106001c0f4802f01c6000401580330062091c04780dd09160ab40ab400181c600bc0408007000201fc060810908c211ec08c804d1aa23902060c081005e000423080ed023201340608e1c81db020401780e3000201fc076848b1cc61b9471040ed9c3a38240c0805d01123874163818680ff001c12380b503b607a4006805700fe01e406e8227055a122c6f680891ab238240f88da88003038c0178081000e0fac1f281e9000203b4006805700f20bc411384e911c6037413e82ad011205dc6f5895b030d089e71082451c1903b600080e3005e020400380ed02130424706805d044d04261f583e511c6042417842278cda089a122c3571b59089e00383eb07ca238c77f82f081db0004071802f010203b42498e2081db060416380ed00b202240c3c7a511323f84185418181c203b637280ec80030204017846102320124071800109263702000c02f08c20464040804b00fe038c041800700021e9c87f9121058a06047f984930312222413e869c830301fc1f583e503020bd44dd418181c203b437281091c4100060df800081db171c2e085bb0b8a448c0848e6281c71bbc0768e2d0102012c6f5804d1c3a038c0248dbb000e06fc00087a721fe44843f0808b047238a41958ecd0d9503b604080e3030200bc2308119030e03b40444187800e1e9c87f86ef048903b602e80ec830300bc23080e30102079c0f480dd04fa060444487e323ba02240008057036626840144181800e) (ReplayFast.packedGroup 6 0x1142325c38b03d1192617180de8c5b168c2ba461d8c6a18b439e461b8cb61b0a30cc81b117508b6117822d05e518268e287568b5b18043be459f86be1424124428fa38a0a3a2adc62d0d8506860d0819d005114d629a807b05e11506024804b06c914d617a82f10a271a14916450f8bce14d2286c00d0209110e0568442896f17ac8a286b30731093e39884b68317093c0c5450b9182154a284c35f0cc60d8a281c401051a47143ae41b7863e06da129c2c107d909461298251122513a603a81a689c317dc88388610a3216b42ba44cf8da642ca264c73d03d1130e21290a08957179c27944a58c060694105449f8e6214cc0c285748937181486744958cf23a2219dc33b18d101c6036807105e10e6691380df0c0a1a041cc4315862a31a2248c14f2191123e00a802702d5122e212844e813b081c03a90a08083010404e41d198f20742244c3e7056111ee29e85c888df01bc0d6446b85ea0bc4342807124590b1621882c487d3181406f9227040e4284366872902ea038485743e587ee1d621e0c73b0ef90e6e1fa83f31719061e205818706bd0b1636c86d70589099621683bb063e0654047839d0d1209921ccd0cf02e50e4e366838f8e5207a21c4c1cf040d0e0e11882c686ff09dc1f6437d832611ba1bbc6ad04da0a2a16fc1e7064242e207fc0ff05bd0dd63c3922686e3160c2cf42ef8e160e0a132c08f032a0bbc132436b80f609921aec60521510d5e2f685c886ab4284056828286871c7c1b143418e3e0d9219dc3b507562ca2198c3ab18bd0c561da8af48617105c20c8c0c8603068c10342ef80ee0812176c62324d10bae1f682770db50b961d58c1e85bf03f401442cf840e43440d642cd8d5a3282164c5db0bbe2f3a163c32100510b1620590b921ba0c8c31f41c38e72070a15cc2f305720bd2160c4b9097609ea15fc419082a307a15dc04b0cad0ab620b82ac857301dc91642ad882a330a149c3ed06820ac2143c6270c461cf2142c3ed21ba09dc31f42238816088a141c207214201d40824257809a11e212ac01f035909360399226848f09cc205800121860ac2122c0ad04f508de913807301bd089e11e82b484470acc104c34107d907c636681e98c0a10cc3be41db8db218fa0e9c3410571070e39a863e837b09dc35241b788560fb20cdc6ab1e0d062e36682ce830f0f9c15c40c5818203120c1c425014506062f890c482ff017c8ce415b885a066a0acc3fd0315055e28f8fba8267045c2aa412d807e226a095c13d06f9048e3a886968207181c0814119807e3b62083c4091e3d022e01e808a81df01a444940ed884a3cba075c3f7216d019e32f806681b3102478440d3884e451c1048778818b181406f922721521a0439e40c1884a3ec205dc5fd239102de3c380de814b0bf48c540a386121142047c19508560e62044c2f305ea029c3d5408187ee154a03fc6bf2289019e02582ad0499016e6ee86dd1bc100ee1068215149d00de000800703d20a9c111402d80ea042a015c20f1a51006e4a980b713010026328803a8003000424c8008800300240008d6d0926125c6ba86ef1aed002600481e703d2006c25184a9005a00ac7118e511cba00dc02d8e0f045a00a407781bd1b5d016e01b8fa901de36ba01bc07100da383c7d48dae805b003402080368057001c1f583e5005a00ac033803700e201b4178805a80cf07a4033402b812600ac01b405b800e07a402d8067855a035202dc03700ce01b453386ef00b500b61f583e5005a00dc0339195012601c4036831505e2299a016c02b005a07a406b84c101aa09f403f86450076467a03fc6ef1c8100ee01f81c2805b37ac70e803f01b100ae0f381e9021a026c049803b1aae02ec267802b1c3e38846d28507134201fa015c1e50dca1bbc7318fe506ba464200dc009000235b46b98d771d1e19ac0008237016a35b46a6800703b607a424e84e91ae200b40888d6300ca00ac06e827d055a35a401f801b0fba1f8c8bb8843233a0a1c242402b800208dc322800709d200ac024804b019a35946b486c70256022c19d8df4805b001c274812d01b600ac024804b04fa35946b4801b11361f8c2a488431afa196c6c0875f005901fe4db802880b70a147104009800212b46b684a702ae002433c8080805b00fc3288ed923ea130429f91ee803700fc3289172801335cc6ba8d7b057635aa000c00100121254003800101820024062849f014a028c3298e3f005a00dc00e801b00ae02243d387a521fe226402d80771c16122472a86990cf218fc36d8107057a1b04076825680b7029400380010182002424f8e3f005a031401b805701121e9444c8653070a3954166861a805b001c0f484e9025a044406e8dab055a016403f8df080130294051808f1c9e03ac04780a5000e0004004802d02fe37c433f822d01460304329869900b638fc22f84ef0c7e034c360405b845a079c1ef83e503d2194403f805700b600a46ec82eb089638c421d81c503a624b40e48dbe805b0024003817f011e0294705805d001203046f8807f1c7e128400040098232030405180a5006e00240ac80570036007400380010ca6020c6c8802d01121e9444c812300ee382c2448e550d3219e4099412387d60f946d58123070a39544df82f514bd046601b8001010601e40918037000e0e14180400980ae0074727811900fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7c1dc83628d9318dc3148015004627ec503896903d623fc06e86c91dee25d410d891d0d62251a4baca1d0d62275a4b4c97512f6236c4c3895913de25a4537c51f110d281e4fd86370c52281c4bd88db130e1b244ac86b11eb1281e4fd8015004623fc55180dd043629bc76349fb940e259410d892e930f0b9c47f8183121a29fc4ba494194be261c10c891091ff0b9c5708941043223fc0c189fa95c3087410d88d5030624b2551c9d7002a008c50380dd017e3b1a53fc21f12c529be05f891c94c318dc314846308be13cc27a82a70d85297e52f892d041a258a52fc213041e24324f9c5e508c611944f94a5b8bca26a2527c30321e1293600390ce93e707944f94a358d561ab44e84a21a0ea40d43779082941f0c6433a4741884a1d02501c3bf10a1280646d820f11bd27ce2ff85c885cf22dc17349ef8be625a20cbc6310c76065c26449e1885e42824efc52312d127762f18fbc93a7184c2e449cb860e09a23c7c4630f1e23d44e588f8939f1c2c38949cb8e1617cc38949bf8c26183c86749bb8806066a4dbc40508a126ce31886290d2126be2918525140526a62fe90ce934b05440a68b76934331545b6814f15d1265e20086ad0ba21d6a4c6c20f04322b320aac10913dd052e0aa814a807f00fc8fa496f8a663b0c864404f809e3c2a4b3c9050d5623ca4adc03b13c228d248cc7e3146a2a8c10c8a4e839304dc0e481ac8fbf1f7c5308aa3041e293a48bc0e315c2244e4898213041a2f12489cc2704322d92478c16b1e6205c21a3c6af0d5a2aaa08ec3470239233e1e782d090f717fc21282068cd30d4c33442eb881642e4175484b87ae1b6a424c5e709f5198e00c86628f3b034418482b48eef1abc624476788121d9a180c4250601074e20583e703a51c4e2ef860d21f615f235cc4090f0a11421f2d18507c9076e2178605109e081c0c680fe81a7174c52480d30f3a2912069c8cf0ba6173452588d711b6212c42485a30b42172c2d284090d721e042138f5700fe3f143b484b70d6628f452087090e2628e40698601149229340ed87770e52070c5218185074e21ea0edc8d711b61b340ed8a3f04da0bec074841f0719238e1d1843c90f71d1c2ba887990f622e23cec435119e174c2d185a10b4a1f7c3f186050866213c85482071f6203845218175149a0eac39884150aea21e443e88610f3a20dc40d88b10a320de43a486e5079a10f2467c5d30e2f148c52446b98d721c5c3b647118e461c4448b407780ee44ea24fc5f9093d1f1620e87c4859317441644183880e060a321c3eb00021a9c1ef82b6845b175c3214089845a022245dc3f71f2d04d603a8134916f22dc4a6821b122122de1088215121922d64508acd1157086c5a8489d913a0372450c211042a2ad244fc4010eb1227600f816a9137181c0aa8987043a253244ac5cf16e5224e4b7870b12f5222600b800d01a9095e277825690d70f841ec8360827704ec0b5483d845620f2428c405234102b605683ec909717442e98a508077181c01d48498ba6173c52348438436236a0dbc1e5036d20f611782b290531a9c00048218cc2476a409c5d30b9e17345e5403b8076288410d8a38807700ec1088a1e8e2b103438a876c900f17ac2794803819e00a23fac5d10ba6173c5e844e38ab2138a3f9ca6d043a28ea142c40b050904260848217043a2d423f8c5d10ba617345ef410982122fba3f7c7ef14fe2ef23f7c217043a2d72084c21116e1038e08480e302122b5c10d8b5a8213087c08440e3842a038a12bc65d04ad1fae0b1805486970fd41f983f7171d08261a5820883df0c7c0f747e995d60eac57647e39f3a291410d8a2c8fc30f9c1ee83668fbf296c10e821714710b1e86e82c707d91f2e31786230e3d14262fa8886868714241a147c98be2221a12ac01704a91f1e2008e7c8f8b17e40c281fc896f10cc25b40a3884e101c051462d8c5a20e23e1c3bd08a51efe600820d16051d7e210845085bb0b743af8d0285bb1c3416e44e987220fb2080c10109d11ef637490268f770e2c1e1439187221eea286c00f0a19040600f8019020112de0f284b68df71bec22847bb827a1c0e38183288df71ce4187443987f6176421c433783ba077c5b243018c060c0216ec70b1a0109fe1fc827f066e0cb437d408f811e0b747da47578d5a1d5a3dac3f1067d1ec61fb875a8f5f054486447ab84da0fe43d847578e1a1d5a3cbc3fd0eb90cce3fa87b106660a2a166c2cd1a861abc65742cd8d560b3203fc40f00fd1e5620783ec8f1f179c23884fa8f1b0ac434c865f0d811e2e3988746873310cc0f290dd0ed61ad41cc45ab85a20e343fe85ab0f611d7e3878d4a8903106c24047518e0a14e4194474f803e035a3a1c3fd033519c60a98670873b0c941ce473981be0b8c42744b7a1ba12da1e0c42d07811cbe0a9870f067d1c1e3698518894b10ac252444385c60c42174c2e908851bde80886f720191bf606f9227213201ca37dc829119a1d5a37bc65b1b691a963d188c08d3b0c941f6469784e6436c159868980961964125467f8cb20ad233dc1531ec519d62ef81530f7d19ce0c6832886b7014c1ad46718f960cfa336c2b7056619a60258ec08ccb0efc08341db8dae076a146c3f30519198e006816a8caf0d8c02783608c9f008c00a80d48c9b103438d85e90ed91926427842f0c92) (ReplayFast.packedGroup 6 0x8c22f8461002a026c4d984ae802b13d400a402383ae271400a88b7084a046c302849b03d2081c2f38370803b25ec10d8946802b18a400a8259003a09240c4401d8c6e18a4362825900461e0422f8461136618dc31486c504b2046c013801d08c618ec4c082a3000e4184839905520d6194412390750e3e14fc2cd85590b1a138c01f849b0ee220ec0d4800322ee03bc7c242478e8a410c22486e52041008e00a845f004641e406e88ff048e3bba151c6370c521b14284425983ae0a8a123c28913a1075e08d914883ab03ec4f0411b8236147431b863103aa17f47b681d713ba091c0f2849b109626fc2f08c49091e236c4b388f911aa053c7ac42478a3a3db40eb89dd0c5218ec12389bf135217842ce825912ca25ec355871f1126424a12cc48f0a3a27747b68259133a26444c48911029e1aac7ac42598ac214744ee8f6d0c52005431d8023041a251c49788d512761aac349870b01ba247405f871f1de5091e2dd869511dd075e31b86290d4e1b042f18a61000226a20eac11b03aa075c00d81e50c0a126c219820708ca1d9412c41d7938a1474231845f100e26ba0eac2e703aa1e1c3b9877502361474318862908c2117c0eb82a3048e13d2151c9af1389075e4e289af138a1474231845f1bee12ac0eb8843120a236c103817511f22354151854685cf27140ea87870ee61dd408d86370c521a9c36186c103ae126c1b489df040e179c421890502ea275447c88d50547230485480c110c223a447d87310301075e28e8407138a31b4173830901a2112c0eb812883ab046c28e86310c52118422f81d5048f0da41f582e683ab271422688de8237046c0ea88ef0295075624d86050546075412386370c620054011844d109617844f98c490bc6184406b848f0c3511362198605040e126c0f2846304b200d423285e718921b22151c1d50236091c3b982a30c2627140a584f312c6113410d8197125913ce10e890d032e236a151c49b219e001c15189810efe052a151c49b08c6117c27986150295075612386370c521b0c27d849b0d8a046c0a58a5b1eda14b4151411b82360da40ea801a89f718dc3148d030d89075608d81d5048e13ec2d486370bfa23d227dc6370c621a8436d411b83aa046c12386370c52118c22f864f09f61bec06c910f0d891bee4e282470236075427d8409084e1bec46f44fb8c6e18a4361864f084e009c00a846308be23c44ba89c50bfa1e3c86784fb1302001a3c7c6370c521b0c32785e30c22186e4c08eeb1e9a07ac46d45a98c6e18a436185e30c2214264c0907883ab091c08d87730f061e0428481d5048e18dc31487810d86046c3b987830a12193c4e2878f11b5142631b86290d8617b44c08a4c83ab0da43c189c5116e18a4318846108be14ac1f5411b884e091c31b862908c6117c44d89530ede1e0c3c086c30b520da428490cf07be001c4c084f309f6046c088844b143a075430d4509938a179c3e38959129a2594284897a8f8f179c4e287c7042226723e3c9c505ce08442c7898313121f244ca45a9848e18dc31486c3138a1b3432788491302000c4738c23120a265c46488cb1152218c378860d11b623cc39f85a9017e1f1a4c0ca3513b21abc505495392a625d42cb89c49093118c22f884892eb18ec46f8843018a23524a9c36912a617842cd82e692a7226c31b88f58c62433c36d83df09fd226e2cd85fd138a181445b43eb8136226a12cd2270c0a31241b84247848e0da447a814b07d6096447a86310c52118422f82e70ec2075c44dc691095d0fae31b86310db5096612386370c62096418286da84b3091c31b86311a0209621b4c6370c62340212cc24711ea0fac4e286370c6218a429586db0862226c173836904b21b021b4c2730c6218a400e8015080e0adc159811106d20bc24a0c953042226021f5c6370c620f7c1f580010d4e0acc36d81e5138a18a400a889b05ce1f4412548f5848e18dc31886930db60f5c477c59d0ac3297c4a0894c889b0874477424792a618dc31886db002a008c2b080d711ea09cc21886370c5200542038303056e0ac435386c1089a091c12548f58ac218dc31488ef11ea259c3608007043a086450089c511aa17fc4df8c4891eb23bc47a85e5043a271247ac8ef093628022b0c6370c621b6c47a856111de087450089c50bc6126a2b0c407060615844e285f312ea24144e788df18de23e24bac78100fd1196231845f08ca00d42718974889b10243c0844c89eb18dc314846308be193c27a82e11a0717ac36148df91b6084446f478f8f1e2412637c5e709350966013863b084e1e0420484ff1e6209641948c6e9a031b6c640c0fb109d31d61fb819a98df18dc011845107da0c2413d4c6d8a4623d2630c4e1111a1832629c0b502ad312e42d860c9893489c4fdd0a913f5243610f821d1219126e0f2849a988b10b43028207244e0e2c2294c358772113a611c5d30b9e2592165c52109660b2a0cbc6370c621814219884f2152081c07d86db032d2b862ec870f21912a8e2908c7483e70a040f94a7f8f023f1250ec4c305cd0d8e2028362940f1b6c0f448a7804e00741c588a693f718c431d873d13af10cc7d849878c0a17224bac5e90acd186e31b862908c618ec22f84650bce159c39091d90612298408d861b09f5211e1fb884692d30ff4869872291ff41642698eee86c7)) (q (ReplayFast.packedGroup 6 0x213c47588d7004a037c2218ee703d61f1c10e8f3b11a223f42cc817087df224c46b43d391ae0e9446e83d3042223f21e9c8d7074a23743e0820d11a10f0e1d183190f6908ae2a887b881af004c01082f704561da442480d6845708bc11582f707861da420782b0878708bc1158409056207ca1d2c1e510850d060e783c6850b102c1af4169887610dc14281690b1618ac00980250c7a08ac0b5834082d30f0c142843b086e253c21a862b0026009431e872102d210443ae858b074a0fbc1e98dcb21ba10ac45b43c3887610dc4a784350786104c1d28fb9116d104e21d894f08161dac45b43c387860a1421d8437129e1d742b68413082a086445b8885034a24923aec62b0026009431e872102d2162c1f7889a878710ec21a87c912850a1621d8437129e10d4319862b0c7a08c410c88b7128623440f28fb9003a0f0c492891f109e10cc20a82850eba038449888c30f6510ee2c984378b3a253c44588b70ed6235440183b11242102c48d843b086e213c46880e101f6247c49888c384da1b4c4618880900723544a7888b116e2344401872907ca165c49b48d58432253a45bc219041e243a453c2f70561226e1e98f449127083c46e488b929e18cc31e8219041e250c4cc89010df21cf440147598da60e322b6c5df07ea08bc118822b08160d841af8709028a1d6442388cb05ee1e7c2b682b0910b0864107890f109717fc103411182220ad241ec909042625221f2c5d70e160f92401c6390c660f5c50347b3923608644aa478f900e242410e893e8ed7079421990dc87a70f4c401893687a71ecc1e989e88ed323ac17f88e4874b0e944f289ed075e24923aec75d13920bfc4ed475d85f60bf44e641f3884e07cc117823108120fb400086a701b2079433dc94f12fa111610889c0866b0ecc7a241f3866a07ca1f7c76b0e1a1da219ac9c70d5a267a0f9c00121ba0fbc2028335088a07ca19ac40507de0cd44d3894f0f1e114c1de83a1138e26ac2ef83190eba23044638811101619ec4dc883d12fa084438a89c10b1626f241ec63d01890cd64a78335080a269c4e3899f11c220f448a4335866a270241ec20d029a177c386897d08ca1c444d84335922a086c4a741f383e618e4315863d134e271c390870d0d86413a0f9c6390c56253c4e3899f13aa232c3cf86c3138e177c4d3862b0c7a08ac3868721206a3fc419a81f2905308bc1188407107a20a41f648498d7e103c41e4843884a102486e480390062482403c807043e086c4af480792e608644fc480382a624221e9c14d12d50a3646488cd0fee20dc14683d308791f264fe821912ed1f1e475821911ad1efe64086db01bd1ece0a7815112b90ea60ef85fb09663c521d2c3a9074a0e8c49443a992420ea44f3478f8e1a271a3b8c41701d51dae4f5870f142d1da638589e88e8b14843d9467d8cfa46c21a3c34714fa1aac54147378a46149459c42f590c62062098c2f502620bc200bc017001a035a399c4250bfe027443d80ed03ca102406c87850d72113c16b82468e2b06141d38731083a42b2389c74d0bae208a388c5ff0b51080e21780fb04051bee17c918a8cab195488046c982e61de234cc0f30029193e39b873309e90966139811b060a0bc486d8259056118fe2fe8783084e1de231dc77f081a1da231bc5fd0bca1de40b9877a8c631c341d883e485570a6415583ec8c5300cc02e90048c37029c024801482e71a043b5869902e5184621990d08b53178c296861681571a6c05584be82df13647194015802a05ba0edc01503b50c0600a8300850b00541424561802a1c521c1c01507050b1e00a82c6834300540d0437d802a0df207fc01501fd0b1600a82c4838700540e14089802a0222098c0150261068e00a81a282cb00540b24559802a222a09ac0150269142600a91a889f700544424173802a05ca27ac0150c7d00a600a802889e7105c3ff8833087912ae299849b8bae1c42247c48f0d5a1aac647448f99fa1abc64b438180ba0e02245c01b0f7e2e32232c403017e3b72231c3e707ba0d7a077c0ef1bae2e341078c0088c30054064880288bf117c57683b115d1117e1d983b518a111364d289a087d72b345768389841e2ad212cc0150cbe04c20a5c01123a100ae3f78c2f00562f3a077c0ef0422085c5c140ef96a608745fe401b80362d4c10d8ace8037084410a8ab6802b006c00a825901de052a12cc59d0035075e07d8fb4823709cc18282f4803b180c0ea401b803a006c4e2401d803a005412c8560803b26fc00a81e50ac1006e00a890d12c6086c496401582360054203801d0612109c225801b01de07a430288a7040d006e0eb801a86e31b0415a43698712122a0cbc605054500760eb89c5032e0072011c4230606439a00ac1d7138a008c00a801c85471e048a3401d9086235200ac0150a3a075c4e2801d12b227bc151897b0ba20b9e3b1899685471e040eb89c5004622dc12cc11b01bd007601181d7138a005410d891d126a007401181d7138a22dc2e9821b126a096448e80150a3a0a8c44788550a5624bc3578efa8547008c0eb89c5043624ec49a85f3002a1474769401d938a086c2e9851d003a220435688c910ae14ac77d892e84b317a424d424782560fb2011c023032f075c4e288df01df046c0f4860513f500fe3b18838804f1c34389402383ae27140cb8940802b) (q (ReplayFast.packedGroup 6 0x874495884f01c2483c0ba851109f61e044a241f18776254410e85d313ae11644f889f70be607c4446862888b3275c42780e1241e25441dd85d303ba117422d8459142217cc2b9885d10461d3433d8a1a8ae70eec291863288b3483c0ba89510776174c22e84590be215cc27d90f71122183433d8523142519ee0e781068af344542c3857180f20812288c5f708ba116422d922701be1ca436685110af1146e2da90a083e317dc22e845908b6441c430857302ea08142b880e10e5207c428d4651885a1cd43be464f817e3a021ddc3bb138518f6369841f1e4d13ee4a885df0e9a077427d463b829a0ecc866420b8c06068c10541738ede05ca1f7c43307dd18e62f98a6e8c6f1804208463388b2116c2f985168c57160c91346298a4618322dac0f701e600a22d6c3bd020d15de1be920e8ac317a420945598c0a1042222c70b0889152e2f1869489f7117422c84fa8a233ecc28d445785fa0fdc29085ac87770eec29784570ab23db42cb8511133615844c74511877614bc2fe85971eda07542c8859d08ae117422d85770e9a0fdc288856103ba152c50689e3142a24e420b82fd0bee0ed42da843c8b5b1b4c45e457792f208644a2454d919e462a1ddc4570b3a236410c88d282b70c7c1dd815a8a2315844b644578a9a144430d8457120616b42cb863311ed152e2ef85d9143113ee27d88750ae5115e22b85ad0a5e18dc2ef874d0a2215342cb887b02ea077422e8459141a18fc2c88729142a15dc2fb862a88af14bc31b870b0b5a176422b845d0c52152a31bc54d0c6e16b2314c6f3118e151a288c5ad03ba1564314899b0b2e16444c789930a2217dc4c54629846215322d6c54d0ab216b43148231133518a630d89788b5b15644a5854d08ae117446c86290bae1c2c2a586f3118e227c2d6818312ad15364b088ed0a5e15347b689fe8a9b15342ce892a8a9b165c4fa814f0bb2115c22e85470f22153231bc63f0e5208c42ac845708ba11644cd887b0d2a165c0ba85cb143216442ce8a1b128a15dc0a788750afe1532319c5df08ae11742a3870b0f3118ae27d88748c53165c4b6461b8f0a1024212887b089e073c2c8873280270c14009450b904e142a2d6c78312c1158622b845d0e16175c3cc80808ab316442cb859d0ac21562288c5d70a21158622b845d0ac215fc10985ad0c3608c44b085d9029e153230dc5ad0b2e084c11889f48b5b16442cb85610afe16b42fc82130c36172c3158a1913ea176c3148a048c57172c0ef845d08b61c4c2ea89ff141218a629486948c3717e40ef84fb0e9a08344bc45ad942a18a42d645618b2e164443a861b0b42158450a86298bb225c230dc5970b22186c2fd85f91421186e43a81df0ac228542888a1b0462084c4fb45ad88ae11742a6814f12e1144622b845d08b61d34385851110fd158622e845902f615ca2acc1df08ba116422d893d127217e42ac88750ae2127c3948927017618fc3bf892b128a1d3404085d7104915660ef85590bb2242a2acc45b08ba1c4c4a285e50afe115c2a587090e1e18ec4914551880a466a104c297041113ee22d845d104513d61d583ad074e2c62275c5ff0342081a208c427081217ac20844e583d210b42d6814a84b310c418290e68027004c12c446580261192208c0130821104e0098412886f004c21b443b802610ea1f7c01307dd1326009861a88c3004c3274173802605ca1e9c01307a5111e0098460802b004c00a41db8026076a180c0130601110600985608343004c0d0437d80260df207fc01301fd070e00981c28347004c0d1416580260592124c0130ab104d600981348463004c27d41f3802613d2014c013005105c6155824882d307ac77240258f0e40e2010c52b0251004e010802500261e240f940258cf608c4009802481af044c427401381ae18e431988e100420c1c36d83090c56267c4da89a30da6004c3618551138d035e31c88e100420c2431584470882004c36189c709ca267a010c0211359035635680d4804300840b888e10c7218cc31e920f1902275c0ca86db0991035629185d109d5008647080d502d21dfc01080d68c3f1ab427546118ba21d8c391456d881607ba075c3b107ee03ac8b483d10c3d1546356908e89cb1ab400390dc89bf0ec4423416f885e1e52082c23d0705040636084e502dd02b603a8101020a07fc05643878ba21c348c2883884af157c12b437b802200340d64143870e0dec0a1446583ce1564321425d87d609745a8898d17dd0976106821316e10966214827305e2097420782590ab2079c34e4259881e10a41398643064e0962228c6050c2111162ee846487d3054c570437785f60dda055c4df015506f635b81bc8667106c1f4428987f20cca13fc28904fd09461148250859f0274167444387f21d5a127c3ad049d0dde20083768733103c1cc443b8c02193c3bc44378c02104e204842708231e0436482a287df483434c884e87a71dfc31b43a5881e1afc3934231935a253c10e89c0804b1094012422f8ca218a206bc0d7116e20f20b8c9ad129e083c4be40d7930a257a06ac78f100e24a2009c7810025009641481f280270e9420480130c7218ac1178231084e0fb422885bb0b820c247ab86c512fa253c2d48444804318e431987be80270f4c06b88eb11ae0fbc3b5840f081a004c3bf821d11f9004e009802101aa) (ReplayFast.packedGroup 6 0x118a399c7e503d1187e30e81e8849b0dfc05b8787049905860b38161034216d410245358e1e1eba101c21b042a2d8a07dc0fb0a6a080a1accbd50c722e2a0abc5231791007630f815706b21d6400e8a2e8c3f055c1ac8759003a086c523448b832e0b8c7b241578e46055c30181d506b1055e4508acd02ae00ea181c0f501f200a20abc0e302ae0d64183821504361cca149c3b90605055e1ac860709161d4c2e7821b042a2d7c29286ab0be618344478855213a055c46180b50525122e10d8215091618e45af435986b21c8a2c2c863100110de36982fb01a90d661ac884d0c0e10dc3ac81e51f721d0407082a30b0a187c10d8b0b164a2ce459f8afd1127106c456461f972e2f445e48b8508021b4c29182fb0c3d1d663ac8ad904222b023acc21b042a2d721acc3590e45196e29285f309661d62327c30f1ec90d66327884d0c0e22d40f28fb90e820a8c2c2865b162a2c3455c889315f21aac1ac465b84362e845cc863916fd193e42688b503ca3ee43a082a30c9d1806184874e8547109c30084090f02041c15180a30ef24a4417483c522c21d9a327c84d116a3ee43a080e10c0e161446e87370c9e2cac5a288cf1609193e39b86ab0cb610044cb887f11921b4c3fb864f1585196e55b8aff0cb626ea46ec21b11ba2da431c8b7491bb2eec5ec8b8f11b71494467c41b0be612cc435c6d310d5196e36988cf118116163a084270c02081c0cf85b5080e0c248d788230e9e08f415882a9056a0f9c44b86230cb60d9c36081670b09236646b8ad104222ae246bc21b042a2d523fcc3ff017e1abc26b450384da0bec28144d78a4a135c3fc8e8091570854455482b85f609b420f84b30da63af226bc5cf10c620ac26b48d584222b2a1acc0bf06b1234e5598ae315a611b456e44378b9610da3fac523185510de21b87f491a31b4c44688cfa20e1eca461c6c3116f066c20188c28d0b22dc25f436b8d0a0daa461c3fd16ad1b0e10d8b668a131aac3578b0484831aac3578c0283e7092436182b7056a09dc284824103e522de35183ec90a31e0405146f58a421bd20b8c65f02e11b8637686e08c770fec31d45518c8e08e2210c4210aa113ae21584ea8f2f0fc43cb430386062142149c76104e6108c1818643080e0a4a199c433066522b617d88c284ff1d3413f428d87e60a32226c1b30899213642688ad043a087c560484d8a4a213244dc89b04362ef428f8bbe915f148c5df48ad909a227e29185251a45226e596851f165d1ec635587b0912f09d413b84be85873c6c80082c3204d224e55c89bb16291bd636986f49047033406388229117053c67946f58d5e1bd2442c1a3040d1bee1f986fa909b213410f821d0c0e245c5618ac115723ee455e83ab082e12cc2f9884f01c20bf43698745071a21941e78837014921fe20082fb11792136426821b177a213410d80e310ef173c5ca8bbf109e17cc07086c98c1a1b4c36446f585f61bd2426c84d161121d688386b6909b2cbc369884d01c521ae13682fb0719213659785f3165a12cc2e7884f01c22126625851890870eac583483d882a105c6624727884230d2381c7030e4d1d9637590788ebf11d425746b5880e1d7a19cc7650d6a0ce233fc6530cfd1b0691b86c08f831afc0e5884d05690f0630083c08e9f10940608fb9078a112a344c3bf0d111b063e086da8bdb0adc41286c0834f474c00b81a68b0b180c0f2878103d217b42c241a78e9e069a3e7c30304e6101c3e78a4e8ea3188c45645c58b8a1d4241cd01f0dc241ac37290728dc31b84375906c85530aa415a48298ba2173c59f4825856e197c15847518ea20fb23cbc3fd07f62f1a19ec33d0f2d1e863d088968f931f2491344618ede1182411c1a3241d201e2f5844088c306f423048038ba617345e0416f84e605ba3e4c583241d00be0178a4b1466053454847c78a46149455347c184ee0ada046c27301191efe1e3886a8f6717cc3a245578c46189c31283290aad1e6634f877b815e12fa27ac7b309ea1e62039c0730ef51ed665f83a719651ece27a83b507622c5a2a7c0e50a9d1e6659183b319d91e4e6998cf90e1633ca3c7c3ad18b518be194862f24591dae554851f1559153e18f839e86930d243ca41998e16153a0c8c19903211da619287948ebb180c21790a1040e067c07f4757842228ea391c72310dd1cce7b28b668323064401447278a120fb2308c5f30a3e1842391c72313ae1f8a391c0c10e2728ec10d8a228d93216c3a246c58da6470a361c6bb0d6a07ca35bc6d30e891a761d580a48d3311d41704579882e15e2343c881238a22ba33dc8631da518861818a028b4f169c31045b38be634b2110c5b3044118ce23a80548c5718bc31a8a0684a3175c3d841f183e20942005c1f1001518860f886208b4f07c43c9454b8a52152a144d09d0e9a1ec48c085a7051115e620a8cc08ae70b7c43b81ac8a2317cc5ea44fb8be62d0206ac40101a9137e1d98386818b10cc0f28409032e1e0406282e924ae489a047c31f011d117638684de88b7220485a8f8e88b310ac27580a71e5d0d661ac815687a7103c1e943698bfe1094204878506d21cca1ddc6870af107c64a883bb042225fc4a883bb043608742e981dd08ba116c907884f01c207c449589330be6116449e857310ba208c3a689450f0218aa22cc3bb12a2086c0f889330be6)))) (q (q (ReplayFast.packedGroup 6 0x2920aec15d02c600a2138c70f0785048e25a86d10d5209c40914369993e02fc5e241338266288a199c3c508a5098e2fb8262844b17943c28616826704cc2c88af483c30ff42018aba82c302fc199413382c22bd43498161086a2bd40f081f5044a1f6c3d483690d8e0f5c43d80ed02662bf45608b0b167e18fc3c1888105f61ab481c91b31192044c80387f71d7e0e041bb413381da03cc2ff8425013a0da41eb91490c7e1e0c34080e70e7a311409986950bc22bdc55a8ae5017e0e7a0f0c16115ea078459e8afd158208c4213863f0f062cfc39488810bbe231c379852f0d2a0ea42f081eb07a62cea1d4c231167e1a542f081991675078620c878308d214bc31f87290f06109c3a986c70bb61d3434a85e1073e13fc20281e10d960ea423f8b1d0a123e8223fc75307a50ea65638ac5158614242998521075111a63a986c70a1211a423ec5210a5e41e2234cac3017e2bfa20cc231229218fc5658b4d160a2b8c5a286cd0e5214242ee80bf0bf22a8c429910710c21d140fb90c50b2e2d221cfc39f158a2c0458785091376100c76d439f8c7e1ca43c184270e160e7c1e9c70b0d8e3bd42a383a11196113c3cf840508721b2c2479092873f2ae42ed8ab70a12140a199cdf30bb60b2a0ccc53303310c46299850a83fb17dc04090f9218907864698ace836f105c22e416195ea0c440fe81e1165a28bc1eb8b0b16721b4c20b82fd158217fc0f2884f241e10cc07080f701e60f4c59f85df08ba2c6c2058161164a0eac42381b70e16162c59d41b7964a0eac2058b3d06f606b439882c7027e0f9444b85c90bc22cea0b0c41705fa177c22e8b1b07ea06dc13582d10ffa1ffc84e88330a8e15f40528b3b0e120e840b0887083c3078451681e115ea0c440fe8abf0bba0f5c584884f086603841e98b2f166e1aac201875b1182441c35b85f708fd078e8c5882d214a204419941e195ea0c441cf81fd109e483c070817508660f4c51b8a310f66078451981e30b1629d20f1c3f7033623048838457109e03842ed920f00ea10cc0f285690bee1d1436681e90e52289c2b986311451078635585db07ee066c464885709aa2a8c01c80b5119a20dc463880b1182115c3a6870b08d2078453a8fb9143e07ac5138a2b078609cc3ae8415075628a421e840b047a229a0f0c861220e12cc2fb8419218a1d1428b81dd03c2078c39586cf120e11f2267c79903d110662fb8f98873f2bd418881fd0a5e165c20c83f70336232442b88c70de61aac2ed884f01e60f5c9078af108ae2a8c55c8b0f016a07ac38590c9073e3ee40d18b070e82025c20a884705ee04a220cc43307a62bda0fec4f103fa2b5c0ef8885165a1aac2ed8abf0e9a27544608b2f096617ec4138597166214cc23f41fd910a22ac566820f1586115c2b083050a5e077c2ed86ab0bf612cc45d83f70336232442b8aa3016a115c2b085210832083c2fe88c72306230488387d3024a03843a2851703fa1b342b5913f158e1ca439d858b099e2b141d58c5c8ac32b441078ab8899f2b541078abc86232bd43d884cf145a28bc18883f70336232442b86ab0bb615845518a30899f2bd43d883d706221bd45968afb1612226c1eb8b09109e133c59746f595ea1ec418886f515fa0f5c5858417109e2ce407088ad15811bd657a87b106222bd41eb86f515f2115c57f46f595ea0f5c1fb819b1192215c35585db0dea2c3455c80bf15451bd61fb819b11921fdc3558457113a3e6a188c6f5145e1bd451b8a2d06221dfc39c884286230c44421c8430efe036c2b08ee68deb1bd44398b3e8deb1bd44398b368deb0f5c4398b05162a0bfc20b8b450da61bd445188b7a14a213c07091c2913b02fc56147b1916e2bb444e87530a12176c3d888c910ae0e245678ab3017e2a8c56d48b7965a22ae56c820f15812276278888515e9226e17e82fb15f522164398b3715c6083c56548738a5e3db2301c6031109133e0708521099d20ae29085fb1055215618290da909b070c3be484385fe28923b4c27308521da23d9c52114611ebe55f8b3102a62c623accb2707562cba3a0c8431611169e17e8aec8adb17dc35b4561943e02fc512447f8b222cca1cfcb4b07ae2c42022c21b008a2dca124c24904f50e1e3988386831710b43be818b073d11f623e847f0b4d14d630684e590e643121acc04911390d5641690a52385011610f8044850718142198354849f0a0c13a856d04a9027e1dc809e808b173c00e8607008a086c455884f01c2093c44d8919178632042f88b950d922efa127c24f0be20074123821b0a4a2da44438b7c849f0074123821b06b22f8a124c2e90c3d091e3028433013a483c42781e50812065c08382e9048d0116022801d0436173c303891901c62f0c640884f0be22efc5ca80e10a3e1b22022c01d008a080c10d85cf06123d9445a8c81109e03845bc85f1117e17c4446888f220e204484e824917421adc5ec424983360f2c1e6824f16dd011602282690612080e10d8a3a808b085410d85cf003a011453a8a41147217c429286050c1a223c2bf909d0a6a1d0c525856114a1011620384270436173c00e83091eca112c10186051902213c907809d01c203cc0ce81a10716092427286c10d9a188c1548045025214745bc85f10c1a223488387b316e9080e10a821b0b9e080c5b385f10a4a1d8c45b44638522) (ReplayFast.packedGroup 6 0x1afc0e5840d03ca061c113823d074a1b0413a86830415129629580f70b6a111c34c44878be213ea1e0c433094a0f0439d81a50a9d082e10581a30b1214e42da446988d2087451f43e58e620f92234cf9d01a61c8c53a85f1043a29241ae920f109e290c0ba80e108c7148c20cc6d30e6231821fac3f30831093e127920e81ab1b4c06a424983ca04ac12483ec84ff0fe420f827e8693079421980df244e213c1a4920e851f177c3a683f9017e0a3c6f988c111960d343cf8ede869f0c6420d87ab069d0f463868747116222cc430909d0c590e7620f87d6867f1c5430c878a851f1ac405f828f1be505a60b48f3280ff315c03f83070612004c1ce884f01c2320c6238b7b189e31dc1fe88ad11020f4420d88c718be202c1ae8af50e1a05341d9833e873b0e7403f83070612004c5bd8c8317f2311c25a8c77083e22b21cec07f060e313a19dd2370c4643aa03fc07f18d10cbe0c7839c80ff01fc62b432d81c222b2145cc19041e2eb203fc07f0026320a0f9c0e90d8901fe234828b060a05540f9807f082e0ab45cf835d04322c4a03fc3f105ee25a403f82f7087a20bc84e920f0876213c0798b7b13aa1a9c6fb8af506fa11dc63d428b8676055213fc26d0d5a1d34145832d04fe140a145c74d1dc60cbc14542a38bae0c42145c60905150a26144882e84bf3ad40df8f4083e70a8c00981f3061232046418c4718e2313c63b86d30a4221fa0f9c01305ee07cc1fa830504bd10ee08b884e86930ba4274433b8c0a075418642a385460c241838c4718e22fe4627882b18ed097e21d825e805b01d4896802c854707cc0d982a300260d243c383c920a60cec3558c2f042634a221dcc830d5631c21fac1f303660a8c00982cd06921e1c1e4905286931354634433b9a6a084c620400f801e2a1a162c097012600a2151c2f700260b1418282a284bf320c6348c5718e2313c20b83f7075e097a151c6a705450b1600986c68547320c6348c570ee2313a113c18708c60d220c5c137232505ce0668226821f043c427416387c609dc21d41398b7617040b9880480270a8c4288c69002601fe10c8b7a802704e400982a300fe1e046344139854621440f940f1861203c2009c49f002614dc09c82a3109e483c0c685b5012a03440c5823d02c618ca0c5d20f031a18141518433013a275c20786bf01a221542f581cb03ca15941bf818b1f6e14ac162418b8db61cca09ccb7b07ea0a8c03f84350c0a072c384840f0d7e034442a85eb16262ca419d80a5105e20c440491830a5637dc27c866108ea11c42e184bb09722d1c3c5827116962c7c23081a30b12121c4034013893e14dc151843506ba004c5648b1307ea04e418a80a482730a8c1ae801316260bf420b85eb0d7e034430284f1039610ac0f2882d214a14ac6fb84f90cc211c423a84bb09721c9409c81a103860c7c135818a8a6f10d40f9432581ea3efa0afc32502be14da26ac3af18ad12d662780e918ed0b1622384d485470b1476482c51eca311c62782c50ce20bdc15183bd018a2fe462f8c77083a12d44158c7f0c6e31c2338c1070589194662b831918bd18c631881c503763a7a318ceb703723dea151c2c50546177657a8bf9041a2dea2becc791f5d15ce05a847e8adb0ffc796456b9e8e3cfc39f8f448a8f0ffc35780bf0d6e4424740450385f63c12151c1e51902091c4278fb905450b161628c68818b031442744418a560b821cdc3cd0f450b161628c810a8d0b161628b8d0a0611042a382c51932322c17e84170736275c427920f1956329407081750da61cc419887fa8a8f0b1428bc43501dd11061628b8d0882140e10c8b02888310d41ae80ee858b110464084410a060bfc1cd8219109e2e7c5eb80e1082e0ed416280a488831104281447f813611fa285c3e9103e0fea281c5031902127a281c2ff0736127c42780e10a160ab428189d70a2d140e2a3920f109e0ab40ba80e106623e3c41690a510c2166c2814547855a213c07082ff0a2f2c4c5a184191651142e42780e105fe10d41ae8b131686105c36287ff10660c5421e4503855a140c6738cdd1986431c671450385fe1b1463b44ff8d6609ea278c0e70ca1135617084f908ee12ec01444b581d21b4c3e287d92385127e21a815488ff14ac09044698762315a220c435122505ce0b9877887c3127c3ea87c486470f84098c3e7064604c221cc15d03b110be07d832686ab0fdc1d182891f3d07ce0f98d2902660d54617842f179e0fd407d8cd705fa105c4eb884f241e0d7469f80e102ea34dc68986d3075642c2217cca105fe0fcc640884f06ba335c0708d37055a344c20cc26d0da60b443ff88330d390d560f981f500550b16369835481f70c1413980fa847f1adc88f874283e707cc6344089881e09cc15990db08620b7c11f80890db21b5c16285bb08810fee1fd872e87a70fec21c870f0ce10f0e21c87e707d103ee0eb842f01f50c9e3c3825884bf176c40e4091812200a212cc60508661bf20f9c3c307a5004e218830504e6103c00980f908ca1da419381f304be1b6412c43d382662dec1e98c4f07ea083c2348bf9109e038419880a5105a441c20c446993ae2fe220ccc770ada31fa1e9c13306ba1a2a138c15304e10f1607486b686d710b48998ea506d61df21e1cb7b041e32045fc43a987623e3a1cfc6b707e2219441b83818762)) (q (ReplayFast.packedGroup 6 0x139630284c289c70c14139840b1e0101f603e8248835f0c2406886a7035d13662e885d31595135e2028726892b1fdc2b6447b883e17d45ba81f3086e148c400867b17bd024604a8090887300d445a44198d862b8a208c43715b50f3e2e885d316cd0f062e985cd16c10e3e01a810886db094c01a8c0504222e42010c09b0041094e1298035071e0db46b783c10b362fa41088b7f17d208442fa85d108022e6c2a988cb10c6064c30643c1861247621c7c253006a0db43328c0f04222e821b6c03506da085c1088b9486db301c10e8b5484d3174c2e68b9a84a700d446c41938a462e6206ac2ff15f100d6134838f241e0f3c01a80d51966030465d835d19621cc40ba8cb70be609642918781197a1744306888d10c243142cd8cb882bb11a446540d58782109486f83090872064c0c683bf0182101413281e5109e0354062810f01ae10ec12480cb01e616d41f6815d04a60db425743c193ae33341328cbf0e6217c4907817519922e542e985230c1a223443081810b36332a1c7c03514cd0dae46289ba84d300d4573821b16d500d61e7803504d210cc1b5920f07820e3c12c878108220c2420381cf0895104642780e106ba104420c8cfd19de236c64b44198a4617cc2e884370d92323a208c48f174e324467f8cfb080602fc26b438fa41e05d442780e106ba275c1c7440d85f61b121e0c36b04d2483c42780f306fa02540c68605086602744eb824907771814219884f0a5607ee252847503f612ba1c7ccf519da33c45d285f10e621b4c29185d318c10dae01a8ae9006a086c5b64363880e1802160c6050866179c27182ce84f7086c5d24269806a29a2127c28703d107be3828328810b28a410d8a40806b0f3c0f284330c0a00d40428fb1109e483c04e80f306fa057404a81ef080a0efc86f8107021e10ec18480d507da0924127825386ca1fac2ae8820849f090c02981d1095d09261dd91e103d107be907884f086605d407082651f622dc42e98c630be6319c2318c5a81ab213c3028433048a0ba484c81e8810b00d44eb835d109e483c53a817501a603842f88a6b14e21e6c20c403588660f3c127884f241e03840ba8035081603540f7830904d2112c0428ab50ba6121c5788af308c62baa065c60508661b5424a81e8810b483c2198605013a06b409f81c707420dec0c1878102ea213c07081e5008a09242f385c909c602143ce84d904361a9c38480cb03d21ca43a388b3213a45fc5be424984361fc45ba85f30c0e2de45b788a50831082e3698c6083df13ec57640d58816213c07986050866079400e87c91046082c3018411061208f40b982b10d7a0f9c23081e901ce0354287816709b2032c1b340d58e3e0d9c0218020806b213c079920f0c0a07941b180d5080a091c124831f077210840d0865706d609ec3518625006a440206ac36304a6121c9078175109e03cc0708605086607945978afb157e2ccc2e9889b0a8e1b4c29180d5165a183420682c1111a07bc27082e9071d0d8e1298605003a0d8c2088af715e210dc572438395862adc21b8aca86c70f0442780e1165e2bec59185f31136106c36985230a05094e42780f3241e181421981e509ca01141b184050822092418f83b9084209a40d082530cae0dac13d843b05ae189408791352201092642780f30866181404e920f06f609241f783830b3d0d8e2728045109e03cc90786050866079423d8363081a0b0432684ff03dd11ee2728045109e03cc9078605086607941b1840d0bd60b0418f84f1033a094c23d42c18bd6103404e81e506f60b3c16082c689cb153c00e860508220f0442780e104362dd42f986d30a4611a44008b69086e0bec2728bba8a9f0f0442780e1043614e65df8b83176214de17d86d30a4617cc20d85038d8a11a4400436384360d8a27dc21b16e1082e303801d04161e1c3e4436386c62f1a271c5c30a050d8e5df8437170500d6271803506c5093e3f186050866079427d8723049d140e2f384710acd13ee32784fb0436294451e8437149113ee51b84e9944a10dc5184495892a49aa272c41b0d89035659b80d515f510e621290df077e453407980f7022610e2234c86310b2426c30643f594a2265c51e43cf87ea0f3c10e8b90879f0fd420b846913ae0d74427920f01c205d410e8ba717562e8c17e85230be60f3a234c21d07ea11a225cc3ab07c911a610f8aba87eb0fd42348265043a2e4c5cc85f313ae483c5ce81750e62148c2cd8b9b09ca3b4a234c21d043e2ae21fac4690972275c1ae884f241e03840ba83f5043a2de42f8815716ea1b4c274910709c21adc3988bb289d3223444a860c82af14940ab44d58a46173c36444b78be212dc274852517910fd625c920f109e06343038435064e0fd435f84a487eb12e44eb8435043a483c0c6860508660274223884f01e60df40ba80e106ba105c17e84d507ea17c42748b8717020f3e36983ab0e621384416888d014a18341e785a5071913a62f883f3096e2ed4398869d105a20d443088630aea168c30643f5882e2f545dc83f51715135604a851d061a04a225cc21d043e2ad225bc6d30a460bf420b826d109e0384362838d100216943aa44b58a462f4a1d2cac11586173c113c51f0c19082e0e5871b044e1c6420684b70c0a10cc1e08461078e082c0f442278d7e03443e0920f0876062c6fb420b81a2) (q (ReplayFast.packedGroup 6 0x3ec01a436d81a2102c19586bf10aa0e3a0a9c59b02a50606291803e82a70604108815316d106060a9818117cd054e0a9875702a60604529434f8d5a30c20f9ca63042229420c2ca59042229020a9c595011e06140c081f302a608440c08185011e07cc0a987f10bea181c5be833f914a00fa0a9cbf516a22fdc0a984ab17f507ce0f982110fe22ebc5d484010aa6232c43183a3174d07ce60d8b57182e30542f889cf0a46304a0c2c36d04220db41a783930b5a07cc5db8bdb030a3b245cd41f38b9a1e0435081f3067e2de20f9cb9303e62ed21b6c34f072606041b685ad03022fd40c08bf7096a2fb21b6c3c116c62d841b685ad16b10db60c988b910c60e8c5af434f872606040478beb042216b45d58ba917461e041f086a1174e03a41b6433f8e1e0e9c19f418f882a238a0c2c1df030a0d3a0afc18f02bd07ce20f82fb074616140f943a38be618a2113c5f3044d0e4e0c08108870f0e1c608821117490e1e10b821d16ad06560ca867286fb034c2f88a41007e29420c0c59b03010d3e20d83190be20e9c398834f06f216bc1db428f8b1e213c907818d01e60df404a807d077509a628f803e83b71d5440c41938e1e0e1a0c0c26903022a040c980db0c0e076c10e8aa90ed62a8405f80c50a621b1c1a38eea83b709a45258181a41e05d442780e113ae0d7413481931026076c10e8a750a1617c454e8181153d076e4eb82690326204c0ed80c514ea055c1fa41db93ae0ea41ae81db14ea483c0ba873102ae14d2134c193102632041ae89d7006a09a41c981dd043a0e8c1e98d1b194e34c4670841b018a09b41478d4887a700d41d1920f02ea0d742f883d3018a104c2f8846306ae345a231c51f004d104e2f88d451a3a339428f831908360e9c39882f58c1a0bd41bc43d3909e038464d8ccb0a8e34aa1d1c35d1a4a34e468780c506ae34f21c9c26919020d740c98bcb17122e6c5db8bd307262f04062863917bd09a642780e1190200d44eb835d0326204c134821d0746104c23180c507a611b43088ca287a732b468f80bf06320e9c1e94463993a333469685f30a8d104e1ae8d271a22031418c8d41074e19d21d1cc81006a054c907884f02ea03841ae85f10a66126c1d181810826031425a8d18882712d468343a3806a054c299849b06ba0e8c06284b51a290e8e01a84b51a0909a664089d706ba064c40983a904d22e745dc8bcd17162f5428f8393178603144438be28727106c136884f01c20be432d42698752483c0ba884f01c200d41ae8269072606045df8bb5018a0d5c5ec439386ba2ef45d980c506ae2f42134d20f02ea213c070826903022e1c25b8b988303147c259860d111a441c430851907260602134c035086a2e14134883510c6055c306426987f22e5c5de8bb305f20e8c8c541938326174c2e6860b1712034c2e985cd0fe216842e585a517a63204302884f082609a40708803082e21aa0c9c08f0326118c10e835d13ae29d42888a9115422a640628357156114460c98463043a275c53a835d011e14e4285c0c50a6617c42858153093612d454d450b811e142c28887628a7329d454584b5152914462918a8e8a172a4c4408a7a88c7064c525819313ae0d742318a750e2e0fd62f8860d111e42741fa4463a41e05d40478559148229d40ed8731030221f440d888314890e1e1d3878a8327064c907884f01e60df404a80c100fa06341dd4357874e0e1a0c9cc81006a023c0c9821d109e483c1ae89d701c205d41ab84630be216ca231c5110a1634ac2318d088a23342c696841b0da6148c2348801081a3272285c4b507d21bcc44886291a0d12d618c83a70a150d5e65f8ccb199a1ed418c850a83273204427920f06ba275c07080f300fa0df404a81930a722e520c9c3a9006a0fc40c9841705fa0ec41ab843d079f453c30643a98be214421abc2fd07e2105c1d8843d1062460c28e84b50e1e1d2c346875e83272dfc5cc8b93032617cc20a860d229e0ea2047c08f0aea0d5c2c4859f09b208541e7459f8c0e29fc48b45898b9a174c1e0821515890d5e04780d306560d5c2bac08f01a6023c1958575006a16242cd87f10262200a2c4c08f0b9a174c10b859b16c115d63e8847b990204221abcc81087103e6457821b0a462cba047c08f01f20cac173cc810069023e047810884f330a410e8b6684a712fc1ab41db952a087452140f98fe6023e195808f0872076c640808f0e2503d607a80f883b7023c45a409996be086c56d408f86560efc23d8253084a00d486f87d1065600d40478fb1109e076c90782e300fa07a41439233013229d453285f105cd026604c87c684a709e423d886f17ce0cac3e88253086e2fca23dc3bf065611ec01a87d1020e29e223dc27902622fea13cc57511421d5c108847b04f2166c19587d104a62e2421b8bd284f311ec13c82110b362f7a23dc32b0eae1f44129842721be0bdc13c853f042211ec5b4457583ea042213cc1f5021204c619581070f020efc21c86a10075026628e80990ebd00a621882df08160c1406880290c860232014c40b04e60c1406880f509c60adc4128131005103d613c80f50976032405940f98a560b14093812901f2111a11cc52b22a904c607c8130806300c411c42438d562a8a0b3c16704861f822a7c5d30b9e2b02281d08b20ce15bc7c644ff86f6483a27dc7291de9) (ReplayFast.packedGroup 6 0x6cc0f78099241e213c070815d06c6067c26f872903d20cec252415d973a2f541d48f690a461b4c0ae409981c6174400d81b3042a3da446588630746026216ac21516bd0a0e10d801a81c709a400d8027036607bc10d8be31742038c7dc8363109e2f645dd8b8f01c214da134c01b04d2174410d85f10c0e0cfa134c01b0443086c5be40e38366038a013c01b036607bc10d80270e4629d2013c71706f9006e00d81e1006a0cac110826903020d8c5a68ac7090e009c5a04269944608860f080350656006c203842701820d740ca421186ae29aa0cad20f031a181404e884f03ca0a0c28683ed0e0618ac0ca41e1916a0304437401b8036213c070815309b208840f08af9132e232c43183a3161907860a9808f0036213c070822103c200d416a826903ba084457f85f3004f148c013421183021d344cb826d086e084216ac01b109e0384110815309d108e616a90d6844300d40a98b05162a28dc1fc826d05f606045a68b451f7217cc29186d304422caa108c8c109022d047dc8b268037054c134801b01c60844208823885ab1204460427b80de06a2110c31908360e342d882210b5509a61c18ab884cb086c062423991ae45d2071c0e311aa106210bc7af03b6222a105c7af04f6076e0a681511781060617381db018206041058357164d082e2b4920f00fa213c079801d033a082c0d041818302076a105c2c5077506062e885f10301076e08480c115ed043e228853c8213030400e8559190209e442780e10c0a10cc04e85eb0be2042455f8b2f01f2174c36983a3111a223c883857f0a320fa42588b3108a2111c11c4109843a2b0c29186d305aa0e02071c215083103160f7810904222aea00ec01d0182228201fc0e30f0200740fa80c1008a08443508f6515822ae4184801b10562b0a00ec0c1008a00fc071830702120c2400e8ad915662b443fc8ace803b0c1c18480c1003a0114062810f0876076c5858b3915fa10dc59f41db8d8e01141b68ae70706142477580bf042d03ee565821d166d038e0608607122e3204134403f8182011400e803f01c6320456f85f115b22acc7b280fb15c5038e23d803f818200740228109007e2b6456f85cf0be214940718f650415038e06080e3007f0304022810904d23d940608265003a0114243836d03b600fc59f41db83b6213c0708f650182099400e8045090e0db455a860d01f6223443a8b4483b73d940608265003a0114243836d03b509a6060884f01c2011413c8045003a09a42438339043a2b0c35b885b07490ce626a8b2e86472ccc10e8ac684d32b0410e8b2c842f00740228487042e2bf457f8269160909e655c821d1611082e01f8ae283b7011401f8b14821307bc01a8ad281f7174c1b540c1818208440a9809b03b60c14084862101f60c8c0608f650416304c60d85f3139e166c60a420b82a6076c18281091eca026c07d83230ec20e841cf80f1080e09cc060859b07822fb42f98319044e30f419e8c2c8213054c0ed80fb0211076e0ed820b02a60e3c13c8309084e437c5f54279841609e40a9420b83b6054c1058309080e109c22583a11eca03c406085d30672166c1e083b707450f0660e8c39141e30ca1dbc88f213a435c5fd43398612101c213844b039e483a105c33904160422113ced30f420fea105c607064e213c4eb875301c2030410e820b199a34b4468822686730424060835d0b36087462d84b518c90c8e28e8525025203443fa41db842203020abc3390ed903060a9815701e22dbc1e783b702ae076c1918f6906ae230488380c10bea0f145ba432386462df20edc1db16d503065a880c116f10ede0a981570612109c86f8b6c83b70c8c0a9815701e2101c18482730ec2108c1d083b7079e076c5da8bbb0d560cf40008f6083b70f3c29285cf076e0f040a9815706460c640ed8b75080e1d84139830907420cf42ca8be2867b173c1fe870d1ed21aac19e88c90466215c62982b0879f054c0ab839f16e50f060a980fb16a10ede0a981570c422db21cfc30901a20082191c15310a2055a0dbc2fd036d076e2fa81db0e29055e0ab810881130c14218828f05be022418186a70d760c8c00090b882af054c07d83c102ae0e7c43b8bbc873f054c4eb920f02ea213c070835d0782055c07d838f076e0ea41e78bd5073e2e721e7c3b10b9e0fc41ef82fd079e462a1efcb9307a71cc40ed88828783181c0aa84c1076f054c10587530c0e10ba123c8b50bb906662eb8198818b031412340eb8e1a03aa113c5cf044d063e1f8818e87271764248438187e20e021c3c48b109d0db639b813282cf1c740b3428f819a138a132c0450a9d075e0eb826482730f7c09c40f1880e03c20b7c1e502dd085e414813283df0cac21c4141828207ba022c1b30089082e0a98607042e174c10e828f005603ec66389d706ba213c9078d271a46227c68280e102ea1cc42f8820a851f084410e81530c0e0db4147842f18510db60a9832b04f30e3c084421782a6181c13c836d042e00ac5de80fb07e22e5c4eb884f07522f240ab80e107021b4c16a421782a60db41478797178e085c5b380fb17b22e842f985230da60bf41ae884f177603840c782d588d220d2147c10902a61afc068840f10aa072c14782d508663edc4eb835d0c0a1b6c3f2877c86db0e3c1c3427982a60cac1c787ef06da2f1c10b8278871f))))) (q (q (q (ReplayFast.packedGroup 6 0x31d45d0438f87ae0e446648fb9199a17dc1c785cb0bca178c6358cc7172a1d3425981dd08060c421c7c3910bfe10ac103819d1f7214fc1eb8ccd199213c429e8f2f01e607942e48399198e12fc3cc869b01be1dfc6358615071d0e662158f2f0bfe081c7dc852d01f90e461c88c6b07ae32fc2ce8b09075a1c2c5ca8ef50e62164466643918efe17942ff852f0c2d0e3e35585d70e9a14cc1c788c10e010e3e2fb85210966397c413438d85de0e6c458419388021d6c44085d703250e1e0ea830703090e0e311855a87031ab43558c84869f2e143568bd0848309041a78bfe86fb3cdc0df8eac86eb3aec0dc8f8684bf097c0e281c11d2d0dc60db82ff039d0d8e28382f4820b102c1f682c7020a03341b141d9825608d410782d6812302440ec436d8dc220e437386ef21010dae095827f137609e21b4c24b06e10d8e1ed848886170fdc40e401b80360c2a1abc01b0ca101fe00d807e8027006c00942e580360b92099c01b02650d2600d836885bb006c16e433780360cda166c01b05990c5600d8314857f006c15f433180360cc2156c01b05590cfe00d8b02867b006c645433980363032193c01b16250c8e00d8cea85eb006c29342e78036350a16bc01b17c90b5600d8cc28547006c686429380363482146c01b1a750a2e00d8caa8507006c69f427f80362d9213cc01b185d09c600d8c1e84d3006c613426580362cd211ac01b1a69089e00d8d288443006c64a421f80362c7a10ec01b19ed086e00d8b28842b006c5a7421180363262105c01b195d080e00d8c0083f7006c64f41f3803632a20f7c01b15e9078600d8c7e83bf006c62b41d58036313a0e7c01b188d072e00d8c5e836f006c63441a58036320a0cfc01b1789065e00d8bce832b006c5d6419380362f720c7c01b18f5063600d8c70830b006c53b41818036351a0b7c01b17ad057600d8c7682af006c5cf41538036333a09cc01b168504c600d8c368257006c62041098c2a12ba081d1630205041e00d81330432083457785211841040e0178f5a81ff09cc3c690da81fb03cc03e8433033a068416281fa81f70f5c11b40f9886204ba075c4b3046a1d12071cc810036004c19340d399a20f5c61540c583be09fa047c01b011e167400980a50036004c06980eb018a038a075c01b00262f948608b6481a7006c14540c587620bfc22186ad01d607ac146409980f24782047c01b011e031404c8be1014a083c61f4099818a02641f8808f01f21be41eb80d317c6347c674869d105e2024138859b1a91034e04c80c501f20f5c37c857901a6177c22e82fd1899034e5ce82fd01a503e65bc820f17ed034e1d889690b322f6a062c01b011e03140698be5014a038e1078c4081a7031404c808f01a61be41eb80e3241e05d42cc80f90702339425a8cc481f320b441788110afe21b41f48d1c81c720f41d883f117762e84907873106321a740ba8fc306f1034e062808f01a6083c5fd40d3818a023c5be40c58132023c2ce80a50182435c46386f307d2006c107859b1875030600d8b7a814b320419340998036023c2ce8c95175a083c2178c18811f006c2ce8012810b006c5fc4045808a31f43868c54808b1c2c3878c58807f17e40ef874d054500ee3c88198806b006c697402781a2293a00ec7090581006e0f0801d006a320400d87f2803b006c00e821b043e2dc200ec0270656006c303803b0182245c302810903aa483c427832304f203840d284f5003a0fc410e80a5158620d42f985230da611a200ec01b065600ec0608607122e483c01381090646069427a884f01c218140ea8279003a079455f8b2301f22cbc2e983190be61b4c1138b310a1e12c4424403b8036181c3f187df06ba275c9078a7502ea17c401d821d0762034c5218319082a1cc41e98379102a204441888b1031e1bbc3a4403b8036181c3ef87e313ae29d42f8920f031a05d40138153081e213c219860506ba0cac54a83190e620e9c01f803b0bd20e6402281cb0aca05bc0ca4045952a1f8c0a9840f0c0e1f7c081804501fa05bc2b2814102ad011652285d3153a2a14292841b05e900ee01d8a4a807f1cc48628879032500ee25a8aa0804f00fc01d801b0c0e137c3948375007e3da44658863004e00ea01fc221007700ec01f85d10036181c3f1891703023204907832304f206940db832b09ea1f8c303891703020c8c2e88b230e1a20342c6820a807f0304391803b14ea006c06086070fbe0d7401f821d06ae290a01fc357152900ee01d803f01820874528403f80360304552403b803603ea013c5d104360e8c16a401b8036009c64080c11169009e00d8427007e1c8c01d8605004e0a4c31082df098613fc07f4027804e29a201dc03f00360114310803a808b009c0c2403f82a6023c04280278036109c01381e50c0a483c04e803f080e1c8c3b0808d039e04aa01fc20302a6006c0138387146e3da4465886309b20e8c51840278036009c3c084f702a600ea013c027036600ea013c01b0c0e009c391876114ea256c0f983bd0421009e0a98a228037009c01a801b018207bc13280450189006e0138035003604c40c240278656006c3c08427027210240f081970ab2489c01f8681020e3d94907884f06920e2c1c887230fca1e5416b87668037006c0d981ef004e00d410d8045842a2d5a013c28301c609a400d8045004e) (ReplayFast.packedGroup 6 0xdb415580430a421bbc0b084710319010e427810d022a3bb40f580431e9d02e60f4920f0716072c00981a50e9a03040ee8605228e112402c81cf109e03cc0f28425013a05d439483a101ae106c083810504d6100c460834d06360c740ae86d301c2429416982d1119222a464082ef031e01dc2ef811302221a9c14d81290a3a1bc4347852b031a0b2c05c80bd024607c2088c11106d9044e30291470892213c07981e5084a027408281e90e520574070920f02ea082414c8129022e147427081e0820f072c0ef83570d4a435a021c04307dd03f69078425080a00242258605013a045c0e390df0f3a0d4c16040d79902075203bc605084a074406581670601016602c805d8026069202cc0c102ba320442780e103aa224c0e5405580b2014e2838def06c50026004836f03de0024184838e80130024029805506de0c1418486cd00ee17fc21d884f0866483c0f480f30b2e01740e88591050e03f40de407780ee070c3698b5504262e5203bc20d04322bbc3698c068013014c1b78305061200241768c790a5e044c427825c80130024029836f061214bc12e805d81ae483c0f48587095d00262fe836f061200240e8843304b90026329865900a601541b783090a5e37dc004818b20ae40fc08383c70c96483a004c52f00aa0c1413e8009031212b429781871d763ffc02e81768013165c02a836f060a0c24083884f01ae483c0f4807724be0022089c113095e1a0c2c891b0820f041c0e1852116ba084c5de41c396be084c5df418b838206ec0e28f4b1efe3ae409b80430b2e05aa004c631001206fc0e28f431ff604dc0b5816d019a08f47748fc1099a08ba004c63104fa3adc0e08e99026e05ac0b680cd047a3a4475384cd0011061e0c382610a5e0dd20c3c52f1d7607148224121876a1e3a029c36f00a60c2412e40538a5e061c09080530bfe07941b7830906660f1c1e484eb0856102c18f805106fe0d9c25f86611eda0e4c17585630f95061e427830906de015408983330242014c1828f6d0b2e483c0c584330bfe07940c381bd03a2070c2c8845f06f613c43dc81c90b92184c2268f48839312fc3cc869b04be113414841bd8bfe079431386250f7212fc4e98236830f10cc27584790c060bb4127412188e60dbc184812107320f1a090c36f241e062c0ba8f6d01a2128c09080f30e2212840298055060a0c240c380e70ede06f20c5c55f031506f60e1845f0e4206f42b541c388160d7c1b2855d23b506f622f844d0b1611dc27581bd029a086462841bd96ea2df45b78b7916da17dc39883d0830f483c21985e301a217fc251812101ee1c44250805300aa0dbc18481e9037a11840e181c9059e136c12f818708be0a442cb844c85233cfc36e8f4280a7079414f8291053a014c1ad84a3024203cc14a405586de04cc06885e30a5a01541508291053a1eb46fb84f900a60d6c2e3839b0946048414ac0f708660b1a02ac36f06120fac1b781330a5a0ba46fb82a5052a03448b7920f109e10cc06b80f707da04f42da80550b220e640e442e986de04cc29680d1060a0c2417b839b0946048407080f3241e05d42c8847509d62bc45738aed15e62bac20b86d30e620eac174831106f10e765778ac287370dbc18483ea872710b44264391827e06a21c7c1b704320302165c6ab059626ea1c0c52111790dbe2ce830901c6055219ac20f02dd03a607486ff073909d62dc85be816709d406380b3097a17b2039c5fd07c609cc13b8073025d08063c1820083fb07f40fd82fd06790cce079884e822b04544274117909e03cc21981170c050c461ea83cd09e60b42174c817102a1ffc418854c85af08d417e8322842b08d416b82190429096617e8157044b086419341fd85f60bfc0a94183a0721ef4818417385f6073a0b0c6d31fd2002482d40ed936e0cca075c1fd01da21ec1eb81e50b2e1e0c8a4863f0d2608dc388859104b203ac073833b05d2189430e81330226108438f838b02da097c2268045066a123a08bc309080e05cc3a740d381021e0c06980810bc203b42ff858b0c2e045c075c3d7188a0dca069c08107ae0894188871103060e040698b9b19b6334c0b08c8881a703ac04081fd06221c440c186c707ae08941c0859d026621ec069847d19aa160c31f40d387ae07d45cc80d3190e05660a7844481d70f5c11283110e2202040c183810b3a04cc2b4815901d60dbc65b40eb844a0f5c18887110102060c1c0859d0266056407680e10bee14cc2b485d70e9a0e3c8a483730d9a135c07581dd17210dce8a483730c7d0e3e65a836fa29218fc26b837286231e0c0404225810207f42ce83d719ca2c545d085d9029e1e0c1eb808103fa2e8466f871103063364646852109660ffc05f86af06dd07f621280ed0bfe1ae408b8224810302041eb831103fa165c6654311810216741eb8597161d07f62cb808107ae08645cd4081810216441eb8c4c81030e3c2ce808107ae2c3410c8b9881030e3c2ce83d7241e05d42978f6d01021b340f48729062204cc10c81fd17410c467b6920f0bfe10cc42785f70ad20f5c1884081871e14bc7b6920f109e17fc21985f70ad216741eb80810623178c07e82cf09620c445d0821916290c4618884b917250c461fb85d70e9a0774188408181c217dc09983910e8a3364040870b118e1bcc1c98b968723217484e8219172e)) (q (ReplayFast.packedGroup 6 0x42a059c0bd0166402205ec6ef0dca411205cc37d01721b7c75581bf1e6902e675781bf1e7102ce371900e8147004c0c2409f817a17940c240438366010a04dc14d029e324a04ac6cb089a01147a2408982421fa200dc33905f209b4009812b003604c422b88ad0d0e09e4070857280f714cc1314071984a08345e140678f06135a02dc3ad0e160e343a340278bc614b434a40238dde421a00ac9190042245a007c213010900060c2800923b20004006c4270171000604d800d002a01c4009843f01e2101c000800f016a034406081a502ba01ec0c6400f802600241588129023e09dc070800f004614ac1544023856a1af42ca80890bde07540d2815d03be08fc0c64001801a005407880130012101c000811f001e092c412833704d603040e581a506ae077c042840321ae10743a6916680030034078835b002a01c4009843f0742002420380cd018e03443348689052e092c31386230c4a0bb400085bd0b6e17041f68317023a159c0ef8013001203040d2822d031d00063be873d0b8a0644011832907da000402d81d5034a05740c681df010a07e40fb823e8047079c2c78252801b01c4009843f01e200242038273012a028c0068027056e19b4066824b0c460ae43b98697019a092c31280c70026008c0f3809f0119008e00482730496188c15c80130aae00042cd82dd1ce61bac714400d8012101c35380670f9a197c00081290022003404683290c5e050431a81010045028e139801300120ac415980c701a21a9c3a88001057202343b986d7013f05042cd8252812b09cc0788009012902261b482ed050e1df2038c0a3030900ae202809e805300ac147843105be0c0c1398009011200a420580b301fa01c4297812680f7177c165402b851e10c416f830304e6002417880890052102c05980fd00f6081408d80ff016a0304081810503b20b24165802a820b00d41078130820718840998103041a04c2081c20d025609e416482ca81fb119408240f58692089a076c3f7080207ea071d20f00ea213a058c0b107d902562358095021a1f3a052c783013b16742118307003a03b202ec1b91d2d0076183805d08461ae41eb801d0f061cec3c485fd0f86114c2d4838b0d8e04cc04e80a5016e08347c8817b16f102965f88be7014a2d4204ecbfb041a2df2048c20d0265017600e809100ba1ca44e580c103be1c3477a40919396077c071830708460e8422583dd013a114c02e801d0182435c46386f30e761dbc0f0832505e60fa41cb818f02be059404840e39396077c1d981ee81bf1964919401d8c7e007206bd0290dbe40aa05ec5e50025007600e83bd017900761838453003a1e0c060401d860e114c00e878302b9007618384530f061d840e783071e1e1024214845301ae007405e818d065e03d206bc783034902f600a8246816f02dc3bb8c72816f1ab43558c42814b00745f9409d88521fb2047c021025501de0df81b91e49016674d81b51d41010e10b81db17490096365816d0205008600a81b70086009420b80770042086402c884f065a04e202cc01501c500860108077002a004c052805880ef010c0108015190207f4012841716d21ab41fb884f02de038420687fd0ffe427441981932316166c18a40259902055c6408021067a010c01280770432116c19381d707560b5203bcc81004a0ab40eb8224804b0054010808f004a0cfc0fd821916d1009600a80251902010c3a684010d5a01dc0a9821d04da067c0ee89d5118212047dc82a280ef02740218015190200840fe8076813b010c356808f002a0094640802103fa0994193821f1f72105c13683550435023e4eb802480ef1ab410c8157032a0ebc20b826d05121bea012c04300ee1ab400a8c81004207f400980b70676009203bc015004207ec0478b6900b3086419f402580fe004c0124021804200540098059014a04ca02cc0431902008402c81b300ee0ab400a831504b20b241fb881d0d5608640cb407780b210cc0108c810086005400981e506ba04cc03b840b063e093203bc21907ee0b240ab8197032a0bf420b86ab075e2072010c02100b300540db40218012034401080c1043207ba021cc81002600543c380df244e1a0405283150c0a10cc02181e505ae404c02c91570db648dc3dd82770445016600a8013014a0c543c382d7046a0c8c20b80df0d9a082c02c86fa80870054009823505ee002410583f300860a4c3c380a5062a32040f1832280b322dc416404380260d7400a8214803b177c05f82ca802b035c42780e11902004c060815d034a1b4c201804305da00540c68345033614842598381118205cc88381170e0e17dc0f0401580260694060884f01e600542128605013a483c02c858104910056201884f241e00540d081a30aee072c0f081ef0e620eb41778ef5003a063a02cc0110179010e06b80c1109e03cc907842503d2161c021807711921fdc05c81cf00b215b40ce81a1031a02f604b83ba8173002487040778026069444089bb13aa073c0d7818c808707a439480c10026069420180d7241e05d41d0838b00b2072c0e7841b020e0bbc0c78043137627540c686a701f9010e0f4920f0716320442780f30c0a451c0ba80c10026069439483a101ae072c20d8107089201640e781e5084a0274082840305de063c03b83e704d6057436980e11182429416880b9022a) (q (ReplayFast.packedGroup 6 0x220446088110cea0084042818f0e2a163c0f0404d81460692006c0c101e2003400081cf03aa09b405181df039601340d2400d814603c40ea8185000200241de8173039e077c0d2800d0e1a1ab437b40c58042091a006c1850012008404280a3034a00340e78427089610140ef83a7018a072c00e81d481e300840aa40bf801214ac09480d10575013620181dd0e9a08e2023c009008e013201dc03b233902460488403080e061431f80b10e520e841778a728123019c355818514ca036c36380bf0f063bda033c06714ba03c454680ff153a291c0c28f6b012103c60338a5d01e22a741078a4681e303c40998a4700ce083452e40f1830a03c42cc8aa881e3291c0c280f1152e3d7455583fd0aa6231c37983e9040229d2078c1850b2629d425a8a4680cf019c54681010266061407f8a9d0c362aac52383b30e1a03c2033c1010266061407f8a9d0c362aac523840300ce2a5c1d6863f0e520bbc2cb8aa8820316740c240ff830a16740998219148d03d6948863f020d0136026812881e313ec31f40ed9556294405f8a8281d305e407440d580f212ba058c7830a85019e0338184811f02c4080407180e207140e08e9280e33aa40df8f328027095c257400f8252002604780d50012003c009801b80e2084c10c8b62801f1644007400981e2035404780130012003c07a80ed18d62d6c05e801b0b2e2fd2076c0f5011e03b45a840f581aa084c07a801316e103d610680d481e321cc00740ed84320356007859d00262bb41c4808f159902c605885c8816b09541bd80dc8137105c22d88ad0eb1025664d8afb00363272047c0131902041a043cb690d5e0d3a02ec05d037e06d474e405d80ba3c8a041c09b16d10036006818480fb01f42b88248804300840c2407f80fe07ba016c52d005a049a03fc54b0265008e3768022807f226c06a8b08806b05b404a402b8056129c0c4402b8a3a020c01a80ff006a3b3c24b8fa709423e94266802b18f21a447d786670a0a05fc01dc86705e900ae24b8fa70b3a00d42508fa50a3a194c33f8fad238e00ac7b68346806b125c7d3803b0b2e16742508fa5006a06e40df8f5f1e5201248ac40358066017c04381330f4e1ea426090ff10d245e401f82f4805700cc28e805f0106049c0158035010e04cc3d387a5098243fc8bb9179233a00fe32085050af900ee24b8fa709423e94019851d00be020c0c28127005600d404387a70f4a43fc8bb919d0a4214148bc82671f5d00d633786771f5e03947ca402b9d46049c09481bf03723ca42648f5e8027002401a80eb001e004c5f3803b16d1004e004808f001e02f48a486cd00fe00d405b80eb00560bdc0098b7317e200ee106803a802709b443f8df3119216442cb87f71d0202d400984c516f200fc5bb40b596a2004c5f8408f80fe03ac0078bfb16fa08342ce8af680ff08c40074035804e003a00dc14f003500ae01a802b0012003c05e91490d9a009c18382f701d630241c08c0a806b003c0138035007716740994035860e08345b5402b801e0c1c004802b01b232340758c0f004e33645d080bf006a33a41068b151ed6166465e83c319c900d62c9820d162900ae0078231001e002401386c6802b2fd45318a5d1472056452a401387fe3caa007c07f006a003c0eb849f0025003e00980150042003c09940138012073c00a8013004200ac173812b18d603c41c3402b8012005400982cd00fe00d408b85d708021d6c46388c90de61fdc08a803b06ee3a0411980f5005605140ad808f03320a0a047c56d018100ee004801500260b3408b85d708021d6c464885700420e1c11380f5033e044c0824035806a00ec047802104d1023e01d808f00420b92047c009002a00ec04782f7022e175c04780130042090415f830a811f004c047403b806a06dc01a8009002a004c08b81a503ea14fc009833101d900d600a801300120e1c010803506d609e413f8203092a232201ac009039e0e1c08b8009002600541668021006a175c200875b11824294088815c806b0e1c10582e701e204aa00ac013002a069200dc03b0aa5005600480150d5a073a00ac0150012073a00ac1170bae002405e875b11921fdc00a811b057a008429f807f06ee3a0411980b50036106c20f827104d20c7c1dc840506c200d4123401b8236045c2eb8009017a1d6c13688c1214a005401083370e9a01fc1a683170036091c20285d70eb623243fb8e81016a0ddc11982bd0a7e0efc1b08035877e10140098427089e210400383ed006a03be08182e0806b198423f871f0c6a091200dc021006a09a200ac021001210d428b86ad002a046c21a8009017a008408b85d70eb6230407790a5057a008400d81110669006e00d827e806b044401a4117822e063a08dc3870042055208bc59b022b008412340bd880610045b440b38002088486b8b6880ef02cc05e405980ee0162074c5fb01d1010e02187ae8227176c121411185f618f2040c081004103ae075802081a7034c01040c585f60312076c0ed057e0444466883706e210f2088cc75059a0944146410ba0124034374900a820f0c340048312820714ac294818482031a142e440f19056060206ac89b01a9035e1b6883901e2035a07fc129030903c641c86e30dd240ca063c873002501be037846f1ece06a205ed04b20821b9c80540af815e049200cc01f0032) (ReplayFast.packedGroup 6 0x1bbc81e401b820a006a00cc499095a01e40049063203a1bbc833400f8dde0032005c00b1f12040c051813300163e242548ea1038a3df42498f8300be003c7c0803300b2008400c8f8d02da0cac1a88f6f22be00c200cc00b094e3e22005c00b001e3e02009c06500a5002e0268ea10016125c7c180191f26004c233851d00a2141c77e80551eee1bb41c28f9080ab0b8c062405180323e4c00984c10016119c28e80c501f201447b78119107e21a417a405181be002a00cc05f0026130400c404d895a002e009804d0a3a02fc2608f8d08ce3b2c170811500723f3437784bb107620fc3718f77221621a47c980090362028c01082f51ee208a4028805700aa3bf405080c30016018c3318f2480c7051c0a48a3280ab01b406a4051801247847c185070aaa3bf2026cf8d0dde3ddc00486e31f261ba47c882a701b6130405f88890362478427e8f711f063bf433b806300a5004e02680091eee1bb47c880130dce0e147c940138dde3e32007c0a30946127400780d90265003e2508f8d091a3e0c335849d1f1200840518ea100b2014408784c10076015403a8efd0136042c009800f0f6e05aa085c10b1f11043e23c865d02171ba47c841079486024454d4071813601c2077c00903ca049407781ff02e102f605e834b18d5035e08180d681d72ebc0518b21041a306c0758a928063191c018400da04e003481840d9807600ac03a40d78076035a069cbf5041a292a05bc0790012008a00ec0bb0f7e0072053c5db0baa2ac204cc52100cd01c6215810f040d0126558814f14a10116267884e8087086451d402d80f200240518021005a010c256804501b20f2422f810b0dd61bb4820404580f20024365804500921ba43759024809301e4004902d0dda41ba021c0a3004205b4021800900f2049c00780a3000600b405f809900920f243768070813303640168027020e02da021c0a3000600b40108043013201e4053844d1d29029e00486ed00fe3ac204cc07900120f2422f80990dda3aa204cc11b1d65012603c83c908be0264024813503723de204cc1bf038a3cf2016c02101460264016800300f2002408f800e805b00b4021c0a3004205b2016c083013201e40078043005a026405183c904bd00b604c80bf014601e4004807f01d6049c02e809d005a029c0d586b501b9010e0668099017e028c02180eb0241010e01080c70d96026405f80a300863d543c982fd01a604860a5805c823f3ab40dc837d023e3dd2041c0a30005010e02182ff010502662568021014601e4004802300f2002409081230d9602641e4845f20863c4c3779048824701e40048a208243031c022411f809246e2037c1cd0af604fc037408784820834043411d839a17248fc813f022d046e0e08e94822f01bc2da827a821f10ac0ce851a815f002405580af1f4503d62e1826f021d01360268066800303d400040b181620002016c02d000101be0378000822b203c0004027804e000204ec09d0001044e13a800080e701cc000411186e60002084c109000103ee07d800081f303e400041078d260002082c63f00010406388800081ff1e2400040f190f6000205dc0bb0001039e7b6800081b3036400040d78d2a0002065c58b0001032611880008183443c00040bf8b220002052c5e10001028e2ce8000813717fc00040998f0a000203fc783000101e6297800080eb185c000403f8c26000201dc5e3000100de06387508047060c011876520e100ae2fe800080331414337803a80070004099852d0012000c064812900fe006405280a30056408c04d86d301a60302015c0010a5a1284062401980fe0064640825c80330004099852d00120324094802b095e13bc06b80210b2201fc0938003014617f40738e210b5213b43ba822b0a7a212c00c402b800204cc2c880090a5a0324093867d000204cc064852d0b220024093809901ae01e409480d1006d000e0008591000204cc01580c90a5a002409480d1024e000c25780790132035c01bd1151eda0e0a001c001026614b400480c90252137406781270bc6000c22885b480070004099807f0a5a0024064812909de032c2d481270056035c04c80bf0ede00fc00186e92032388c81784ed0ade01d47b9400389de00dc80d800309da15bc7ba807580ea0e4201fc13309de034406786ef0dda00fc01b906500060c0c276856f027e3e2a065c001026600ac29680090c1e008c0c140c980fe025c12e807f0266034c2d38ab500020024427920f07de0e640868341011205a2015c133005602ca05fc07f03d900ae01580a5990201fc12e402b800204cc256809b00fe1284004852d024e032406884c1007e029452b80c10da603147fb8eaf202a08bc05f802a818b00042f186790a02425c36d40a5800204cc2c880cf08b2032a04dc001001204cc296812701c2034406780a515862bfc58680c501d61164597809b1eda2d12062c0010266178c34a839c814b000464080a5073903062b08b08816700042968009095a04a2051c13301a200fa042c0010092132409b806f0b164562026c52114e100862cb8000803b04bc000c00103660312006c6e3207500060f78185001203c48ec80c1004203c40c280010146003400e804d0416080c108822101660c641d388c10cea20440f987150b1e0a2a026c1df01e200340c2801d0396013418c83a70182)))) (q (q (ReplayFast.packedGroup 5 0x4f4008802d00e603f2008c0a90475003e008800f0059004600984510026004400f800900f2006409480dd08160c8404d81e50b8610cc047401980260044038801f017e006425f869f0c3d0066008809b03ca047400880710642008404d81e50146483407883d9078e172409d853b018e0d0a009c079017e008405180090026031c071920f109e01140d680f30b6a1dec1c58735058a189438f85410251004e05f8c810042026c0f280a301c6483c4c387b909e206b2007c079017e008405780c703ca03d44c3400d96f22dbc5be8b7707ca2dc2005c0a304b9001605180790012025c25680bf0042128c00c800b001a39b4734902720e2416433580051e36043409a81130106045c7778f51018207040f59047007240040358b7316f22ddc26884c70a9241f422a818909ce1b943ee807b2375001600580a300f200240708125010a01e4251800d20b23d4401e80e1095a41c43228009204e002c00c80bf012e024c051808300de045c0e09047001e1f7441d808b23ea41f40a884550aa20012007c0650cd622648bb8fe3233a400428a81430a2641ea006c00b0032128c01080bf095a025c0518009001e04340418085022e007c00d804d0032025c25680210016003c08680830146021405f8117003e006c3358009001a004c018400d812e12b401080190016003c08680830146021405f8117003e006c09e81e70982132c03c80090dde003481c8037246e0374157808c803701e400490311e3a3d4c0e086e7209a422400d80130982008c01b923701ba00a4226401b8cce19dc3969002801f002400584a3017e12b404b80a300f2044c09280c1026a003c82e8ef11ea6133400d400f8146002403c8125026a044c060800f0066013201cc13f0146050c241403380121bbc2668f3b003707ac5b9400f8012013a005c019094612b4004800b003603840868083006600e4007804f8dde3b9a007c03900f2044c06080b70012003c026c6ef202d003e335806900f200243778fcd001e441441d80e502fa00dc91b88991ff20af412d4039816e002482e90311de206d40dd8f53209a01342a28fee8067020c03480790012409c83890591dde00cc32281b500723d440279179108a0b6c273818906a20134016404f8cd639a473684d1098e134c83c804d03120a04273812d0fba45dc8ce84850dca01ea026c65f009d006e0058019095a081400d804d014601e40048f1b058607dc5f4809d04b90136004804d1e3a00c63778f16803712b405f80190016020c102849900620e5400d403180f200c4019804d8a0e0182019c1bb208d00c60dd8f18803701e4102800b0012006c281856f20fe) (ReplayFast.packedGroup 4 0x79403f9147084e028c20289b7001202c4056830f247a00040e940058006041439480c9001a028c099810701220014525400f800629b4001800e801b000c006800f8086000c0518a22801b000c06b8a6c8017000c0124005875a0012004c07f0c91001602d83cb05dd000e051800300f20024002800f02510016006800b001a028c03c800901ce01fc08280ff004e0084363800508a63f6c043835900b9003e002807f00160036007801100e2040404180bf00763204010809b03ca028c03c83ef01ce038c03f920f0866213c03e81ad027e0b3c0068c6b01020064068810d09da02f408480c500260bec04a8b688033003c0088071020201fc90780bf0146038c0d6813d00f2039c64083ef0106008400481290166128c04483c7088203bc03b8035050a0cea009c0790012043405580b8801b003c00880710202020c1da8219017e01fc03c80e700420032008c0790012025c0678128801f0024007807f020a1f2407d8c450c39003e007809f00f2002401f80050252004403880cd0d8e002403c800f007e0014094801100e2012c90780a3005a004c2a0838b0039004e008800f0042027c0048079007e00140938071008e02fc3e591b1095e195405d4011801201e4007803f000a049c094920f03fe03dc07980bf014632040f280b5035a)) (q (ReplayFast.packedGroup 3 0x451c09984f705b200541a386c701b605e4003800524ba00440768ec48023000c024400b8006003c064807f01460092004c003001a019c00780c90042029c00084b3020a01fc05181330e76135c53a85f722c600bc365816d1b9a37244b780d28003003c064807f0146000426b802100150006001800910be43dc42e8809001e03c40ba80c9001a028c09980010022032c8b18005020e03ac31d8a50802300ac00180f102ea01fc8a3800d09ca1e6408287290192109c0518a75059e17dc05290c5000a2ac2004c02b0006003c03f9147001a139407080f10d9a041403387450bee160c53a40018056000c07180f109ca) (q (ReplayFast.packedGroup 2 0x29240108090800300ac0018001001a019c2598099001e01fc8a386cd020a1a040648427014604cc0108009001610144db80b1020e001491b82ed02220c3c0b180070d56298c0748a88800f000c099800724ba0bac0e98017034e010402e40058056000c006800f0192028c083800b080a02c4213807f136e) (ReplayFast.packedGroup 0 0x30002003c064800d155e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34142 : (runProg 6 (evenMask 217) (s34142,get4 s34142 0) p34142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h56 h60 h64 h78 h80 h84 h100 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s34142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R Z7611 u64 64),(R u1 Z3 1)⟩,⟨Z768,(R Z4590 u103 103),Z768,Z768⟩,⟨(R u29 Z1509 29),Z5217,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6390,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z139,Z3735,Z7833,Z139⟩,⟨Z1107,(R Z4806 u8 8),Z1107,Z1107⟩,⟨(R Z1787 u36 36),(R (R Z5406 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2612 113),Z6683,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,(R Z4042 u8 8),Z347,Z347⟩,⟨(R (R Z1222 u8 8) u20 20),Z4959,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1981,Z5633,Z1981,Z1981⟩,⟨(R u113 Z2933 113),Z7083,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,(R (R Z4192 u20 20) u84 84),Z525,Z525⟩,⟨Z1391,(R Z5090 u78 78),Z1391,Z1391⟩,⟨(R u108 Z2224 108),(R Z6026 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3294 127),(R Z7361 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7662,(R u65 Z29 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4734 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1580 93),Z5259,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6462,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,(R Z4852 u8 8),Z1134,Z1134⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5476,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2720 113),(R Z6778 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4070,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z4989,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2033 56),Z5700,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z2994 u124 124),Z7174,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4256 u20 20) u84 84),Z555,Z555⟩,⟨Z1413,(R Z5113 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6114,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z7497,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7706,(R u65 Z62 65)⟩,⟨Z928,(R (R Z4755 u8 8) u78 78),Z928,Z928⟩,⟨Z1641,Z5305,Z1641,Z1641⟩,⟨Z2522,Z6538,Z2522,Z2522⟩⟩,⟨⟨(R Z268 u8 8),Z3873,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1153,(R Z4912 u78 78),Z1153,Z1153⟩,⟨Z1924,Z5526,Z1924,Z1924⟩,⟨(R Z2781 u120 120),Z6887,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4104,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,(R Z5030 u103 103),Z1335,Z1335⟩,⟨Z2145,Z5805,Z2145,Z2145⟩,⟨(R u60 Z3056 60),Z7243,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4294 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5141 u78 78),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),Z6202,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3386,Z7518,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3684,Z7771,(R u1 Z99 1)⟩,⟨(R Z983 u84 84),(R Z4779 u8 8),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5361 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6610,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,(R (R (R Z3986 u8 8) u20 20) u84 84),Z300,Z300⟩,⟨Z1183,Z4932,Z1183,Z1183⟩,⟨Z1962,Z5566,Z1962,Z1962⟩,⟨(R u56 Z2844 56),Z6957,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z495,(R Z4147 u78 78),Z495,Z495⟩,⟨Z1355,(R Z5066 u78 78),Z1355,Z1355⟩,⟨(R u108 Z2178 108),Z5954,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3196,Z7309,Z3196,Z3196⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4392 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5178 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z6278,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,Z7543,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7635,(R u1 Z12 1)⟩,⟨(R Z774 u80 80),Z4615,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1530 93),Z5226,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u16 Z2444 16),Z6410,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3741,(R Z7839 u64 64),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1114,(R Z4824 u8 8),Z1114,Z1114⟩,⟨(R Z1817 u103 103),Z5424,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6698 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4050 u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1241,Z4968,Z1241,Z1241⟩,⟨Z1986,Z5656,Z1986,Z1986⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨Z534,Z4220,Z534,Z534⟩,⟨Z1395,(R Z5095 u78 78),Z1395,Z1395⟩,⟨Z2241,Z6046,Z2241,Z2241⟩,⟨Z3317,(R Z7376 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7673,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4738 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5266,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6482,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,(R Z4869 u8 8),Z1138,Z1138⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5489,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u56 Z2737 56),Z6818,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4078,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1304,Z4997,Z1304,Z1304⟩,⟨(R u100 Z2067 100),Z5720,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2999,Z7203,Z2999,Z2999⟩⟩,⟨⟨Z560,(R (R Z4265 u20 20) u84 84),Z560,Z560⟩,⟨Z1419,(R Z5120 u78 78),Z1419,Z1419⟩,⟨(R u45 Z2303 45),Z6130,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,Z7504,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7718,(R u65 Z66 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4760 u8 8) u78 78) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1650,(R (R Z5325 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u49 Z2528 49),Z6558,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨Z1160,(R Z4916 u78 78),Z1160,Z1160⟩,⟨Z1935,(R Z5534 u103 103),Z1935,Z1935⟩,⟨Z2785,Z6918,Z2785,Z2785⟩⟩,⟨⟨Z466,(R Z4122 u78 78),Z466,Z466⟩,⟨Z1342,Z5040,Z1342,Z1342⟩,⟨Z2156,Z5841,Z2156,Z2156⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7247 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z595 108),Z4314,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5157 u78 78) u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6221,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3427,Z7529,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,Z7789,(R u1 Z103 1)⟩,⟨Z988,(R (R (R Z4786 u8 8) u20 20) u84 84),Z988,Z988⟩,⟨Z1729,(R (R Z5368 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u49 Z2576 49),(R Z6625 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,(R Z4004 u8 8),Z320,Z320⟩,⟨Z1190,(R (R Z4939 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1966,Z5575,Z1966,Z1966⟩,⟨(R u56 Z2852 56),Z6988,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4160 u78 78) u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1359,(R (R (R Z5073 u20 20) u78 78) u84 84),Z1359,Z1359⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R Z3207 u125 125),Z7314,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4442,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2361 109),Z6350,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,Z7553,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7640,(R u65 Z21 65)⟩,⟨(R u16 Z781 16),(R Z4627 u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1552 u78 78),Z5236,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u108 Z2472 108),Z6430,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z172,Z3760,Z7846,Z172⟩,⟨Z1122,(R Z4831 u8 8),Z1122,Z1122⟩,⟨(R u100 Z1848 100),(R Z5435 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6727,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z383,Z4056,Z383,Z383⟩,⟨(R Z1251 u120 120),Z4973,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1994,Z5674,Z1994,Z1994⟩,⟨Z2965,Z7092,Z2965,Z2965⟩⟩,⟨⟨Z542,Z4228,Z542,Z542⟩,⟨Z1402,(R Z5102 u78 78),Z1402,Z1402⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6066,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3322,(R Z7391 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7677 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4743 u8 8) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5283,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2513 113),Z6498,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,(R Z4887 u8 8),Z1142,Z1142⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨Z2754,(R Z6828 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z415 1),(R Z4090 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1315,Z5005,Z1315,Z1315⟩,⟨(R (R Z2080 u103 103) u120 120),Z5732,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 Z3009 60),Z7209,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z564,(R (R Z4278 u20 20) u84 84),Z564,Z564⟩,⟨(R u60 Z1426 60),(R Z5127 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2309 45),Z6150,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3368,Z7509,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z7725,(R u65 Z70 65)⟩,⟨Z953,(R (R Z4766 u8 8) u78 78),Z953,Z953⟩,⟨(R Z1656 u80 80),(R (R Z5341 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z289,(R Z3974 u8 8),Z289,Z289⟩,⟨Z1172,Z4923,Z1172,Z1172⟩,⟨Z1942,(R Z5551 u103 103),Z1942,Z1942⟩,⟨(R u56 Z2791 56),Z6948,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z475,(R (R (R Z4127 u20 20) u78 78) u84 84),Z475,Z475⟩,⟨Z1347,(R (R (R Z5057 u20 20) u78 78) u84 84),Z1347,Z1347⟩,⟨(R u108 Z2164 108),Z5883,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7271 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z605,Z4336,Z605,Z605⟩,⟨(R u29 Z1473 29),(R Z5163 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6242,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,Z7534,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R Z7807 u64 64),(R u65 Z117 65)⟩,⟨(R u29 Z1057 29),(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1749 100),(R (R Z5385 u20 20) u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2588 49),Z6658,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4014 u8 8),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1195,(R (R (R Z4944 u20 20) u84 84) u103 103),Z1195,Z1195⟩,⟨Z1970,(R Z5600 u103 103),Z1970,Z1970⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7026 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4167 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1369,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z5990,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3243 127),(R Z7331 u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z688,(R Z4523 u103 103),Z688,Z688⟩,⟨(R u29 Z1501 29),(R (R Z5199 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6366,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,Z7558,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7654,(R u65 Z25 65)⟩,⟨(R u16 Z789 16),Z4667,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1556 29),Z5242,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),(R Z6446 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3765,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1128,(R Z4842 u8 8),Z1128,Z1128⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5449,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2708 113),Z6760,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z391,(R (R Z4060 u20 20) u84 84),Z391,Z391⟩,⟨(R u29 Z1255 29),Z4980,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,(R Z5685 u103 103),Z2001,Z2001⟩,⟨Z2990,(R Z7127 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z547,Z4246,Z547,Z547⟩,⟨Z1407,(R (R Z5107 u78 78) u103 103),Z1407,Z1407⟩,⟨(R u108 Z2281 108),Z6086,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3331,Z7492,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z7681 u64 64),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),(R (R Z4751 u8 8) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1620 16),(R Z5290 u103 103),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2517 113),Z6518,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z256,Z3863,Z256,Z256⟩,⟨Z1146,(R Z4907 u78 78),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5514,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6844,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z4095,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,(R Z5021 u103 103),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z5796,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3043 127),Z7234,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4286 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1440,(R Z5132 u78 78),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6178,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3380,Z7513,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R Z7747 u64 64),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),(R Z4771 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5350 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,(R (R Z3979 u8 8) u78 78),Z296,Z296⟩,⟨Z1178,Z4928,Z1178,Z1178⟩,⟨Z1953,Z5557,Z1953,Z1953⟩,⟨(R u127 Z2831 127),Z6953,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z483,(R Z4132 u78 78),Z483,Z483⟩,⟨Z1351,(R Z5061 u78 78),Z1351,Z1351⟩,⟨(R u108 Z2174 108),Z5915,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3181 u64 64),(R Z7286 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4364,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5170 u78 78) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6258,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,(R Z7538 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R Z7811 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4797 u8 8) u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z6674,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,(R Z4024 u8 8),Z332,Z332⟩,⟨Z1203,Z4952,Z1203,Z1203⟩,⟨Z1974,Z5606,Z1974,Z1974⟩,⟨Z2916,Z7039,Z2916,Z2916⟩⟩,⟨⟨Z518,(R Z4183 u78 78),Z518,Z518⟩,⟨Z1383,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1383,Z1383⟩,⟨Z2215,Z6010,Z2215,Z2215⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7345,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u16 Z731 16),Z4534,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u29 Z1505 29),(R (R Z5203 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6371,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3533,(R Z7577 u64 64),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R Z7622 u64 64),(R u1 Z4 1)⟩,⟨(R Z771 u80 80),(R Z4592 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1510 29),Z5220,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),Z6394,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z141,Z3737,Z7834,Z141⟩,⟨Z1108,(R Z4811 u8 8),Z1108,Z1108⟩,⟨(R Z1788 u36 36),(R (R Z5410 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2613 113),(R Z6686 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4043 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1229,Z4961,Z1229,Z1229⟩,⟨Z1982,Z5645,Z1982,Z1982⟩,⟨(R u113 Z2934 113),Z7084,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z528,Z4196,Z528,Z528⟩,⟨Z1392,(R Z5091 u78 78),Z1392,Z1392⟩,⟨(R u108 Z2225 108),Z6030,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3300 127),(R Z7369 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7663,(R u65 Z30 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R (R Z4735 u8 8) u20 20) u84 84),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1581 93),(R Z5260 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6470,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1135,(R Z4854 u8 8),Z1135,Z1135⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5482 u103 103),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2726 113),Z6794,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z402,Z4071,Z402,Z402⟩,⟨(R u93 Z1287 93),Z4991,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2038 56),(R Z5717 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2995 u124 124),Z7183,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z556,(R (R Z4258 u20 20) u84 84),Z556,Z556⟩,⟨Z1414,(R Z5115 u78 78),Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6118,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3341,Z7501,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7707,(R u65 Z63 65)⟩,⟨Z929,(R (R Z4756 u8 8) u78 78),Z929,Z929⟩,⟨Z1643,(R (R Z5318 u20 20) u84 84),Z1643,Z1643⟩,⟨(R u49 Z2524 49),Z6546,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3874,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1154,(R (R Z4913 u78 78) u103 103),Z1154,Z1154⟩,⟨Z1925,Z5527,Z1925,Z1925⟩,⟨(R Z2782 u120 120),Z6903,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z455,Z4114,Z455,Z455⟩,⟨Z1336,(R Z5031 u103 103),Z1336,Z1336⟩,⟨Z2146,Z5809,Z2146,Z2146⟩,⟨(R u60 Z3061 60),Z7244,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,(R (R Z4295 u20 20) u84 84),Z579,Z579⟩,⟨(R Z1462 u124 124),(R Z5142 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),Z6210,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,Z7522,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R Z7775 u64 64),(R u1 Z100 1)⟩,⟨(R Z984 u84 84),(R Z4782 u8 8),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5365 u20 20) u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6614,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,(R (R (R Z3988 u8 8) u20 20) u84 84),Z314,Z314⟩,⟨Z1184,Z4935,Z1184,Z1184⟩,⟨Z1963,Z5567,Z1963,Z1963⟩,⟨(R u56 Z2846 56),(R Z6958 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z499,(R Z4148 u78 78),Z499,Z499⟩,⟨Z1356,(R Z5067 u78 78),Z1356,Z1356⟩,⟨Z2179,Z5958,Z2179,Z2179⟩,⟨Z3197,Z7310,Z3197,Z3197⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4395,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5181 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z6282,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3495,Z7544,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7637,(R u1 Z18 1)⟩,⟨Z776,Z4616,Z776,Z776⟩,⟨(R u93 Z1531 93),(R Z5227 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2450 16),Z6414,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3756,(R Z7842 u64 64),(R (R Z165 u20 20) u36 36)⟩,⟨Z1117,(R Z4827 u8 8),Z1117,Z1117⟩,⟨(R u100 Z1845 100),Z5426,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2617 113),Z6702,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4051 u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1248 u84 84),Z4970,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1987,Z5657,Z1987,Z1987⟩,⟨(R u60 Z2958 60),Z7089,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z536,(R Z4223 u103 103),Z536,Z536⟩,⟨Z1396,(R Z5096 u78 78),Z1396,Z1396⟩,⟨(R u108 Z2269 108),Z6050,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3318,Z7383,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7674,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4739 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5277 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6486,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R Z4874 u8 8),Z1139,Z1139⟩,⟨(R u100 Z1863 100),Z5494,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2748 56),Z6821,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,⟨Z1307,Z5000,Z1307,Z1307⟩,⟨(R u100 Z2069 100),(R Z5725 u103 103),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u60 Z3002 60),Z7205,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z561,(R (R Z4266 u20 20) u84 84),Z561,Z561⟩,⟨(R u60 Z1420 60),(R Z5121 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2305 45),Z6134,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3355,Z7506,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7719,(R u65 Z67 65)⟩,⟨(R Z933 u84 84),(R (R Z4761 u8 8) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1653 u80 80),(R (R (R Z5332 u20 20) u84 84) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z283,Z3878,Z283,Z283⟩,⟨Z1165,(R Z4919 u78 78),Z1165,Z1165⟩,⟨Z1936,Z5535,Z1936,Z1936⟩,⟨(R Z2786 u120 120),(R Z6931 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z469,(R Z4123 u78 78),Z469,Z469⟩,⟨Z1344,Z5042,Z1344,Z1344⟩,⟨(R Z2157 u44 44),Z5845,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7253,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z599,Z4316,Z599,Z599⟩,⟨(R u29 Z1468 29),(R Z5158 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6222,Z2329,Z2329⟩,⟨Z3454,(R Z7530 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7803,(R u1 Z104 1)⟩,⟨Z1042,(R (R (R Z4787 u8 8) u20 20) u84 84),Z1042,Z1042⟩,⟨(R Z1734 u36 36),(R (R Z5371 u20 20) u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),(R Z6626 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4006 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1191,(R (R Z4940 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1967,Z5579,Z1967,Z1967⟩,⟨(R u56 Z2853 56),Z7011,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4162 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1360,(R (R (R Z5074 u20 20) u78 78) u84 84),Z1360,Z1360⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨(R Z3208 u125 125),Z7315,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u16 Z682 16),Z4462,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1496 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6354,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3501,Z7554,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R Z7642 u64 64),(R u65 Z22 65)⟩,⟨(R u16 Z783 16),(R Z4643 u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1553,(R Z5239 u103 103),Z1553,Z1553⟩,⟨(R u108 Z2473 108),Z6434,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u100 Z174 100),Z3762,(R Z7847 u64 64),(R u100 Z174 100)⟩,⟨Z1124,(R Z4836 u8 8),Z1124,Z1124⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5436,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2681,Z6752,Z2681,Z2681⟩⟩,⟨⟨Z385,(R (R Z4057 u20 20) u84 84),Z385,Z385⟩,⟨(R (R Z1252 u84 84) u120 120),Z4974,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1995,Z5675,Z1995,Z1995⟩,⟨Z2978,Z7093,Z2978,Z2978⟩⟩,⟨⟨Z543,Z4231,Z543,Z543⟩,⟨Z1403,(R Z5103 u78 78),Z1403,Z1403⟩,⟨(R u108 Z2275 108),Z6070,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3325,(R Z7394 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7678,(R u1 Z39 1)⟩,⟨Z883,(R Z4744 u8 8),Z883,Z883⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5285 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2514 113),Z6502,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3859,Z244,Z244⟩,⟨Z1143,(R Z4904 u78 78),Z1143,Z1143⟩,⟨(R u45 Z1873 45),Z5510,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,Z6831,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z420 1),(R Z4091 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1316,Z5006,Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5736,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3037 127),Z7227,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z565,(R (R Z4280 u20 20) u84 84),Z565,Z565⟩,⟨(R u60 Z1429 60),(R Z5129 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2310 45),Z6154,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3370,Z7510,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7726 u64 64),(R u65 Z71 65)⟩,⟨Z954,(R (R (R Z4768 u8 8) u20 20) u84 84),Z954,Z954⟩,⟨(R Z1657 u80 80),(R (R Z5343 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,(R Z3975 u8 8),Z292,Z292⟩,⟨Z1174,Z4924,Z1174,Z1174⟩,⟨Z1943,Z5552,Z1943,Z1943⟩,⟨(R u56 Z2797 56),Z6949,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z478,(R (R (R Z4128 u20 20) u78 78) u84 84),Z478,Z478⟩,⟨Z1348,(R Z5058 u78 78),Z1348,Z1348⟩,⟨(R u108 Z2165 108),Z5899,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3158,(R Z7282 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z606 108),(R Z4338 u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1474 29),(R (R Z5165 u78 78) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6246,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3460,Z7535,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,Z7808,(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4792 u8 8) u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1750 100),(R (R Z5388 u20 20) u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2589 49),Z6662,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,(R Z4016 u8 8),Z328,Z328⟩,⟨Z1196,(R (R Z4946 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1971,Z5601,Z1971,Z1971⟩,⟨(R (R u56 Z2862 56) u64 64),Z7028,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4170 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1370,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z5994,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3245 127),Z7337,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z696,(R Z4524 u103 103),Z696,Z696⟩,⟨(R u29 Z1502 29),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6367,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3527,Z7559,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,Z7655,(R u65 Z26 65)⟩,⟨(R u16 Z790 16),Z4687,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1564 29),Z5245,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z6450,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3767,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1131,(R Z4847 u8 8),Z1131,Z1131⟩,⟨(R u100 Z1854 100),Z5457,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2713 113),(R Z6763 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z395,Z4062,Z395,Z395⟩,⟨(R u29 Z1266 29),Z4982,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2003,Z5687,Z2003,Z2003⟩,⟨Z2991,(R Z7151 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z548,Z4247,Z548,Z548⟩,⟨Z1408,(R Z5108 u78 78),Z1408,Z1408⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6094,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3333,Z7493,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z7684 u64 64),(R u1 Z43 1)⟩,⟨Z908,(R (R (R (R Z4752 u8 8) u20 20) u78 78) u84 84),Z908,Z908⟩,⟨(R u16 Z1623 16),Z5293,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),Z6526,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z257,Z3864,Z257,Z257⟩,⟨Z1147,(R Z4908 u78 78),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5515,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z6859,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z4096,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z5022,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5797,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3044 127),(R Z7237 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4288 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1442,(R Z5136 u78 78),Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z6186,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,Z7514,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,Z7755,(R u1 Z90 1)⟩,⟨Z962,(R Z4773 u8 8),Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5352 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6598 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z3980 u8 8) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1179,(R Z4929 u103 103),Z1179,Z1179⟩,⟨Z1956,(R Z5559 u103 103),Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),Z6954,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z485,(R Z4134 u78 78),Z485,Z485⟩,⟨Z1352,(R Z5062 u78 78),Z1352,Z1352⟩,⟨(R u108 Z2175 108),Z5935,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3182 u64 64),(R Z7291 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z618,Z4378,Z618,Z618⟩,⟨(R u93 Z1485 93),(R Z5172 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z6262,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3471,Z7540,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R Z7814 u64 64),(R u65 Z128 65)⟩,⟨Z1091,(R Z4800 u8 8),Z1091,Z1091⟩,⟨Z1765,(R (R Z5398 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6678,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,(R Z4028 u8 8),Z334,Z334⟩,⟨(R u56 Z1205 56),Z4955,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1975,(R Z5617 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z7054,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,(R Z4184 u78 78),Z519,Z519⟩,⟨Z1388,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1388,Z1388⟩,⟨(R u108 Z2219 108),Z6014,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7349,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u16 Z732 16),Z4536,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1506 29),(R (R Z5206 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2397 45),Z6378,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3536,Z7584,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7625,(R u1 Z5 1)⟩,⟨(R Z772 u80 80),Z4595,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),Z5222,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6398 u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3738,Z7835,(R (R Z162 u8 8) u20 20)⟩,⟨Z1111,(R Z4815 u8 8),Z1111,Z1111⟩,⟨(R Z1789 u36 36),Z5422,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2614 113),Z6690,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4044 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1230,Z4964,Z1230,Z1230⟩,⟨Z1983,Z5654,Z1983,Z1983⟩,⟨(R u113 Z2939 113),Z7085,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4210,Z531,Z531⟩,⟨Z1393,(R Z5093 u78 78),Z1393,Z1393⟩,⟨Z2231,Z6034,Z2231,Z2231⟩,⟨Z3306,Z7372,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7664,(R u65 Z31 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R Z4736 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1582 93),Z5262,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6474,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z218,Z3827,Z218,Z218⟩,⟨Z1136,(R Z4857 u8 8),Z1136,Z1136⟩,⟨(R u100 Z1860 100),(R Z5483 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2731 u125 125),Z6798,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z403 u80 80),Z4074,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1292 93),Z4993,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2044 56),Z5718,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2996 u124 124),(R Z7187 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z557,(R (R Z4261 u20 20) u84 84),Z557,Z557⟩,⟨Z1416,(R Z5116 u78 78),Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z6122,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,Z7502,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7708,(R u65 Z64 65)⟩,⟨(R Z930 u84 84),(R (R Z4757 u8 8) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1645,(R (R (R Z5319 u20 20) u84 84) u103 103),Z1645,Z1645⟩,⟨(R u49 Z2525 49),Z6550,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1155,(R Z4914 u78 78),Z1155,Z1155⟩,⟨Z1928,Z5530,Z1928,Z1928⟩,⟨(R Z2783 u120 120),Z6912,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,⟨Z1337,(R Z5034 u103 103),Z1337,Z1337⟩,⟨Z2154,(R Z5821 u103 103),Z2154,Z2154⟩,⟨(R u60 Z3067 60),Z7245,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4296 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5143 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2324 109),Z6214,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z7523,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,Z7782,(R u1 Z101 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4784 u8 8) u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5366 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6618,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,(R Z3990 u8 8),Z315,Z315⟩,⟨Z1186,(R (R Z4937 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1964,Z5570,Z1964,Z1964⟩,⟨(R u56 Z2847 56),Z6971,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z500,(R Z4156 u78 78),Z500,Z500⟩,⟨Z1357,(R Z5068 u78 78),Z1357,Z1357⟩,⟨Z2182,Z5962,Z2182,Z2182⟩,⟨Z3198,Z7311,Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4422,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5185 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z6286,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3496,(R Z7545 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z7638,(R u65 Z19 65)⟩,⟨(R u16 Z778 16),(R Z4623 u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1533 93),Z5230,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6418,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3758,Z7844,(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1119,(R Z4829 u8 8),Z1119,Z1119⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5429,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2628,(R Z6706 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z380,(R Z4052 u78 78),Z380,Z380⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4971 u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1989,Z5658,Z1989,Z1989⟩,⟨(R u60 Z2959 60),Z7090,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z539,(R Z4224 u103 103),Z539,Z539⟩,⟨Z1400,(R Z5097 u78 78),Z1400,Z1400⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6054,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3319,(R Z7387 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z7675,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4740 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5278,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2511 113),(R Z6490 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3833,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z4876 u8 8) u103 103),Z1140,Z1140⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5497,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u56 Z2749 56),Z6824,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,Z5003,Z1309,Z1309⟩,⟨Z2071,(R Z5726 u103 103),Z2071,Z2071⟩,⟨(R u60 Z3003 60),Z7206,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z562,(R (R Z4270 u20 20) u84 84),Z562,Z562⟩,⟨(R u60 Z1423 60),(R Z5122 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2306 45),Z6138,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,Z7507,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R Z7722 u64 64),(R u65 Z68 65)⟩,⟨Z934,(R (R Z4762 u8 8) u78 78),Z934,Z934⟩,⟨Z1654,(R (R Z5334 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u49 Z2530 49),(R Z6566 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨Z1167,(R (R Z4921 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1937,Z5536,Z1937,Z1937⟩,⟨Z2787,Z6946,Z2787,Z2787⟩⟩,⟨⟨Z471,(R Z4124 u78 78),Z471,Z471⟩,⟨Z1345,Z5045,Z1345,Z1345⟩,⟨(R Z2158 u44 44),Z5875,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7267,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u108 Z600 108),Z4326,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1469 29),(R Z5159 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6223,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,Z7531,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7804,(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4788 u8 8) u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1735 u36 36),(R (R (R Z5382 u20 20) u84 84) u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),(R Z6627 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4007 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1192,(R (R Z4941 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1968,Z5587,Z1968,Z1968⟩,⟨(R u56 Z2856 56),Z7012,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4163 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1362,(R (R (R Z5075 u20 20) u78 78) u84 84),Z1362,Z1362⟩,⟨Z2207,Z5982,Z2207,Z2207⟩,⟨(R Z3209 u125 125),Z7318,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u16 Z685 16),Z4470,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5196 u20 20) u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2381 u78 78),Z6362,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3503,Z7555,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7648,(R u65 Z23 65)⟩,⟨(R u16 Z784 16),Z4651,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1554 29),Z5240,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2478 108),Z6438,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z178,Z3763,(R Z7848 u64 64),Z178⟩,⟨Z1125,(R Z4838 u8 8),Z1125,Z1125⟩,⟨(R u100 Z1850 100),Z5438,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2682 49),Z6756,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,(R (R Z4058 u20 20) u84 84),Z386,Z386⟩,⟨(R (R Z1253 u84 84) u120 120),Z4977,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1996,Z5678,Z1996,Z1996⟩,⟨Z2979,(R Z7094 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z544,Z4232,Z544,Z544⟩,⟨Z1404,(R Z5104 u78 78),Z1404,Z1404⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6078,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3327,Z7489,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z7679,(R u1 Z40 1)⟩,⟨(R Z904 u20 20),(R Z4746 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1606,(R Z5286 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6510,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1144,(R (R (R Z4905 u20 20) u78 78) u84 84),Z1144,Z1144⟩,⟨(R u45 Z1879 45),Z5512,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2769,Z6834,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z421 1),(R Z4092 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1321,Z5007,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5745,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3038 127),Z7230,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4282 u20 20) u84 84) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1432 60),(R (R Z5130 u78 78) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),Z6162,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,(R Z7511 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3672,Z7743,Z87⟩,⟨(R Z957 u20 20),(R Z4769 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1658 u80 80),(R (R Z5345 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2550 113),Z6586,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z3976 u8 8),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1175,Z4925,Z1175,Z1175⟩,⟨Z1945,Z5553,Z1945,Z1945⟩,⟨Z2803,Z6950,Z2803,Z2803⟩⟩,⟨⟨Z480,(R Z4130 u78 78),Z480,Z480⟩,⟨Z1349,(R Z5059 u78 78),Z1349,Z1349⟩,⟨(R u108 Z2166 108),Z5903,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3179 u64 64),Z7284,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4340 u103 103),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1477 29),(R (R Z5166 u78 78) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6250,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,Z7536,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,Z7809,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4793 u8 8) u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1751 100),(R (R (R Z5391 u20 20) u84 84) u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2590 49),Z6666,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,(R (R Z4020 u8 8) u103 103),Z329,Z329⟩,⟨Z1198,(R (R Z4947 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1972,Z5602,Z1972,Z1972⟩,⟨(R (R u56 Z2864 56) u64 64),Z7029,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z512,(R Z4172 u78 78),Z512,Z512⟩,⟨Z1374,(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),Z1374,Z1374⟩,⟨(R Z2212 u44 44),Z5998,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3246 127),Z7338,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z724,Z4527,Z724,Z724⟩,⟨(R u29 Z1503 29),(R (R Z5201 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),Z6369,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,Z7562,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,(R Z7659 u64 64),(R u65 Z27 65)⟩,⟨(R u16 Z793 16),Z4704,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1565 29),(R Z5250 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z6454,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3773,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1132,(R Z4850 u8 8),Z1132,Z1132⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5458,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2714 113),Z6774,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z398,Z4064,Z398,Z398⟩,⟨(R u29 Z1267 29),Z4984,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨Z2992,(R Z7162 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z550,Z4248,Z550,Z550⟩,⟨Z1409,(R Z5109 u78 78),Z1409,Z1409⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6098 u64 64),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3335,Z7495,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7687 u64 64),(R u1 Z44 1)⟩,⟨Z926,(R (R Z4753 u8 8) u78 78),Z926,Z926⟩,⟨(R Z1628 u64 64),Z5296,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),(R Z6530 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z265,Z3866,Z265,Z265⟩,⟨Z1148,(R Z4909 u78 78),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5519,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,Z6876,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,Z5023,Z1329,Z1329⟩,⟨Z2133,Z5800,Z2133,Z2133⟩,⟨(R Z3049 u124 124),Z7240,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z573,(R (R Z4290 u20 20) u84 84),Z573,Z573⟩,⟨Z1445,(R Z5139 u78 78),Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z6194,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3384,Z7516,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R Z7758 u64 64),(R u1 Z91 1)⟩,⟨Z979,(R Z4775 u8 8),Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5355 u20 20) u84 84) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6606,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3982 u8 8),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1180,Z4930,Z1180,Z1180⟩,⟨Z1957,(R Z5561 u103 103),Z1957,Z1957⟩,⟨(R u56 Z2841 56),Z6955,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z488,(R Z4138 u78 78),Z488,Z488⟩,⟨Z1353,(R Z5064 u78 78),Z1353,Z1353⟩,⟨(R u108 Z2176 108),Z5939,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3183,Z7307,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4386,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5173 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6270,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,Z7541,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R Z7816 u64 64),(R u65 Z129 65)⟩,⟨Z1095,(R Z4804 u8 8),Z1095,Z1095⟩,⟨Z1782,(R (R Z5401 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2604 113),Z6681,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,(R Z4030 u8 8),Z340,Z340⟩,⟨(R u56 Z1210 56),Z4957,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1976,Z5623,Z1976,Z1976⟩,⟨(R u113 Z2927 113),(R Z7067 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,(R (R Z4190 u20 20) u84 84),Z522,Z522⟩,⟨Z1389,(R (R (R Z5086 u20 20) u78 78) u84 84),Z1389,Z1389⟩,⟨(R u108 Z2222 108),Z6018,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7352 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z750,Z4546,Z750,Z750⟩,⟨(R u29 Z1507 29),Z5211,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6382,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3538,Z7599,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R Z7626 u64 64),(R u1 Z8 1)⟩,⟨(R Z773 u80 80),Z4604,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),Z5224,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6402,Z2435,Z2435⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3739,(R Z7836 u64 64),(R (R Z163 u8 8) u36 36)⟩,⟨Z1112,(R (R Z4818 u8 8) u103 103),Z1112,Z1112⟩,⟨(R u100 Z1799 100),(R Z5423 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2615 113),Z6694,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4049 u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1235,Z4967,Z1235,Z1235⟩,⟨Z1984,(R Z5655 u103 103),Z1984,Z1984⟩,⟨(R Z2942 u125 125),Z7086,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z533,Z4212,Z533,Z533⟩,⟨Z1394,(R (R Z5094 u78 78) u103 103),Z1394,Z1394⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨(R (R Z3316 u120 120) u124 124),Z7373,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7666 u64 64),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4737 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5263,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2508 113),Z6478,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,(R (R Z4868 u8 8) u103 103),Z1137,Z1137⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5488,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2734,Z6802,Z2734,Z2734⟩⟩,⟨⟨(R Z404 u80 80),Z4075,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1293 93),(R Z4994 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5719,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z2998 u124 124),Z7202,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z559,(R (R Z4262 u20 20) u84 84),Z559,Z559⟩,⟨(R u60 Z1417 60),(R (R Z5119 u78 78) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2301 45),Z6126,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3352,Z7503,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R Z7711 u64 64),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),(R (R Z4759 u8 8) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1647,(R (R Z5322 u20 20) u84 84),Z1647,Z1647⟩,⟨(R u49 Z2526 49),Z6554,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨Z1158,(R Z4915 u78 78),Z1158,Z1158⟩,⟨Z1931,Z5533,Z1931,Z1931⟩,⟨(R Z2784 u120 120),(R Z6916 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z460,Z4116,Z460,Z460⟩,⟨Z1341,Z5037,Z1341,Z1341⟩,⟨Z2155,(R Z5830 u103 103),Z2155,Z2155⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7246,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z594,(R (R Z4306 u20 20) u84 84),Z594,Z594⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5146 u78 78),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6218,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,Z7525,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R Z7786 u64 64),(R u1 Z102 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4785 u8 8) u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R (R Z5367 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2575,Z6622,Z2575,Z2575⟩⟩,⟨⟨Z316,(R Z3992 u8 8),Z316,Z316⟩,⟨Z1187,(R (R Z4938 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1965,Z5572,Z1965,Z1965⟩,⟨(R u56 Z2850 56),(R Z6981 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z505,(R (R Z4158 u78 78) u103 103),Z505,Z505⟩,⟨Z1358,(R Z5071 u78 78),Z1358,Z1358⟩,⟨Z2187,Z5966,Z2187,Z2187⟩,⟨(R Z3206 u125 125),Z7312,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4426,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),(R Z6290 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,Z7552,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7639,(R u65 Z20 65)⟩,⟨(R u16 Z780 16),(R Z4625 u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1535 93),Z5233,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2467 108),Z6426,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3759,(R Z7845 u64 64),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1120,(R (R Z4830 u8 8) u103 103),Z1120,Z1120⟩,⟨(R u100 Z1847 100),Z5434,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6710 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z382,Z4054,Z382,Z382⟩,⟨(R (R Z1250 u84 84) u120 120),Z4972,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1990,Z5673,Z1990,Z1990⟩,⟨(R u60 Z2962 60),Z7091,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z541,Z4227,Z541,Z541⟩,⟨Z1401,(R Z5100 u78 78),Z1401,Z1401⟩,⟨(R u108 Z2272 108),Z6062,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3320,Z7390,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7676,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4742 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5280,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R (R Z4881 u8 8) u103 103),Z1141,Z1141⟩,⟨(R u100 Z1867 100),Z5501,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2750 56),Z6825,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4088,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R Z5004 u103 103),Z1311,Z1311⟩,⟨(R u100 Z2074 100),(R Z5727 u103 103),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u60 Z3007 60),Z7207,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z563,(R (R Z4272 u20 20) u84 84),Z563,Z563⟩,⟨Z1425,(R Z5125 u78 78),Z1425,Z1425⟩,⟨(R u45 Z2307 45),Z6146,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7724,(R u65 Z69 65)⟩,⟨Z936,(R (R Z4763 u8 8) u78 78),Z936,Z936⟩,⟨(R Z1655 u80 80),(R (R Z5335 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),Z6570,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z286,Z3881,Z286,Z286⟩,⟨Z1170,Z4922,Z1170,Z1170⟩,⟨Z1940,Z5537,Z1940,Z1940⟩,⟨(R u56 Z2790 56),Z6947,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z472,(R (R (R Z4126 u20 20) u78 78) u84 84),Z472,Z472⟩,⟨Z1346,Z5049,Z1346,Z1346⟩,⟨(R Z2159 u44 44),Z5879,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7268,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u108 Z601 108),Z4334,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1470 29),(R Z5160 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6238,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,Z7533,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7805,(R u65 Z116 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4790 u8 8) u20 20) u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1736 u36 36),(R (R Z5383 u20 20) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2587 49),Z6654,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4008 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1193,(R (R Z4943 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1969,Z5596,Z1969,Z1969⟩,⟨(R u56 Z2859 56),(R Z7015 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z509,(R Z4164 u78 78),Z509,Z509⟩,⟨Z1368,(R (R (R Z5076 u20 20) u78 78) u84 84),Z1368,Z1368⟩,⟨Z2209,Z5986,Z2209,Z2209⟩,⟨(R u127 Z3242 127),(R Z7319 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u16 Z686 16),Z4520,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1500,(R (R Z5197 u20 20) u84 84),Z1500,Z1500⟩,⟨Z2382,Z6365,Z2382,Z2382⟩,⟨Z3505,(R Z7556 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R Z7651 u64 64),(R u65 Z24 65)⟩,⟨(R u16 Z787 16),Z4666,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1555 29),Z5241,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),Z6442,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u100 Z180 100),Z3764,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1127,(R Z4840 u8 8),Z1127,Z1127⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5441,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2705,Z6759,Z2705,Z2705⟩⟩,⟨⟨Z389,(R (R Z4059 u20 20) u84 84),Z389,Z389⟩,⟨Z1254,Z4979,Z1254,Z1254⟩,⟨Z1999,(R Z5680 u103 103),Z1999,Z1999⟩,⟨Z2989,(R Z7117 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z545,Z4236,Z545,Z545⟩,⟨Z1406,(R Z5106 u78 78),Z1406,Z1406⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6082,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3328,Z7491,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7680,(R u1 Z41 1)⟩,⟨(R Z906 u20 20),(R Z4749 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u16 Z1612 16),(R Z5287 u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2516 113),Z6514,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z255,Z3861,Z255,Z255⟩,⟨Z1145,(R Z4906 u78 78),Z1145,Z1145⟩,⟨(R u45 Z1886 45),(R Z5513 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2770,Z6835,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4094,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5010,Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R Z5791 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3042 127),Z7233,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z567,(R (R (R Z4284 u20 20) u84 84) u103 103),Z567,Z567⟩,⟨(R Z1434 u20 20),(R Z5131 u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2313 109),(R Z6166 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,Z7512,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7744,Z88⟩,⟨(R Z959 u20 20),(R Z4770 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5347 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z6590,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z3978 u8 8) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1177,Z4926,Z1177,Z1177⟩,⟨Z1948,Z5554,Z1948,Z1948⟩,⟨(R u127 Z2828 127),Z6951,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z481,(R Z4131 u78 78),Z481,Z481⟩,⟨Z1350,(R Z5060 u78 78),Z1350,Z1350⟩,⟨Z2170,Z5907,Z2170,Z2170⟩,⟨(R Z3180 u64 64),Z7285,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u108 Z611 108),Z4352,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1483 29),(R (R Z5167 u78 78) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z6254,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,Z7537,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7810,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4794 u8 8) u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z6670 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,(R Z4023 u8 8),Z331,Z331⟩,⟨Z1201,(R (R Z4950 u20 20) u84 84),Z1201,Z1201⟩,⟨Z1973,Z5603,Z1973,Z1973⟩,⟨Z2893,(R Z7030 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z513,(R Z4182 u78 78),Z513,Z513⟩,⟨Z1380,(R (R (R Z5081 u20 20) u78 78) u84 84),Z1380,Z1380⟩,⟨(R Z2213 u44 44),Z6006,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7342 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u16 Z729 16),Z4531,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1504 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),Z6370,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3531,Z7574,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3586,Z7661,(R u65 Z28 65)⟩,⟨(R u16 Z796 16),(R (R Z4733 u8 8) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1567 29),Z5253,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2498 49),Z6458,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z194,Z3801,Z194,Z194⟩,⟨Z1133,(R (R Z4851 u8 8) u103 103),Z1133,Z1133⟩,⟨(R u100 Z1856 100),Z5459,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2719 113),Z6775,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4066,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1281 93),Z4986,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z5696,Z2032,Z2032⟩,⟨(R Z2993 u124 124),Z7165,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z551,(R (R Z4254 u20 20) u84 84),Z551,Z551⟩,⟨Z1412,(R Z5110 u78 78),Z1412,Z1412⟩,⟨(R (R u108 Z2291 108) u124 124),Z6106,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3337,Z7496,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7693,(R u1 Z45 1)⟩,⟨Z927,(R (R Z4754 u8 8) u78 78),Z927,Z927⟩,⟨Z1639,Z5298,Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z6534,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1149,(R Z4910 u78 78),Z1149,Z1149⟩,⟨(R Z1920 u103 103),Z5521,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R Z6877 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z447 65),Z4102,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,Z5027,Z1330,Z1330⟩,⟨Z2136,Z5802,Z2136,Z2136⟩,⟨(R u60 Z3054 60),Z7242,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4292 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1451,(R (R Z5140 u78 78) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6198,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,Z7761,(R u1 Z92 1)⟩,⟨Z980,(R (R Z4776 u8 8) u103 103),Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5358 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6609,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z3984 u8 8),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1181,Z4931,Z1181,Z1181⟩,⟨Z1960,(R Z5564 u103 103),Z1960,Z1960⟩,⟨(R u56 Z2843 56),Z6956,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z489,(R Z4146 u78 78),Z489,Z489⟩,⟨Z1354,(R (R Z5065 u78 78) u103 103),Z1354,Z1354⟩,⟨(R u108 Z2177 108),Z5947,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3195,Z7308,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4388,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5176 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z6274,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3489,Z7542,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7817 u64 64),(R u65 Z130 65)⟩,⟨Z1101,(R (R Z4805 u8 8) u103 103),Z1101,Z1101⟩,⟨Z1783,(R (R Z5403 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2605 113),Z6682,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,(R Z4032 u8 8),Z343,Z343⟩,⟨(R u56 Z1216 56),(R Z4958 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1978,(R Z5630 u103 103),Z1978,Z1978⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,(R (R Z4191 u20 20) u84 84),Z524,Z524⟩,⟨Z1390,(R Z5088 u78 78),Z1390,Z1390⟩,⟨(R u108 Z2223 108),Z6022,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3293 127),Z7358,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z767,Z4547,Z767,Z767⟩,⟨(R u29 Z1508 29),Z5213,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z6386,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,Z7608,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34142 ok34142)
