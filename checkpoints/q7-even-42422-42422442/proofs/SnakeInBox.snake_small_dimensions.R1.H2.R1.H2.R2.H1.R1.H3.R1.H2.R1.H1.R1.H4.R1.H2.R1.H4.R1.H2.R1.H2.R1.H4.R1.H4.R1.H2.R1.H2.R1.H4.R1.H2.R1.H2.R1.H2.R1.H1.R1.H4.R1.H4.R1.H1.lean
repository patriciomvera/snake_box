import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s36628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 30239724199943) (lf 1135024766928781398) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504384708614) (lf 9150539922645040398388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177901) (lf 1107963581578215438) (lf 16175177901) (lf 16175177901))) (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (node (lf 11611234469) (lf 954842291477413904) (lf 11611234469) (lf 11611234469)) (node (lf 1098999269653364932) (lf 698139315229851656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 8560036937906308562980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 954849988058832926) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 8855392005370522796062) (lf 64324987412517) (lf 64324987412517)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815)) (node (lf 1711436585663037500) (lf 1062958370958917688) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7896026205551422750854) (lf 954870335466537012) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 1008900880973955116) (lf 1564861) (lf 1564861)) (node (lf 7449927751) (lf 138004547862608) (lf 7449927751) (lf 7449927751)) (lf 3277079))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 711647910256951312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15570878600) (lf 8855392018564662329398) (lf 15570878600) (lf 15570878600)) (node (lf 16175194343) (lf 747678905762365460) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187977) (lf 3441023) (lf 1187977) (lf 1187977)) (node (lf 1360147563759878182) (lf 9150593946049359642640) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 135804116066455) (lf 1130533257969762312) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 8781532974780047196196) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 810740302842593320) (lf 3422724115) (lf 3422724115)) (node (lf 846776247694688404) (lf 783718698434543656) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 942183) (lf 1130511269750145062) (lf 942183) (lf 942183)) (node (lf 210014640652382) (lf 140753863868472) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 52228882882575) (lf 1008906383028650038) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 9150666019036560490540) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 6124994647185017716744) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 11342766245) (lf 6641602564839673528336) (lf 11342766245) (lf 11342766245)) (node (lf 14899789966) (lf 1008923970718318656) (lf 14899789966) (lf 14899789966)) (node (lf 17248952559) (lf 9076861015148939018260) (lf 17248952559) (lf 17248952559))) (node (node (lf 9887652990688889487364) (lf 810727102260609040) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174669997) (lf 8855211861385427648542) (lf 16174669997) (lf 16174669997)) (node (lf 778333) (lf 1130494775464869902) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 9003056033251550101540) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295408787) (lf 94562295316515) (lf 14295408787) (lf 14295408787)) (node (lf 65424633159703) (lf 8265096200508301541416) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925283) (lf 138001997414456) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 9076870070726705397868) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 123156241842240) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 9150404811357684154414) (lf 12819292319) (lf 12819292319)) (node (lf 16712016101) (lf 9076861008551869251592) (lf 16712016101) (lf 16712016101)) (lf 3457325))) (node (node (node (lf 4764803079) (lf 3260781) (lf 4764803079) (lf 4764803079)) (node (lf 11745468587) (lf 9150368766067990708240) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 9298167936022699835476) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1044917583901818902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448974183116652550) (lf 1080953530431176720) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557187603) (lf 8855247890182446678046) (lf 3557187603) (lf 3557187603)) (node (lf 8389402717) (lf 1044920335634071572) (lf 8389402717) (lf 8389402717)) (node (lf 8121131065) (lf 891803991053746214) (lf 8121131065) (lf 8121131065))) (node (node (lf 84023517546408279781031942) (lf 819750800632234030) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558581) (lf 810742495222071340) (lf 35737953558581) (lf 35737953558581)) (node (lf 15906709733) (lf 138001863278660) (lf 15906709733) (lf 15906709733)) (lf 3195149)) (node (node (lf 88255274414894044026257412) (lf 1080980466318344227) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55531042021381) (lf 8855446057362144362542) (lf 55531042021381) (lf 55531042021381)) (node (lf 68727060930661) (lf 7305649321597894688782) (lf 68727060930661) (lf 68727060930661)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3260743) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 1135030262339436640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 8855446060660679245876) (lf 15503909063) (lf 15503909063)) (node (lf 16980484269) (lf 6124994653782087483412) (lf 16980484269) (lf 16980484269))) (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906218149) (lf 1116971880478670864) (lf 15906218149) (lf 15906218149)) (node (lf 1098999269653250196) (lf 747682759421771784) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641205941) (lf 1153012775078117412) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 963877533244899358) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 8855401012569777553438) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827031) (lf 882795697320525860) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 130849266335800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220745) (lf 1008905283517022260) (lf 1220745) (lf 1220745)) (node (lf 2056381) (lf 7896161321232462676012) (lf 2056381) (lf 2056381)) (node (lf 6912794663) (lf 1130537662458789992) (lf 6912794663) (lf 6912794663)) (lf 3440925))) (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 8855148803294062952464) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832672909) (lf 8855401025763917086774) (lf 14832672909) (lf 14832672909)) (node (lf 1080995317913796782) (lf 9002758786880050085908) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2885787659) (lf 89619861889040) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 9298275985030361579536) (lf 11745452175) (lf 11745452175)) (node (lf 1108003719927611542) (lf 1107970729612066824) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986896983) (lf 891802891542118436) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 954855490918711336) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 7822230227550390878248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 106994141370981130044981282) (lf 137999850012710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956250849) (lf 1071965570347958342) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1288081172555022350) (lf 1080963973643788342) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389140541) (lf 810743594733699118) (lf 8389140541) (lf 8389140541)) (node (lf 108807751488355205487820840) (lf 738665111048454152) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 7895981161854204739600) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192721) (lf 1080987063388209216) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952553) (lf 7305649325995941199894) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940485) (lf 954842291477176336) (lf 9731940485) (lf 9731940485)) (node (lf 11611218065) (lf 6715398556030482104350) (lf 11611218065) (lf 11611218065)) (node (lf 1827037) (lf 85221681266702) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 1153051257985663012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 8855446054063609479208) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 129752774836280) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 1351843) (lf 131948912074816) (lf 1351843) (lf 1351843)) (node (lf 175926223011896) (lf 1008901980485582894) (lf 175926223011896) (lf 175926223011896)) (node (lf 136905372803241) (lf 7305649320498383061004) (lf 136905372803241) (lf 136905372803241)) (lf 3506479))) (node (node (node (lf 2617434119) (lf 3309935) (lf 2617434119) (lf 2617434119)) (node (lf 15772016811) (lf 7896017190651223769104) (lf 15772016811) (lf 15772016811)) (node (lf 7852433491) (lf 8855446079352376918102) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867061) (lf 8560181045397803286550) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 9731956871) (lf 9731956871)) (node (lf 12282405043) (lf 7822239229252087496734) (lf 12282405043) (lf 12282405043)) (node (lf 1024093) (lf 747682760361295894) (lf 1024093) (lf 1024093)) (node (lf 141303956300009) (lf 1071947978161913894) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10671546503) (lf 963865983540641827) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023607) (lf 8855247897879028072492) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443613413) (lf 1130538759554515012) (lf 16443613413) (lf 16443613413)) (lf 3211535)) (node (node (lf 125906229469349) (lf 1117009268907638868) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 9298276001523035996206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 9076536752677232869390) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 1135039058432458864) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 9298239976024551850036) (lf 15503777927) (lf 15503777927)) (node (lf 62129856929839) (lf 738671706507608084) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1188972292932182022) (lf 3416479) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 130303739076749) (lf 8855391997673941401616) (lf 130303739076749) (lf 130303739076749)) (node (lf 7986667591) (lf 882790748243132424) (lf 7986667591) (lf 7986667591)) (node (lf 139104664330421) (lf 1044925280483213348) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731956877) (lf 1116982328389730334) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 9150593953745941037086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510338129) (lf 137999715794980) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345131196) (lf 1099005860212703288) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 1116999922052169780) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 9298113870836938735660) (lf 2056383) (lf 2056383)) (node (lf 15638257831) (lf 1130534364192292972) (lf 15638257831) (lf 15638257831)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 756683906530738192) (lf 57727112241161) (lf 57727112241161)) (node (lf 15839297676) (lf 9150666024534118629430) (lf 15839297676) (lf 15839297676)) (node (lf 62129856913489) (lf 891794095449096212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476787339) (lf 734173610343907344) (lf 11476787339) (lf 11476787339)) (node (lf 12819226767) (lf 8264898036627138740254) (lf 12819226767) (lf 12819226767)) (node (lf 8120885333) (lf 1130494775330652172) (lf 8120885333) (lf 8120885333)) (node (lf 7986667575) (lf 9076689887159191650340) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1008898681950502947) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 9297969753449839362088) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163)) (node (lf 141303889133792) (lf 1062977062656868432) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 14966841503) (lf 1135014320695902262) (lf 14966841503) (lf 14966841503)) (node (lf 499757) (lf 8855247898978539700270) (lf 499757) (lf 499757)) (node (lf 13282196226605860028456) (lf 7305658325498614562824) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375401))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 9297933711458680799248) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1513271053890756624) (lf 1135039055815114816) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679251) (lf 9002749780780306956310) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 963849490866135056) (lf 1171471) (lf 1171471)) (node (lf 95669055717520) (lf 8264925058224903012382) (lf 95669055717520) (lf 95669055717520)) (node (lf 1827027) (lf 1098963530759962638) (lf 1827027) (lf 1827027)) (node (lf 66528440393833) (lf 91264834273318) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47830836371475) (lf 1008900880973979692) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322663) (lf 6641611587432091074604) (lf 135802505322663) (lf 135802505322663)) (node (lf 7047258149) (lf 134150821412920) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 1351717) (lf 138546787147840) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 9076861010750892507148) (lf 7449976939) (lf 7449976939)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 9297969740255699828752) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 9298276023513268551766) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389300) (lf 1071939182068891670) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671480971) (lf 783713199668355102) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 954849988058808350) (lf 16308953267) (lf 16308953267)) (node (lf 1810645) (lf 1130511268676403222) (lf 1810645) (lf 1810645)) (node (lf 140754200477940) (lf 8781695105466144456742) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14429642887) (lf 1116988373152940067) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119913) (lf 7822239236948668891180) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443547813) (lf 1062958374113345606) (lf 16443547813) (lf 16443547813)) (lf 3408145)) (node (node (lf 8412526040113757855906) (lf 1008923970718318627) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14295801989) (lf 963869282075672628) (lf 14295801989) (lf 14295801989)) (node (lf 16980484331) (lf 78070694739982) (lf 16980484331) (lf 16980484331)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 6346391609265000529936) (lf 127005338427527) (lf 127005338427527)) (node (lf 15637979273) (lf 1080963973643763766) (lf 15637979273) (lf 15637979273)) (node (lf 7449960495) (lf 8560027921910960783380) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731907717) (lf 3539325) (lf 9731907717) (lf 9731907717)) (node (lf 61026049810471) (lf 8855401004873196158992) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038389123694614) (lf 85221278613512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618382004) (lf 140748494667812) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9731940489) (lf 1134993975838007326) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573461) (lf 9298275992726942973982) (lf 134702322573461) (lf 134702322573461)) (node (lf 843877) (lf 140754334023716) (lf 843877) (lf 843877)) (node (lf 7986864223) (lf 1108015258624950328) (lf 7986864223) (lf 7986864223))) (node (node (lf 156136825651220) (lf 100060054945846) (lf 156136825651220) (lf 156136825651220)) (node (lf 1400987) (lf 9298122878036193493036) (lf 1400987) (lf 1400987)) (node (lf 16577781959) (lf 140754334629998) (lf 16577781959) (lf 16577781959)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 8855193839290336739344) (lf 57728185999369) (lf 57728185999369)) (node (lf 14966907023) (lf 1008922871206674496) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363565) (lf 1062930883168305172) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3020005387) (lf 774708755769425936) (lf 3020005387) (lf 3020005387)) (node (lf 131403384938639) (lf 774706001621647390) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956272724) (lf 1130531059214909452) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775440087) (lf 1071946878650286116) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5704425477) (lf 1080956280485314600) (lf 5704425477) (lf 5704425477)) (node (lf 65424767508503) (lf 954855485616947240) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892547) (lf 140754334040102) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 1108015258624950352) (lf 3195139) (lf 3195139))) (node (node (lf 15100797073) (lf 117653516058659) (lf 15100797073) (lf 15100797073)) (node (lf 16980091061) (lf 7822239238048180518958) (lf 16980091061) (lf 16980091061)) (node (lf 136904835915945) (lf 1044909887320424456) (lf 136904835915945) (lf 136904835915945)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 7181017131) (lf 7822203192758487072784) (lf 7181017131) (lf 7181017131)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 747680006884605974) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603766799) (lf 1008895936393117712) (lf 25840603766799) (lf 25840603766799)) (node (lf 131953073651856) (lf 810734798640676894) (lf 131953073651856) (lf 131953073651856)) (node (lf 1728667) (lf 1130494775867523092) (lf 1728667) (lf 1728667)) (node (lf 66528440295481) (lf 1098969576328593446) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10256632915856606773254) (lf 1116999921515298860) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220161174) (lf 8264925065921484406828) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852564549) (lf 17181139000) (lf 7852564549) (lf 7852564549)) (lf 3260681)) (node (node (lf 55528357404677) (lf 963886881576763476) (lf 55528357404677) (lf 55528357404677)) (node (lf 1614019) (lf 9298113871936450363438) (lf 1614019) (lf 1614019)) (node (lf 1126030764565946538) (lf 675618014800035854) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3228021) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059428) (lf 8264961079325340647440) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 134704470319253) (lf 9298276037806919712880) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320629) (lf 747687701855387684) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 878301993499017246) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 1116979577060065310) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510338135) (lf 1062934734277804054) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 891820483057057848) (lf 2072827) (lf 2072827))) (node (node (lf 118209782145171) (lf 98966985769012) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 9150404810258172526636) (lf 499763) (lf 499763)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079)) (lf 3277077)) (node (node (lf 1368103) (lf 1117010363385823267) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1135006070465888308) (lf 1630279) (lf 1630279)) (node (lf 16175177957) (lf 882783597659455502) (lf 16175177957) (lf 16175177957)) (lf 3178821))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 1080987063388209187) (lf 56628540203047) (lf 56628540203047)) (node (lf 1761479) (lf 9298113875234985246772) (lf 1761479) (lf 1761479)) (node (lf 16980484325) (lf 9076861011850404134926) (lf 16980484325) (lf 16980484325))) (node (node (lf 1122313) (lf 3309943) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 963849490866372624) (lf 11611234445) (lf 11611234445)) (node (lf 990909030104334484) (lf 698140414741495816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028053) (lf 8707610890496253411364) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361898509) (lf 954870333990141982) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 9150539910550412492830) (lf 64324987412501) (lf 64324987412501)) (node (lf 778271) (lf 1130494776941264932) (lf 778271) (lf 778271)) (node (lf 1711436585662906428) (lf 1098987168514752568) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1237141) (lf 963869282075574307) (lf 1237141) (lf 1237141)) (node (lf 1548467) (lf 1080958476085624876) (lf 1548467) (lf 1548467)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719)) (lf 3326231))) (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 7822131135164449013776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15570862216) (lf 9150539923744552026166) (lf 15570862216) (lf 15570862216)) (node (lf 16175194287) (lf 7305658332095684329492) (lf 16175194287) (lf 16175194287))) (node (node (lf 1384585) (lf 3473791) (lf 1384585) (lf 1384585)) (node (lf 1360147563759878158) (lf 9298167898639304491024) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1108007568553951430) (lf 1071941932593037320) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 9002893903664964468772) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 819747502097350696) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675319574692) (lf 7822203205952626606120) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 843843) (lf 891803996086911014) (lf 843843) (lf 843843)) (node (lf 141304224751857) (lf 140753998102584) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 157232243326990) (lf 1008906378532118582) (lf 157232243326990) (lf 157232243326990)) (node (lf 4362575925) (lf 9298239971626505338924) (lf 4362575925) (lf 4362575925)) (node (lf 66528037642341) (lf 7305586267904576503816) (lf 66528037642341) (lf 66528037642341)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 6715389541134645952528) (lf 92919941079177) (lf 92919941079177)) (node (lf 15973531790) (lf 1080981565829988416) (lf 15973531790) (lf 15973531790)) (node (lf 141303419347177) (lf 6125057705276382412822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95117487743115) (lf 819744752043212816) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745435793) (lf 9150359766565317345310) (lf 11745435793) (lf 11745435793)) (node (lf 761939) (lf 85221681070094) (lf 761939) (lf 761939)) (node (lf 1117028513516142806) (lf 9076843009546522525732) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 12147925125) (lf 94568939257900) (lf 12147925125) (lf 12147925125)) (node (lf 11437233557518980268054) (lf 9150539916047970631720) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1990851) (lf 10402529336) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 9076897092324469669996) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 123151745310784) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 9297978763947629002798) (lf 12819226783) (lf 12819226783)) (node (lf 136904835899561) (lf 6051207673089068548108) (lf 136904835899561) (lf 136904835899561)) (lf 3359023))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (node (lf 11611234443) (lf 9297942718657935556624) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 9150666041026793046100) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 140747555143702) (lf 2007157) (lf 2007157))) (node (node (lf 9961448981879698046982) (lf 1116982327450206224) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7717953587) (lf 9150395795362336374814) (lf 7717953587) (lf 7717953587)) (node (lf 794717) (lf 1130531059751780372) (lf 794717) (lf 794717)) (node (lf 8121032761) (lf 8560181054193896308774) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546515) (lf 95668450885678) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813353) (lf 7822230229749414133804) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443580645) (lf 1044942876092203076) (lf 16443580645) (lf 16443580645)) (lf 3244301)) (node (node (lf 99517413531813) (lf 1080980471888609364) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221260487139394) (lf 9150593962542034059310) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68727060930605) (lf 738668409583337486) (lf 68727060930605) (lf 68727060930605)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1135030259721961539) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036103) (lf 9150593965840568942644) (lf 14430036103) (lf 14430036103)) (node (lf 9298240007368016167084) (lf 675621313334919188) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12684992653) (lf 1134986279256588304) (lf 12684992653) (lf 12684992653)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 882795691481956388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1225023080250851340) (lf 1008895937332641822) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987297813) (lf 9150548917749667250206) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038111) (lf 891802896575283236) (lf 14967038111) (lf 14967038111)) (node (lf 141304224653501) (lf 134148203872312) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10067542152) (lf 1008905279020490804) (lf 10067542152) (lf 10067542152)) (node (lf 1564851) (lf 8265096202707324796972) (lf 1564851) (lf 1564851)) (node (lf 16040927463) (lf 1130538761970434152) (lf 16040927463) (lf 16040927463)) (lf 3473693))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 9150296708473952649232) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906414733) (lf 8855446061760190873654) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 891794094777892884) (lf 1974385) (lf 1974385))) (node (node (lf 5033287691) (lf 92369916026920) (lf 5033287691) (lf 5033287691)) (node (lf 12819226791) (lf 6420223629252828135454) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553853078) (lf 1130538755527983112) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986896951) (lf 8560181053094384680996) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 963862685005709347) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319459988) (lf 8264952085320225423400) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1892581) (lf 1044926383417786406) (lf 1892581) (lf 1892581)) (node (lf 141304157634800) (lf 1107994367903793222) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 10671546511) (lf 1116992774085738550) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 7822230230848925761582) (lf 4094074925) (lf 4094074925)) (node (lf 13282160193960349040680) (lf 8560027915313891016712) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 15637749925) (lf 8264916043329066860560) (lf 15637749925) (lf 15637749925)) (node (lf 184725470445649) (lf 1117015860944044096) (lf 184725470445649) (lf 184725470445649)) (node (lf 1153054011731837160) (lf 738672807629848598) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11611021453) (lf 954852740864573456) (lf 11611021453) (lf 11611021453)) (node (lf 16174653609) (lf 783713200876404766) (lf 16174653609) (lf 16174653609)) (node (lf 1810643) (lf 137998239399950) (lf 1810643) (lf 1810643)) (node (lf 1117028512710705334) (lf 1153052357497307172) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 954862087049461892) (lf 963864889196724268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 9150593959243499175976) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 138004547862584) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 1368227) (lf 136350381572160) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 1080959575597252654) (lf 175926223011896) (lf 175926223011896)) (node (lf 16175145129) (lf 738667310071709708) (lf 16175145129) (lf 16175145129)) (lf 3277107))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (node (lf 15771984011) (lf 8264952072126085890064) (lf 15771984011) (lf 15771984011)) (node (lf 7852433477) (lf 9150593984532266614870) (lf 7852433477) (lf 7852433477)) (node (lf 66528305913909) (lf 8707754997987748134934) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671497359) (lf 756694358199435294) (lf 10671497359) (lf 10671497359)) (node (lf 12148170899) (lf 7896026205547059920926) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 141303956283625) (lf 1098969576328790054) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282224791) (lf 1008901984982138926) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136297) (lf 9150395803058917769260) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906676933) (lf 108862053679174) (lf 15906676933) (lf 15906676933)) (lf 3244303)) (node (node (lf 99517413499013) (lf 1135023662652096547) (lf 99517413499013) (lf 99517413499013)) (node (lf 1745093) (lf 8264961099116549947444) (lf 1745093) (lf 1745093)) (node (lf 139104396091627) (lf 1153011674090078222) (lf 139104396091627) (lf 139104396091627)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 1135043456478969976) (lf 127005875314855) (lf 127005875314855)) (node (lf 15637995717) (lf 954863182198341686) (lf 15637995717) (lf 15637995717)) (node (lf 7584211047) (lf 7231862348601457147924) (lf 7584211047) (lf 7584211047))) (node (node (lf 1188972292932182020) (lf 3441021) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 8707709974640019669132) (lf 9150539902853831098384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839052823) (lf 1130511267736879112) (lf 5839052823) (lf 5839052823)) (node (lf 134705544077493) (lf 1062939679261130788) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956873) (lf 1116979577060089886) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025196665124454420) (lf 9298167906335885885470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1585320401457348688) (lf 1044925283906158628) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345000124) (lf 1108013059601662008) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4093812749) (lf 1135006073083625524) (lf 4093812749) (lf 4093812749)) (node (lf 1466539) (lf 8265105209906579554348) (lf 1466539) (lf 1466539)) (node (lf 16577847527) (lf 1108015261108060268) (lf 16577847527) (lf 16577847527)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 7822176171160722800656) (lf 31338833158153) (lf 31338833158153)) (node (lf 15839494284) (lf 9298239977124063477814) (lf 15839494284) (lf 15839494284)) (node (lf 62129722695761) (lf 8560181044298291658772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 765696608578928779) (lf 711647910458277904) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 16040583343) (lf 6420241643651337650206) (lf 16040583343) (lf 16040583343)) (node (lf 8120967255) (lf 137998104985612) (lf 8120967255) (lf 8120967255)) (node (lf 113038991888536552793096246) (lf 1153030367264423972) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3556941843) (lf 1008898686447255592) (lf 3556941843) (lf 3556941843)) (node (lf 65424767508531) (lf 7896026211044618059816) (lf 65424767508531) (lf 65424767508531)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131)) (node (lf 1157563659344281824) (lf 1071984262045827152) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8191210140077751713934) (lf 116553870213155) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 9150395804158429397038) (lf 8389107757) (lf 8389107757)) (node (lf 136905372803303) (lf 747672310303211528) (lf 136905372803303) (lf 136905372803303)) (lf 3408169))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 6641611572038928285712) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1135043453861691456) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 9076536757075279380502) (lf 7986896947) (lf 7986896947))) (node (node (lf 17043571204107) (lf 963859940119330832) (lf 17043571204107) (lf 17043571204107)) (node (lf 131953073684648) (lf 8855220868584682405918) (lf 131953073684648) (lf 131953073684648)) (node (lf 2056415) (lf 1130538755930636302) (lf 2056415) (lf 2056415)) (node (lf 8121147509) (lf 1044926379994841126) (lf 8121147509) (lf 8121147509))) (node (node (lf 30238650327047) (lf 1008913530458210348) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968320663) (lf 783720897457799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852630117) (lf 138005084799032) (lf 7852630117) (lf 7852630117)) (lf 3383707)) (node (node (lf 29140078370853) (lf 138551552344128) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 6051198666989325418510) (lf 7315742763) (lf 7315742763)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 819734301314039824) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726246480931749908) (lf 9150666047623862812768) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434528969722038816768052) (lf 1098960780235767830) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 810737553727979550) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 963857187447767070) (lf 16308920467) (lf 16308920467)) (node (lf 16980353237) (lf 1130512368188047382) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437736) (lf 9003056034351061729318) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14429905047) (lf 1135002771930857507) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 7896026213243641315372) (lf 66524816023593) (lf 66524816023593)) (node (lf 15369543845) (lf 1130533262130511942) (lf 15369543845) (lf 15369543845)) (lf 3457297)) (node (node (lf 8412490009117514285188) (lf 1008923975214694486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369543813) (lf 1008905279020466228) (lf 15369543813) (lf 15369543813)) (node (lf 139104127639725) (lf 1098956382189060110) (lf 139104127639725) (lf 139104127639725)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 6420178585559972954128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15570878660) (lf 1116992771199598646) (lf 15570878660) (lf 15570878660)) (node (lf 7449927727) (lf 9002749779680795328532) (lf 7449927727) (lf 7449927727))) (node (node (lf 11342520453) (lf 3359103) (lf 11342520453) (lf 11342520453)) (node (lf 61026049810447) (lf 9150548910053085855760) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804116164807) (lf 1044920334828765192) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150688575524852891828) (lf 7305793448880598712356) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1187981) (lf 1135014319085289502) (lf 1187981) (lf 1187981)) (node (lf 103915996881045) (lf 7822194198753371848744) (lf 103915996881045) (lf 103915996881045)) (node (lf 942181) (lf 91269867438118) (lf 942181) (lf 942181)) (node (lf 25636552814) (lf 140753326932024) (lf 25636552814) (lf 25636552814))) (node (node (lf 156136825651212) (lf 954863187500105782) (lf 156136825651212) (lf 156136825651212)) (node (lf 2056363) (lf 8855446056262632734764) (lf 2056363) (lf 2056363)) (node (lf 16577781927) (lf 1130538762775740532) (lf 16577781927) (lf 16577781927)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 9150341744470226436112) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040648847) (lf 1080980466318344256) (lf 16040648847) (lf 16040648847)) (node (lf 16175194349) (lf 1071938082557263892) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957189) (lf 783715955024183312) (lf 1140957189) (lf 1140957189)) (node (lf 8781505959233624260750) (lf 7822194193255813709854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 189124053745748) (lf 1062934733606715404) (lf 189124053745748) (lf 189124053745748)) (node (lf 136905775440055) (lf 1098968476817162276) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5704687637) (lf 1116985077504344104) (lf 5704687637) (lf 5704687637)) (node (lf 30239992635415) (lf 1008898681950699560) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 107762541953080) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1108016358136594512) (lf 3219847) (lf 3219847))) (node (node (lf 1843345) (lf 117658683621440) (lf 1843345) (lf 1843345)) (node (lf 16980091053) (lf 7896026214343152943150) (lf 16980091053) (lf 16980091053)) (node (lf 15638257833) (lf 1098953083654176776) (lf 15638257833) (lf 15638257833)) (lf 3326251))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 3154468875) (lf 7895990169053459496976) (lf 3154468875) (lf 3154468875)) (node (lf 16309199059) (lf 9298122900026426048596) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 8560036930209727168534) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750411) (lf 1008885487811190800) (lf 25840603750411) (lf 25840603750411)) (node (lf 131952939434128) (lf 7822230222052832739358) (lf 131952939434128) (lf 131952939434128)) (node (lf 1126021967398977690) (lf 85222083723284) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 8121147449) (lf 1107976775717552166) (lf 8121147449) (lf 8121147449))) (node (node (lf 10256777031044682629126) (lf 1135001672419213347) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 8855220876281263800364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852564517) (lf 17181925432) (lf 7852564517) (lf 7852564517)) (lf 3293449)) (node (node (lf 88253503491431971867082756) (lf 1008922875703066708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 6125057700878335901710) (lf 1941613) (lf 1941613)) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 11068532857727317475340) (lf 8855256889685120040976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134705007206597) (lf 698134917183275016) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 7231871364596804927524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745353871) (lf 89620801388574) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579221) (lf 1134993975837982750) (lf 31339638579221) (lf 31339638579221)) (node (lf 794719) (lf 1130537656955863062) (lf 794719) (lf 794719)) (node (lf 2056435) (lf 140750642249784) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 98960543318068) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 9297978762848117375020) (lf 499755) (lf 499755)) (node (lf 7047274567) (lf 140754334302278) (lf 7047274567) (lf 7047274567)) (lf 3293461)) (node (node (lf 30239724216359) (lf 1117010366271782998) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762288046086) (lf 7896161325630509187124) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 132507057823917) (lf 891790796914212878) (lf 132507057823917) (lf 132507057823917)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 56628003266567) (lf 1080987063388209219) (lf 56628003266567) (lf 56628003266567)) (node (lf 1892551) (lf 8265105214304626065460) (lf 1892551) (lf 1892551)) (node (lf 139104127590573) (lf 9076897040647423164430) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 22541129293831) (lf 3342711) (lf 22541129293831) (lf 22541129293831)) (node (lf 12684992677) (lf 1008885487811166224) (lf 12684992677) (lf 12684992677)) (node (lf 1098999269653364884) (lf 1130485978969063432) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028021) (lf 9002758795676143108132) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44531361898505) (lf 963859941058854942) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 9298113863140357341214) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101321431) (lf 90170355810340) (lf 15101321431) (lf 15101321431)) (node (lf 1711436585126035516) (lf 140750776483896) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10134659209) (lf 963869287243235380) (lf 10134659209) (lf 10134659209)) (node (lf 1548459) (lf 1116987273641459756) (lf 1548459) (lf 1548459)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663)) (lf 3375389))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 7895918111459421437968) (lf 1384489) (lf 1384489)) (node (lf 1486246156182241290) (lf 9298113876334496874550) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16040943791) (lf 747678907372978196) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 1360147563759845390) (lf 9150666003643397701648) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 999917328870719638) (lf 1130534357481406472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 9076680879959936892964) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 92363272028195) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 8264925063722461151272) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 843811) (lf 1130512369261789222) (lf 843811) (lf 843811)) (node (lf 141304224751841) (lf 9076861041537218084932) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 157236471259158) (lf 1008913531129298998) (lf 157236471259158) (lf 157236471259158)) (node (lf 4362575917) (lf 9298276000423524368428) (lf 4362575917) (lf 4362575917)) (node (lf 66528037642281) (lf 6125057697579801018376) (lf 66528037642281) (lf 66528037642281)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 774698305040252944) (lf 11342766217) (lf 11342766217)) (node (lf 15973728398) (lf 1117010363385823296) (lf 15973728398) (lf 15973728398)) (node (lf 16175177961) (lf 738672806019235862) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940491) (lf 89619861864464) (lf 9731940491) (lf 9731940491)) (node (lf 16174669993) (lf 9297933719155262193694) (lf 16174669993) (lf 16174669993)) (node (lf 778323) (lf 137998239203342) (lf 778323) (lf 778323)) (node (lf 1117028513516142774) (lf 1153049058962374692) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 14295408773) (lf 94562496806956) (lf 14295408773) (lf 14295408773)) (node (lf 11437512781245968695334) (lf 9298113868637915480104) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1990819) (lf 127553751547960) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 1153056760375722092) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 123158389325888) (lf 352291) (lf 352291)) (node (lf 105015575691422) (lf 954858784151830574) (lf 105015575691422) (lf 105015575691422)) (node (lf 15638241449) (lf 6125057699778824273932) (lf 15638241449) (lf 15638241449)) (lf 3408175))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 810727102059282448) (lf 15772000427) (lf 15772000427)) (node (lf 8929188018558074372242) (lf 9298239993616737894484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415221) (lf 882787995705966614) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96216999387275) (lf 1116971880478695440) (lf 96216999387275) (lf 96216999387275)) (node (lf 7717969971) (lf 9297969747952281223198) (lf 7717969971) (lf 7717969971)) (node (lf 8389369941) (lf 1130538756333289492) (lf 8389369941) (lf 8389369941)) (node (lf 141303956300021) (lf 1044926379995037734) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12282159251) (lf 95662008434734) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 7896017206044386557996) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241477) (lf 1130531062973005892) (lf 15638241477) (lf 15638241477)) (lf 3326221)) (node (node (lf 125905692598437) (lf 1117009263874179107) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463387459588) (lf 9298167915131978907694) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68726792429613) (lf 8560027918612425900046) (lf 68726792429613) (lf 68726792429613)) (lf 3473723)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 1135030264486920288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 9298167918430513791028) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 9002686729286012026900) (lf 1957999) (lf 1957999))) (node (node (lf 9740061023700435124228) (lf 3375485) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906349229) (lf 7896161305839299887120) (lf 15906349229) (lf 15906349229)) (node (lf 7986667603) (lf 85221278416904) (lf 7986667603) (lf 7986667603)) (node (lf 139104664461525) (lf 891802890870915108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724190736521) (lf 1008893184392585246) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 9298122870339612098590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826975) (lf 1130512369127571492) (lf 1826975) (lf 1826975)) (node (lf 141304224522429) (lf 135247849717816) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1302683) (lf 1008913530995081268) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 8855392013067104190508) (lf 1564843) (lf 1564843)) (node (lf 16577798375) (lf 140754334580840) (lf 16577798375) (lf 16577798375)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 9297870661063897497616) (lf 31338833174537) (lf 31338833174537)) (node (lf 15839494340) (lf 9150593966940080570422) (lf 15839494340) (lf 15839494340)) (node (lf 62129856946281) (lf 1044916484390191124) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 116559171977283) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 756691603112132638) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 140747891343368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 8707755005684329529380) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161436819) (lf 963862690173468712) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 8855247895680004816936) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (node (lf 141304157634784) (lf 9003056051943247773766) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14966579351) (lf 1116999922186387510) (lf 14966579351) (lf 14966579351)) (node (lf 499765) (lf 7896017207143898185774) (lf 499765) (lf 499765)) (node (lf 13282196222757368004648) (lf 1153011673687425032) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 8855211853688846254096) (lf 128104447385737) (lf 128104447385737)) (node (lf 184724396580880) (lf 1135030259721961536) (lf 184724396580880) (lf 184724396580880)) (node (lf 1990771) (lf 8560027923010472411158) (lf 1990771) (lf 1990771))) (node (node (lf 11610988677) (lf 954842291477438480) (lf 11610988677) (lf 11610988677)) (node (lf 16174653585) (lf 7822203200455068467230) (lf 16174653585) (lf 16174653585)) (node (lf 2056413) (lf 1130531059349127182) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 1153055656032239652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 1008900880973791267) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 9298167911833444024360) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852597349) (lf 130852286480440) (lf 7852597349) (lf 7852597349)) (lf 3482023)) (node (node (lf 1400995) (lf 136347495456832) (lf 1400995) (lf 1400995)) (node (lf 21475369020) (lf 1116988373153087534) (lf 21475369020) (lf 21475369020)) (node (lf 16712016041) (lf 1153011673955860492) (lf 16712016041) (lf 16712016041)) (lf 3326259))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 8855247882485865283600) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 9298167937122211463254) (lf 5704818709) (lf 5704818709)) (node (lf 68727329300533) (lf 1044917583902015510) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745239183) (lf 774708756708950046) (lf 11745239183) (lf 11745239183)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 1843421) (lf 85222217941014) (lf 1843421) (lf 1843421)) (node (lf 1153058410315284712) (lf 1107976775717748774) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429708439) (lf 1008901980485607470) (lf 14429708439) (lf 14429708439)) (node (lf 35737953542185) (lf 9297969755648862617644) (lf 35737953542185) (lf 35737953542185)) (node (lf 15906676901) (lf 138001997496390) (lf 15906676901) (lf 15906676901)) (lf 3293455)) (node (node (lf 125906229502117) (lf 1135023665269669972) (lf 125906229502117) (lf 125906229502117)) (node (lf 1876165) (lf 8855256909476329340980) (lf 1876165) (lf 1876165)) (node (lf 16175177963) (lf 747675607227482126) (lf 16175177963) (lf 16175177963)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 1135043458626453624) (lf 100617059360903) (lf 100617059360903)) (node (lf 13356277897) (lf 963870381587300406) (lf 13356277897) (lf 13356277897)) (node (lf 62129856897071) (lf 7305649324896429572116) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11342520455) (lf 3473789) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 9298113855443775946768) (lf 1433647) (lf 1433647)) (node (lf 7986667543) (lf 891797947497889800) (lf 7986667543) (lf 7986667543)) (node (lf 9298276040563618513108) (lf 1098968476816965668) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956873) (lf 1116999920575774750) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 9150666011339979096094) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 17248821469) (lf 1062939682415673380) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513899808129212) (lf 140753058463800) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 156134677839884) (lf 1135014320561684532) (lf 156134677839884) (lf 156134677839884)) (node (lf 1466523) (lf 8855401020266358947884) (lf 1466523) (lf 1466523)) (node (lf 16040911047) (lf 1130538762238869612) (lf 16040911047) (lf 16040911047)) (lf 3440927))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 7895963147455695224848) (lf 57728185999397) (lf 57728185999397)) (node (lf 129757137633420) (lf 9298276005921082507318) (lf 129757137633420) (lf 129757137633420)) (node (lf 1657386792662171752) (lf 9002902902068126203924) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 756694357259911184) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 6641602572536254922782) (lf 16040452239) (lf 16040452239)) (node (lf 8120967253) (lf 1130512367516958732) (lf 8120967253) (lf 8120967253)) (node (lf 136905775538391) (lf 1044925280483409956) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5704425491) (lf 1008898681950724136) (lf 5704425491) (lf 5704425491)) (node (lf 31339772698647) (lf 8264961092519480180776) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1099005860212703312) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 116559171977280) (lf 1302673) (lf 1302673)) (node (lf 1024061) (lf 9297969756748374245422) (lf 1024061) (lf 1024061)) (node (lf 16175145191) (lf 8560036922513145774088) (lf 16175145191) (lf 16175145191)) (lf 3457321))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 3154485291) (lf 6715398548333900709904) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 747680005273993238) (lf 16577896691) (lf 16577896691))) (node (node (lf 25839664226315) (lf 963849490866397200) (lf 25839664226315) (lf 25839664226315)) (node (lf 1080959579624636560) (lf 9150368773764572102686) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971)) (node (lf 66528440393785) (lf 1062940778772758566) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 47830836371463) (lf 1080958479508570156) (lf 47830836371463) (lf 47830836371463)) (node (lf 855784546461073558) (lf 7822203208151649861676) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7315693637) (lf 135250333057080) (lf 7315693637) (lf 7315693637)) (lf 3178761)) (node (node (lf 29140078338053) (lf 963886874261880867) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 666610815545278478) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 7822239221555506102288) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 9298240000213807661152) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 9003056025554968707094) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911367) (lf 878300893987373086) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 1008893184392560670) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2072797) (lf 1044920335768289302) (lf 2072797) (lf 2072797)) (node (lf 140754200477928) (lf 1153049059096592422) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 100615985488019) (lf 1135002774548742190) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511308765289750364200) (lf 8264961094718503436332) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (lf 3178773)) (node (node (lf 8412526037914533249156) (lf 1008923970718318659) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369674949) (lf 1080962874132135988) (lf 15369674949) (lf 15369674949)) (node (lf 15906726061) (lf 1107963581578018830) (lf 15906726061) (lf 15906726061)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 6641539514444890226704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13289160840) (lf 1135007169977516086) (lf 13289160840) (lf 13289160840)) (node (lf 13503521126143666995246) (lf 9076536755975767752724) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 61026049777679) (lf 9298122862643030704144) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116164759) (lf 1130531058946473992) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298262528114529304756) (lf 882795692287361060) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1187977) (lf 774711505823563816) (lf 1187977) (lf 1187977)) (node (lf 134702859460773) (lf 8264916056523206393896) (lf 134702859460773) (lf 134702859460773)) (node (lf 827459) (lf 137999849816102) (lf 827459) (lf 827459)) (node (lf 25636552798) (lf 140753461166136) (lf 25636552798) (lf 25636552798))) (node (node (lf 1279072875734794252) (lf 963870386754863158) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 2056347) (lf 9150593961442522431532) (lf 2056347) (lf 2056347)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 9297915697060171284496) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040845455) (lf 1117009263874179136) (lf 16040845455) (lf 16040845455)) (node (lf 141303419363561) (lf 140747421122580) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3020038157) (lf 810727101253836816) (lf 3020038157) (lf 3020038157)) (node (lf 11745468585) (lf 7895981169550786134046) (lf 11745468585) (lf 11745468585)) (node (lf 189124053827670) (lf 1130533258238197772) (lf 189124053827670) (lf 189124053827670)) (node (lf 136905775308983) (lf 1107975676206120996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10182981059645083369476) (lf 1134999476013858856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424633258023) (lf 1116985074618204200) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 138001863180344) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 9076861061328427384936) (lf 3227907) (lf 3227907))) (node (node (lf 15033680016) (lf 117653516083264) (lf 15033680016) (lf 15033680016)) (node (lf 138551150149804) (lf 8264961095818015064110) (lf 138551150149804) (lf 138551150149804)) (node (lf 136905372803301) (lf 140746615619592) (lf 136905372803301) (lf 136905372803301)) (lf 3375405))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 7181033515) (lf 8264925050528321617936) (lf 7181033515) (lf 7181033515)) (node (lf 14295916691) (lf 8855446078252865290324) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 8707610882799672016918) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750407) (lf 1008913528579162128) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 7896017198347805163550) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 137998641856532) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 140748628885542) (lf 8121131113) (lf 8121131113))) (node (node (lf 10256777044238822162438) (lf 1135001675037114412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107989974220062870) (lf 9150368781461153497132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6778560549) (lf 1130512371275055172) (lf 6778560549) (lf 6778560549)) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 1008922871206674499) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 9150548926545760272430) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 738668407972724750) (lf 68727060930667) (lf 68727060930667)) (lf 3277113))) (node (node (node (lf 11208417415) (lf 3211639) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 9150404794865009737744) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510330671253) (lf 698136016694919176) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 7305658340891777351716) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6420178585566483398790) (lf 86865915412510) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864371) (lf 7896161313535881281566) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510338079) (lf 1130538756467507222) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 108857020432440) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 954862082686615587) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 954857684640202796) (lf 417835) (lf 417835)) (node (lf 7047274535) (lf 138004279394384) (lf 7047274535) (lf 7047274535)) (lf 3162391)) (node (node (lf 56628003282983) (lf 1117010368419266646) (lf 56628003282983) (lf 56628003282983)) (node (lf 1468229558381068294) (lf 8265096207105371308084) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16980517101) (lf 1044913185855504398) (lf 16980517101) (lf 16980517101)) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1117015860944044099) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630343) (lf 8855401024664405458996) (lf 1630343) (lf 1630343)) (node (lf 15906676909) (lf 6051207677487115059220) (lf 15906676909) (lf 15906676909))) (node (node (lf 22541129293829) (lf 3449251) (lf 22541129293829) (lf 22541129293829)) (node (lf 11611185293) (lf 1080943082922835984) (lf 11611185293) (lf 11611185293)) (node (lf 1098995421161226388) (lf 738675560167014408) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205973) (lf 9076545771971115532324) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44531361882121) (lf 963857187447791646) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 8265105202209998159902) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843423) (lf 137999715598372) (lf 1843423) (lf 1843423)) (node (lf 14020088509751603462204) (lf 127550328799288) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1237129) (lf 1008905279020367907) (lf 1237129) (lf 1237129)) (node (lf 1548443) (lf 1135001672419377196) (lf 1548443) (lf 1548443)) (node (lf 7986798631) (lf 1130534363923857512) (lf 7986798631) (lf 7986798631)) (lf 3391773))) (node (node (node (lf 1335435) (lf 3293529) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 8264852992934283558928) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906611397) (lf 8265105215404137693238) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 8560036929110215540756) (lf 16040911023) (lf 16040911023))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 11745452199) (lf 9298239956233342550032) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 1098963530357309448) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440148023) (lf 1153029267752779812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161191059) (lf 92369916002344) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 9297942731852075089960) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942187) (lf 91269867634726) (lf 942187) (lf 942187)) (node (lf 141304224686305) (lf 1044943972181082182) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 157236471259150) (lf 1080963977066709046) (lf 157236471259150) (lf 157236471259150)) (node (lf 532541) (lf 6715425586424339398702) (lf 532541) (lf 532541)) (node (lf 13282196226605860044900) (lf 738665109437841416) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 15637749927) (lf 7822194185559232315408) (lf 15637749927) (lf 15637749927)) (node (lf 130856783495310) (lf 1135024762163740736) (lf 130856783495310) (lf 130856783495310)) (node (lf 17248952557) (lf 7231862349700968775702) (lf 17248952557) (lf 17248952557))) (node (node (lf 11610988683) (lf 79169334018064) (lf 11610988683) (lf 11610988683)) (node (lf 16174669969) (lf 6641611579735509680158) (lf 16174669969) (lf 16174669969)) (node (lf 1558297154291384394) (lf 1130512367651176462) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 1117028513516011702) (lf 9076861023945032040484) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14295670933) (lf 954857684640038947) (lf 14295670933) (lf 14295670933)) (node (lf 11437512781245968695318) (lf 8265105207707556298792) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8929278100447367282850) (lf 138004279394360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326211)) (node (node (lf 417827) (lf 131952334995520) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 963865983540789294) (lf 175926223011896) (lf 175926223011896)) (node (lf 16712081641) (lf 738667308461096972) (lf 16712081641) (lf 16712081641)) (lf 3457327))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 7822230214356251344912) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 9298276022413756923988) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 891795194960723990) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 1134986279256350736) (lf 9731956875) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 819741997895434270) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761941) (lf 738675561106538518) (lf 761941) (lf 761941)) (node (lf 136905775554793) (lf 1062940778772955174) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 954858789453594670) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 8264952087519248678956) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638241445) (lf 1130533261996294212) (lf 15638241445) (lf 15638241445)) (lf 3162383)) (node (node (lf 99517145063557) (lf 1117009266760155220) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459221259480481796) (lf 9298239972726016966702) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 9002749776382260445198) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506491)))) (node (node (node (node (lf 548875) (lf 3162443) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 1117024659922944112) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036103) (lf 9150666023434607001652) (lf 14430036103) (lf 14430036103)) (node (lf 7584211051) (lf 6125057704176870785044) (lf 7584211051) (lf 7584211051))) (node (node (lf 1188972292462395396) (lf 3391869) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15906218125) (lf 8265096187314162008080) (lf 15906218125) (lf 15906218125)) (node (lf 5839151127) (lf 137997836550152) (lf 5839151127) (lf 5839151127)) (node (lf 139104664461493) (lf 90165322645540) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956877) (lf 1116979577059827742) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 8855446048566051340318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843297) (lf 90170356006948) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 17180524600) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269907) (lf 1116991674574110772) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 9150539918246993887276) (lf 1564827) (lf 1564827)) (node (lf 15638257863) (lf 1071986464089030764) (lf 15638257863) (lf 15638257863)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 6346436645261274316816) (lf 57728185999399) (lf 57728185999399)) (node (lf 14765555852) (lf 9298167919530025418806) (lf 14765555852) (lf 14765555852)) (node (lf 62129856946257) (lf 140747420925972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476770955) (lf 136350381572163) (lf 11476770955) (lf 11476770955)) (node (lf 16040452263) (lf 7895963155152276619294) (lf 16040452263) (lf 16040452263)) (node (lf 6510272597) (lf 140754333794312) (lf 6510272597) (lf 6510272597)) (node (lf 7986798647) (lf 9002902910864219226148) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 963877533915988008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9150395800859894513704) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885)) (node (lf 141304157569248) (lf 9076861042636729712710) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 12819095695) (lf 1135007172595253302) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 8264952088618760306734) (lf 8389107765) (lf 8389107765)) (node (lf 13282196226605860044840) (lf 747672308692598792) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 15637749897) (lf 9150359758868735950864) (lf 15637749897) (lf 15637749897)) (node (lf 184725470322704) (lf 1117024657037197376) (lf 184725470322704) (lf 184725470322704)) (node (lf 7986913395) (lf 8707601875600417259542) (lf 7986913395) (lf 7986913395))) (node (node (lf 774698310208405636) (lf 954870333050617872) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174620817) (lf 7895990176750040891422) (lf 16174620817) (lf 16174620817)) (node (lf 1810587) (lf 1062934733740933134) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 891803990382542886) (lf 2039929) (lf 2039929))) (node (node (lf 30238650327059) (lf 1008900885470511148) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 9298275998224501112872) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047258181) (lf 138004682096696) (lf 7047258181) (lf 7047258181)) (lf 3514795)) (node (node (lf 1466531) (lf 138549404860480) (lf 1466531) (lf 1466531)) (node (lf 21475369016) (lf 1135002771931004974) (lf 21475369016) (lf 21475369016)) (node (lf 9150666052579048063144) (lf 140746884055052) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 9150395787665754980368) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852433429) (lf 9298239994716249522262) (lf 7852433429) (lf 7852433429)) (node (lf 68727329169461) (lf 1062931982679932950) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911371) (lf 774706001822973982) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 9297978755151535980574) (lf 12282388627) (lf 12282388627)) (node (lf 16980386013) (lf 137998776074262) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315284712) (lf 140748629082150) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 819749694476828716) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443547845) (lf 1130531063107223622) (lf 16443547845) (lf 16443547845)) (lf 3326223)) (node (node (lf 6641602578041397330052) (lf 1135023667417153620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613957) (lf 954862082686713908) (lf 1613957) (lf 1613957)) (node (lf 132507057873069) (lf 747675608838094862) (lf 132507057873069) (lf 132507057873069)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 6198817656675055681552) (lf 127005875364007) (lf 127005875364007)) (node (lf 15637995657) (lf 1008906378532094006) (lf 15637995657) (lf 15637995657)) (node (lf 7584210991) (lf 738671708118220820) (lf 7584210991) (lf 7584210991))) (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 25841409253391) (lf 8265105194513416765456) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513076) (lf 1107975676205924388) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187983) (lf 1134996726899245086) (lf 1187983) (lf 1187983)) (node (lf 99517816152213) (lf 9298239963929923944478) (lf 99517816152213) (lf 99517816152213)) (node (lf 140752589668572) (lf 140748495478820) (lf 140752589668572) (lf 140752589668572)) (node (lf 9335178535360133824700) (lf 1099008059235991608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156136825323532) (lf 100066497396790) (lf 156136825323532) (lf 156136825323532)) (node (lf 2056371) (lf 9150548925446248644652) (lf 2056371) (lf 2056371)) (node (lf 16040911015) (lf 1130538762373087342) (lf 16040911015) (lf 16040911015)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 8264898028930557345808) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040845511) (lf 963886874261880896) (lf 16040845511) (lf 16040845511)) (node (lf 132507192107241) (lf 1044916484390387732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140957195) (lf 774698303698001936) (lf 1140957195) (lf 1140957195)) (node (lf 96218744414351) (lf 6715389548831227346974) (lf 96218744414351) (lf 96218744414351)) (node (lf 189122443133012) (lf 1044920335097200652) (lf 189122443133012) (lf 189122443133012)) (node (lf 136905775538359) (lf 1062939679261327396) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3556941829) (lf 1008913530189774888) (lf 3556941829) (lf 3556941829)) (node (lf 65424767508519) (lf 8855256902879259574312) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990887) (lf 1130538757541249062) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1108013059601662032) (lf 3187075) (lf 3187075))) (node (node (lf 1843359) (lf 116553870237760) (lf 1843359) (lf 1843359)) (node (lf 12685058221) (lf 819750793988456494) (lf 12685058221) (lf 12685058221)) (node (lf 16712016103) (lf 1153012773199069192) (lf 16712016103) (lf 16712016103)) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251147) (lf 783705504295010320) (lf 3020251147) (lf 3020251147)) (node (lf 5839151123) (lf 8855401042256591503444) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 7305658333195195957270) (lf 16443662547) (lf 16443662547))) (node (node (lf 17043571204103) (lf 963877532305375248) (lf 17043571204103) (lf 17043571204103)) (node (lf 131953073684624) (lf 9297942726354516951070) (lf 131953073684624) (lf 131953073684624)) (node (lf 2056403) (lf 747682760227078164) (lf 2056403) (lf 2056403)) (node (lf 8121147497) (lf 1071947978161717286) (lf 8121147497) (lf 8121147497))) (node (node (lf 47832447049751) (lf 1116987273641295907) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220161190) (lf 7895990184446622285868) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315693605) (lf 138005219033144) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 55528894341157) (lf 963886879429279828) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 9150539919346505515054) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 6051207674188580175886) (lf 16040943787) (lf 16040943787)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 7896026197850478526480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 117112149942421) (lf 9298276029010826690656) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 9076861016248450646038) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671480967) (lf 819744752982736926) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 1080950779504230430) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 1130531059885998102) (lf 1826911) (lf 1826911)) (node (lf 140754200461544) (lf 9076861025044543668262) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 118208171532435) (lf 819754099167117364) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511308769138242388008) (lf 8855256905078282829868) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167)) (lf 3195157)) (node (node (lf 8412526040113556504708) (lf 1080981571400237142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295801989) (lf 1116991671687970868) (lf 14295801989) (lf 14295801989)) (node (lf 139104396091621) (lf 140747018272782) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 6715326490739862650896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556637982856) (lf 8265096208204882935862) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194347) (lf 1153011674492731412) (lf 16175194347) (lf 16175194347))) (node (node (lf 11342585993) (lf 3408255) (lf 11342585993) (lf 11342585993)) (node (lf 1360112928808026126) (lf 8855446040869469945872) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 135804653068487) (lf 1062934733338279944) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040562678857908) (lf 8560172045895129923620) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1543675923) (lf 783718697226534947) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 9297933724652820332584) (lf 134702322458773) (lf 134702322458773)) (node (lf 827427) (lf 882796796832153638) (lf 827427) (lf 827427)) (node (lf 25636487262) (lf 1108019656671526968) (lf 25636487262) (lf 25636487262))) (node (node (lf 1302559) (lf 963877534855512118) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 9298167914032467279916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076870068535266164902) (lf 666607515399782408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378424328) (lf 6420241635954756255760) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15973728454) (lf 1135023662652096576) (lf 15973728454) (lf 15973728454)) (node (lf 16175194345) (lf 9003056024455457079316) (lf 16175194345) (lf 16175194345))) (node (node (lf 3020005381) (lf 810737552788455440) (lf 3020005381) (lf 3020005381)) (node (lf 11745468561) (lf 8264916051025648255006) (lf 11745468561) (lf 11745468561)) (node (lf 189124053827668) (lf 1130538755796418572) (lf 189124053827668) (lf 189124053827668)) (node (lf 135805995245751) (lf 140748494864420) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12147925139) (lf 1135014319756378152) (lf 12147925139) (lf 12147925139)) (node (lf 65424633258007) (lf 1134999473396121640) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925315) (lf 108862053597240) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 9076897090125446414440) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 123151745286179) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 8855256906177794457646) (lf 12819292335) (lf 12819292335)) (node (lf 16175145189) (lf 1153049057083326472) (lf 16175145189) (lf 16175145189)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 8855220860888101011472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309215443) (lf 9150593983432754987092) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 82468741251094) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961376916589078724614) (lf 1080943082922598416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3691421747) (lf 8264952079822667284510) (lf 3691421747) (lf 3691421747)) (node (lf 6510321749) (lf 137998642053140) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 882796791798988838) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10256777044239291965446) (lf 810743593928343587) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 9297942734051098345516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076773038304034852) (lf 107762542051396) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178765)) (node (node (lf 88255274414891845003001860) (lf 1008922877850550356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 9298122879135705120814) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 7231862345302922264590) (lf 68726792478765) (lf 68726792478765)) (lf 3309881))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 9297978747454954586128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 134704470204565) (lf 1130481580922486792) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 747687703466000420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1187857) (lf 954852741804097566) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 8265096195010743402526) (lf 29140480991253) (lf 29140480991253)) (node (lf 778327) (lf 140754333909014) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 1044943972181000248) (lf 2072701) (lf 2072701))) (node (node (lf 118209782210711) (lf 954862087988478004) (lf 118209782210711) (lf 118209782210711)) (node (lf 172627352502314) (lf 963864884029161516) (lf 172627352502314) (lf 172627352502314)) (node (lf 7986864231) (lf 129752774836304) (lf 7986864231) (lf 7986864231)) (lf 3211543)) (node (node (lf 30239321546759) (lf 1135024764781297750) (lf 30239321546759) (lf 30239321546759)) (node (lf 12027736550504384708614) (lf 8855392017465150701620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091565) (lf 1071934784022380558) (lf 139104396091565) (lf 139104396091565)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p36628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e436c85510b5a214439d879f03be0c140c18e30816301641548f271ada35ac306843f0a1206040c1834f069638c477e839f1fd602c4754447b88ea11ec26d431d8a1e06f215bc59104410aa60e58591048e087a058c241050a0b4200ac0b1056e03f2005c6b30a3616b2003c7411fc6041c042805f00b6002c0038001030637bc7128ed1002a1b3c36d86e30dc23bb47728eef1dd6166432485630b9e104c1258edf1cfe11b47e0401583563b440c18e251a52349c1ed80ff00b2100c21d82a91dca163c2098edf1f8a11b473f8ff10392092c2b382f703ea07c400a801705020a1414480fd03021764158854705e20e7a154c43b1dd234a469380591fd63f6473f8edf039201542b98dd501fa3fdc15882a9063a04a466f839e9bab10ec7748fd91dbe3fac73f8573039210e41ed8025016237c42028dd49bf313c42194df18ae601540e48d291a4e0a240fb82f71fe2119c23784271dd63e7c26d4dd59dd234a477385d91e610c762b98055039234a4693805905620aa407982bd1fee07dc09482f7073e3fc418e846f1dd5332e34586f299930ba41ab47db87520f3218ec56f00aa0a1418e81f68e833fbc1a5834f06a616740e58fe3020e021402d808300b20024000818302d61d046f88e011baa1b6c664821f048e09046fe87db1bc5332602d83531c0237c436d81831baa332c664834b03960abc1078fdb1bfe38dc2098df91f8a11b46f18ff10ace0a1417b81f09c6f016c0418dfd08463ff46f1857300aa337e14281f28e8316740e583db01fe01640048001055a10ec10f80fd048e09040c880b108463c343a08f3b1d7238ec7848f330fb715e47f647419e1a03fc004800119be18ac3a08e8f1e0e15442bb85af10a21cec3cf80bd03b91d06786800900021d0471b8eb5060a0dd43ed873b0f3e02f40ed47418c563c342bb85af10aa1d043ee83750aee3c3431585af10a21cec3cf800900023cdc2a88feb03ba09d471c86471c793cde7868e171a220c2475d856f1d7e191c2ec8eb71e63151c3268f569e1b3cc478386d71e193cc637186db1e6d337e004800119be3a3c78385510aee16b442882d70e7609b47fd4cdf9e62337c6888feb1af93cc60048001073e0b5c136828d0bb23ffc71b8eb51e620c142ab837503be40067f287da9fff15dc7ff85470c9a3d5c71c8feb1d6d3d5e2bb800b00121744316854b0a523d5c2d74fff801200042a4856f0b5a214442a873b0e821e7c3ee81dd06ea385c1848eba9fdf16740e58107010a016c02c8fc91fde08827fec1831fd637527f8c00700023fc41ba4ffb8f3e07727e2c55d00160004236830507d23f141ba4ff990ce1f727f1c10700ba01847f18e67065a017402f805b00b239647e88fc89fc70cb4083808500be018402d80591fc637ec77082ad0396088c10d85970b2209040c18f291e4e3aa477e8feb1c613fde1ec81c900aa00b27fac45909b53fae1828fea9fe304f43bb87da9fd7002400085770dc615447f54fe3865a041c07f805f00b601647f18fc91bde06ac07e8025080606027f1cff1065a041c07f805f00b601646938def1a5206ac21c8403030204ac7f184da9fe713c426d4ff1865a01640e5859d0442041c042805b1fdf00240008183055a37546f882af048e09046ff8dfd1bc61b8c2bb8fec8eef222c3bb4865911221927f6c551060a3fae2d681df1fd33f944284fe790463f96445879e8f47143c25e47498e921e8a7f1c1bd0a2a3bba7f0c24704413f7e01680b3832202ca7eec0ff03793f662368fd89fb70aac153839e9f8315741828fc107d13f6600580010a9e15dc37185ad1f420fa27ebc8551fab219c4124fd3861230027e8cdd9055a39623c8c4ed085d1d4e3c88753106e144a7e7c59b04413f360a0814500593f2e27884829f633ec42894fc9839616741114fc78c0210c27e2c7fb11161f6a3b1c87f0ec53f0e2bb8fa29f8304f43fe877990ce1de242fc87f10bd3efe32a86949f7b3ef463a8601173d3ef62fe860917353eee27783b91f731be438a4fb791161fea7dac59d04413ece3c388388f7f22443df4fb1911e20e23a5c74b103d3ebe3ff88350f413eb627a84349f5717342114fa989763e9e3fd888b10453e963e888870f113e8e00580010a9e0f9c2d68fa18ff6222c4284f9f8cae11927aac5e90a523d5442d4f9d8cd20ebc3814f9b8baa182a449c7d1110e224a7ccc52b0d893e5e3a7889690e3164c362414982920fdc244474d8e9a21c27bfc3b11efd3e5644d888c9f1b0eb47c64f9386be0e4c15d4f91839a073c1cf4f8f8df20eec30487169f1b13a433487029f171fbc3c3c8910f0d3e267bb83c89f0f1fbc3e7c8910f9d3e161ee84da9f0703340f582929f0304c433184849eff13a42f187049efb0ba47bdc261076e0e7a7bcc4e903313dde44787ee9eeb078c16c4f7385be0d1a7b8c4e90e053dbe44487a49edb3d441e74841914e1fd61e487518ea21fd239bc737108214a27b5cf670e3d3da61518f6791461f1e43987c68f8722743e14f65824a00b27b1c4590909223e448888e9ec30f347afc1a71ebb1fb47adc89d0f213d664528799907a1e6244dc89d11353d5e4278f55911221027a9c3cd1ea3226c44e87ec9e9f0e9c1e680bd1e9b1fcc0cd874f8e9e1e32085c0bd0336042c7a5c78711221dc27a4c4e3074e06627a3c4fd0349) (ReplayFast.packedGroup 6 0x3aa483b858d20f941de0308eb70aa63aec049875d0fd620348388ebd0caa147428c875d0eb61fac41a880d0f5a0ffc83f848b092641dc73f50559d6a42b482a50b980ba42e2861c7eb1109430621590289087222c4218528a147158411290a2a16f072c11050ada16a42b485b90bf8b1e072c112821f055a378c02d9089006e022c3ab888b0ff6411485550bd8b1e0f6c1128d111d1e08b473f81cb0442087c83686b7054e170485dc5d90a8d42de856858f044a104c74e8037210a39fc02f82830b9e158c85b8ebaa10b42b42c781cb044a087c1568de300b642142b285631d3a3aec85cc037216f4114733808aa10b421475f50b59cfe08b474743fd80c20f4c112822d1cfe072c1fe50b380060382856d0ad1d1d42be03083d3092642bc1ff50b18b9e0a0e3248ebe815f012c08d80af0506033a857c8031012222443387550f02022c002815ca15b3aa403083d3044a08b473f81cb0b220ff610f906d055a0a5475c8de30b020ff44018807111221fc3aa876b01c2000c045504388263a741e88037208542ae75d86eb1d7d42a60e1805f1e13161c78440938122000404950a787a200dc1f450a3a146173a852c6550e121a52851c6431d7d41de36483531c95415675a905520ed42862c3906f1d79427e3659088a13b1b3c36d86e11d7a425e75d8655212d426e1968335212242662508e4aa12f163c20186c2a12b1e1c3c9509384d20e7a848c58f0d92104c32a8e9d21163aea82ad089006e41540498e679cce1fea847c4bb097a057c26f84fd211b3afc3758ebb0c9e1acc2bf8740a11700dc822505587a24152365c03707d241142338ebb0ac61b2a844c4131d39421e2b1869aa0ef41dc75a50858b22091c841c6490b9d42060e18589041539c60e183351ce2024283fc3d30386162410583ff065a122c364507d9d523c360308ebd1e1a41c283dc80b20b6082283bcea920ee39fc030809120f31d743f5880d1dd941de7548061012241d63ae90738fd620347f0d0711d7a16440e583fb1c960d4c7f0507187a6161424883fea0df1ba475f43fb87a6124c1fd506d855e0aa2835c2f706e941a611c8e8ea05740ac3d7501d8afa0cd4371901d1cca4142833d041011d419644490638eaa023a830c1831c95417e1458283073d41767db8804a0b720d43d643e791161fec1f350598b2621c482bc53d0c51415601b83e6a0a710ac74e50518a9616b2827c5ad209b3bac825cdff109d412601981831c2d411e305853d0d2941161e88559208711ac1f450418eba1fac4068eeaa07f0f4c1fd503d8a0e06f2255c3d310120fea254c4a909a212aa81dc459094d40e632a856f0a8d40de0c48e16a06b11b41f45033a0464096812815ca06301740ae8005011d40be01b808ea05b0d0480e502b8fd621642d45029806a00c46e5502787a60ffc0ad902586562022811c585092e0ffa810cffb00c2407e42b808f06bb20d43ad435b86b60e2c1ae4def838237ba80ec1c32021406e0e18337045e082c73285aea0331ea480bc87f0ed540560e1822d0412404e737808ea02315f4034820aa01f070c08f8335041605743d5832b90ce1e02193c32b07060c9a806c4fb20171c74804cf590349401e284840309453ed60408fb4a00b05b428584a6a0073ffc5fc83b316c13ffe1d483a3074a2db234fc1c9009a07ba34cc69f0a5e1a627fec8950f8321cc3e04ffb8af616b27f7c6e51d7d3fb612a82a29fd715cc0fb447788ee136a7f1c0ad019d3f6632a86969fa319542b786969e6b0efc1aa4f0b8a8a00b2783cf0b1e6a3c1a7e2c52b0a5a18a2783cf0b1e0d3cd63708f349ed73dac1514fc38ad63e6a785c6e30dba3c2a7e0c65510e13e7e05680fc9eaf1be439646cb8caa1a6a363c6c70a6e1b2a79dc1cb1e6f166c1114f33914e1fa61bf87f70fd13cc61a38f2b91421f5e44387d69e53116c3304877911621da793c1cd04c600b278fceeb1e1b38ec0484e3d80c238f2784c33704153bbe01085469ddb1624775c3d307f93ba615986289dcf1b743718f1e9dcb0ad408a82d89dc30f4c03683fe90f7219c43d4edf85d20e7a739c1cb0b2e151a738c20b1cdf3dbc3aa4e6d8a0e1102733c88b0ead39967b7884e9cbf37fc40a4e3d87a60ff40468e3b900622243aa481b910e206a71cc5470df6196c26d4e378b16173a718c37f0fda22743f04e25874e0f2a705c3a90e0138061e883e69bff22244014dfd899e10ba0eec1c103b937c637d8df09bf70f442a783e69be3195c26d4def860a154401f81de9bb3153c2d647d986ea1e9444487d89bab1a443894d6d82da142c0d94d6b89e20fac2174d278d1a19ec2a34cdf8a261e7e1e6883b107a1fca3bdc6f909e61a0c38b474588de066238ac4f50e291cee37c87130e2a19542b485468e73004439d87388e83144c38f80b1913620da004c55103b9001e083805d00c2001c7338007020e021402e805f00b601646ec8e591fa2072c2ce8fc90552087c73682411c96397c3718009087639c200ac7450ef5002673685770aa2397c07f800900023f0c2d68e6510a21cec3cf81df03ba0bdc182830704da09d47058e731cde0b5c23f856f0c8e17f434f869d0d6e1bd2003c107010a03fc02f806100b601640048001000e37ec77081ab055a072c00a80fd0552009479380b11e52165c111821f06a6090477e8f2b1d52)) (q (ReplayFast.packedGroup 6 0x18fc2215033892e0ce481947a39d521dac7258da91d1e016401084930f461b3c81f880310122224433875510421e0404584bd000a40a4287815b023621a60cf81bc8f473aa46d487a31cfe1644365862b20de124c2c883d3215a18fc75b8eb90b02174485783ff065a202c10e8835052a21a2838c3b906410ade11682b682bf03640af506f8aca158c74e90b91d751e8e11685891ce11dae7258e8f07a601641128493048e39fc15bc5890f46024619a9080810b3ad40428da9082e02146d48eb5030e3aa420c8e9d01463a3c725806b09260adc04886cf20c102467478ea90146392c15b849300d6106474e83d3012240da15bc32d066a0ada048d053012215242aa876b1d6d41960e58fb489131af41ad42b79cfe072c15b4487890e132c2445061a06e414e08f846d02ba12ec821c7830fd620a27f0c49307fe2024433878102ba047c81b487d8d7a12a23d1d05b07fd1dae36d8ebf1d7a190c28f45858c92158c28fc58d0b9d0d2e24983fe81230104236811f07d205743fc808791121df2042ceb501223a3c1a5808720ee0212255c4950d650d2e0438085095608b41a544aba13e021404384ab1c96147c75e9089011e1d6c41a87ad1e120d2a28fd0890b1e147c28c84a108263a742ac8ebb0caa1b2419683531cfe017c82944ab810a021c844805d011e1d6c41a87ad05560d2e73f858f0a9242b4209834a8557147c28c81a1866a082a043cea91d1e021c6e590290555021e74781a11d52018407f8087044a08b42c28e7e810f3a3c75480850a36146425580871d7912ae83781a0855742fc73f822d05550d2e2558eb6834306841a590b48e330a5430e44ab8aaa3a721a5cea90342018483e41a19d52068474742ab80c2021428c9066834306840428549055600140198e17069639fc25590608697164485842ab80c2023c832875d20e639fa0d0c24720f1021e030907109221b6c4058803106a222444187550d66023c19c9074810b0684112808701fe34446878e8f045a39fc0e58591217e0aa41108dcb05560d2c0d08e8f045a39fc8368eb901fe021c85f8dcb044a02142c28ea90e323af42bf85910396088419686cf1c961254855864f0d6621f444587fb20851c6615482ab0b2208940e582211a22343c1a690bd20be191416d45858b22072c110832d20da3ae415482ab0d9e3f844058803106a222444188210b0a3af424884bb097a137c38c908c8b0b3444687834d0f45068684f8e8f0b0a3aa48448087011e1d6c41a87ad0ed63af47848e7f217e06846e54f0983863c220d0c0870b0a3aa4844808f0ed63af43aa88890efa1d743f588851052163c84c80ff1a22343c0e5822105523c3419683bf1bc60684725834b86961e8e82f85c705b50686367849502be068425d84bd09be42323b5c75711161fec37390431d751616043906f1d7a1dac2c28e7e8ed7021c8378ebd00c21b3c07f82a91e1a0a547f08de31006201c444887f0eaa20843b58061011e000c071819f09221e8c0de50998b9a021a843c337066a426475e458580be0cdc2c290808a471fec236888b104612fa043c523010e372c85f90b48fff17442f445858f5e1fac4068584810f148c04390b48507047c0ae40878a46021c042822501fe344468781cb0b22087c11083bf20da0a9c75c907d08263a7485187ff06960a0c1cf47ff9d7a15fc7258ebd092a0cb474783590db60ba417890c50ffe1fec41a888b1106208c35984bb0c9e421a862c3d1208a0fa4843cebb08ce421a851c5910396089410f82a704423444687907f05070a2c14182daa0fb41b475c85910396089410f829501063aa48518fe10b0241f475b486990d21872291c523213f017c02d909f1cfd414e809820a8a47148c75490890a46414c75450bf8202427e7868de2a0a7023c2098e9d07cf0f441f387569e1b0ab415445238a463c3401b90532051427629c853b005916160308eec8a4701842918ebd1d6e161473f909b1c96412475b80610b0a415473f509b87a60d04811908120b7416c4054f0d8a463af40308f0d20e116162918ebd0b0a01841fc80830b220aa4123906d052a3f8475c907d9016174441a88690c3a18ac365c5cf0aca1072291c6cb1cfe41f47548523211300dc84445239d1e017c04787570eb6222c41a87fb0f5a1f7c84e909b00be070c10583750a460bdc84f50918936136a83ec6cb20f339fc02f90791d1e017c83e50858a12136a83ec08f000a12ac83ad0491c9512ae02f8335092605743c088670955419602f90559dda3c3683288028d9716346888d0f03963c347548247043e0884209834d06a63a7472583d1006e0174047875711161fec365904507d23aec23385630caa1a541dc8fda9e1b072c2c68061048e088419683531c963c340478005092605743c0886710123f82786c06120e90ff62c08eea81233ad482a8f0d01223a3c1168e7f0b2242fc1fe8ea89e1b024485a9085012302447868ea920ef104c75f8e9d0dd6156475d4f0d9e1a41bc0484f1f80c241c2048c51f0a323c7c75e90771cfe017c048875b106a1eb483e4f1f8a323c7c28f90771cfe017c04887570eb6222c41a87fb0f5a082c19690911d1e12847388e4aa0ef3c7c2c790770a9242b612386450b9d41fe1a68351073d3c7e75480610a323c7a83bceb70aaa3a742099076a0fb082c19b8e8ea0ef) (q (ReplayFast.packedGroup 6 0x1f7e1df8f7c8f1b1e341bf883d0fcd1f760d580fc8f4b1fac3d741a1845e0682110c00b031208823c0c5930d851c3673285aa87ff175421f42219c2e0074754857b1d1e088473f822f0fba1e92110cea9003a3a3c70b857b07a6002c0e580730fba392c08f84930e1a0ffc75e88090b36219c3c08283065a028c11047dd830e002a3d2ce4b0926403a3c1c6550d991df60208dd91f42056a359c6b321861e0a3b3c22f0db23c243adce650b590d4e0e583531f9d1c361e990328baf412c2d5400b803a36a4834800a893f410c0ae449b852a03821a6c50d087d088e08b80fc82b70f442a7903480170d342458da9003a3a3c37187dd02b6016402f805d00b639fc7258de30396167425082ad1d7a088c196817f00161fac3ae809301fe001c7cf8dca82b71f7c0c18e8f0fba0d34205834d003a3a3c37187dd1b52392c3b38ebd1006166424d849f0fbe0f6c6888d0f02b61d6c28c85770afa16c475c8e7f0c560abc11186bd0c52175c83f84db1d7e1c34395475b803a1e9481c8e9c82b700746d48e4b0dc60d34245884f10aa215c4448867106a1df4412875b097a023c049850f000a03fc434815a90073a3c00e85a1039639fc128908712761af449147df9d1e1f746d4801d0dc60d342458e1721121d743f5882910b21dac25e8ebb0a1e062c2508ebd0af241442d78eb70c563afc384872e8fbb36a400e86e3069a122c75483d30af601841ff87a51016200c74e88351112215c3aa9051011e430475b44399f160f1a1a5c3d306950d361a6818308711e9601b901f1bb110e66d484391cfe017c00e857d21563a3c3718e1721121d6c41a87ad1e123af42cc87de887342ac1a6807f07b636a4747801d0dc616846888d0f0396108c3d28ebd0af220bc02d8de308721f7470b812500a611dc0169029015a215c6e58835000e1d6c04947dd869a42ac2ce807f039636a4417805b1bc60ab4111832d07b610e400e87a51d7a15e42d084231d1e1b8c6888d0f1fe240a442a885710ce20d43ee875b06ea024c18480071d76372c2148feea05300746888d0f0b5a41442a68eb71d76109c7f74ff19a22343c2338ff1061211ec75d501d88ea136a417c34d1b5220bc00e87a50b4242ac1a683db08463a3c371875d0fd6007475e857910b216b42a68ebb0b5e18ac8288eb71a22343c75f870907d61cbc28385151fdf37c426d812b08c91e9600e90ab069a16746d48e8f0dc6425c84f82ad1d72378c2bb805b0fbe20ba1a6cda91d1e007437185a11c9601743b38ebd069a39fc128857d1ce2068480e80ff0f5e1e9475b87eb111221643aa85af011e18ac8148f37851e0b6a3b3c495211d0d3600e85a1215602041ed859d0846072c6d48e4b00ba3a3c3718d111a1e3fbc844808f0126385c81480ff0ece40e428c85770b623ae431582af1e6e0d441a6905f05ad1d9e42a88670fba213c44487671b523a3c7f7809301fe392c02e808f2052000c01790891c2e00742d090ab0102108c0e586e31a22343c85983eb21623cdc14a82ad1bc6038c0cf903d088942ce04081cb055e10dc79b847721630cb41a8834d06ea417c17b80cf004a052a857c50d037941ae09384da8fbf1d6c41a87df0eba1fac42c801d0b5a41442a4854d1d6e3aec32a8ebf0dca1c24364906b0d2d3fbe3ad88350fbe1d743f58859003a1684855808107b6167421181cb1d1e1b8c6888d0f0316014c81c85190aee16c475c862b055e10dc79b832d06ea0bdc7f7847708fa1bdc0a5812709b613b4856c4f50e5d11f682b86c288ef11f423b4fef8caa11fc2b78fef0d3540e600e85ad20a215242a68eb71d76195423f90390be23fbc34a50ab803a1684210508f8db20ce4847800b8af2002a852c1c3053a08221f4c3d107d1428e0e1820a8343070c2be81a0a1430ee41cf509f855e425a83dc1c307fa0a7483d50998202023284bc07d03960d4c79b506b865a41aa848c569214922162bd8eea80172164442800aa11f1fac3ae8783206142362a686dd1ff54226019808ea09303cc016482fa092023a40fc4c7103e221c417504d8af64132733ce67011d41f624f9090a0f310e426d5077a166022283ac069201d41ce2788484a0df0034070474189f61d027f0c3090daa1f6242ec88b10b91f6611683370fb23c2275ac0e10fc322243b34085913a1f841bf401d9d6a021400e80811cfe01ec6f180751b5201fc72580591d1e3f848508335045a070c738820b01fe04043d287ab1b96222443387550f02023c8188005006e12540ac8e9d1d7a067c21486e90cba06f27f0ce7f1d1e08b47258fe10b0e3af42098e9d006e023c3ab888b0ff6411484b4fe1845a0cd40e1820b0f4a22243aa9089011d3c7e16580ce803b021400e8eb49107047c3d1c46d008204f23b5c46f09751b2e1db83288cbb141c28b40718caa1b0a00ecea9003a01cc73f85891d1e01c4725833507a601647f042b7865a0562145c75d0fd6203481f401d9b523aa402c801d00fa39fc0c18e8f045a385c057c03320a900766d48e8f1d520164009801f003a34446878e4b0ed61e8c07f818b083a124c2b282b71cfe01e43658de30d9e04046e580af019e0a2c14783eb0296197475e8f1f0672202c4018809106a2224433888310421e04847465d8b22008401186e720fe0c8c10e865d055e42ea15bc3d3056d1b2e2c880790d96) (ReplayFast.packedGroup 6 0x3dbc6ff81a11c2e392215bc0a3015606240c380a100ca0adc1178e8d1c22123c7228e17092620241958fd508860a0c25d832d08de1e0c74a42b78142106c51a84430c1a0adc51b81b7142e28c42808511874e0f347a8871e856f12bc1f58a32815702ac7408e79082a39ec6ed80a1056e062470742b7927611b429187f90ffa143c04387791faa061c74484bb1c861254031811f11063a1c18485991d0a06f43728655033e0adc36440ab882a02ac6f28ddf1bba15f41178dd90efa213c6e98f6f030a375c069c069034102ae20a80d3105e02840c380ab03123a44726833500ca386408f804108da056428884be82b30f4403281c3104620847db8739010e3dbc1f481590a32036c106451188da010408f850f07ca1fe4043886902b102ae00580d3082a20bc0c38065038608bc0c480aa891f391474b835b0682125453b40ab9c8a0f44708811f008224ec23687f90ffa1cd43bc8fd50156029c44184bf09760eb4271819b0a22123c40787848a47148c49d482f9d3e08bc74545b19c8e0cd474540d58a9e20ba069c0a100ca070c20a80a3001616c40c38a3b16663a4474f8e4d07a20cd40c48e19023e010423680d3040e0aac06a8eb907d1034e3d387ab0e720cac06981589477019451d8b3303123a7c70c846d1466121c3728ec4966715f4750884f1ede06242be8fb50342391c3be8e068b63019420a85b11d2e3b0c752857d20361df475e81851c3916c620a81870b620d6c1a0849516651e0632d87809d47054439c45d79dd618c42eb4ea18b5a16bc2a6854f0c623a8c7508ea7206b19543728780a067213c814cdff1c2d3f863718fe0a04f152c31985aa9d5b10ac032820b2146152c3d68ead1016385a7dace910afa3a2c7088fb512761df42cc87f90d9e1b747b78e952146195419686c89f4f3e9c1f1502389da10b280fd05d0079406e2a786e3041540562a686df0b5900f601e8dfaa02315641f4500f8a1a0f040d94f939f2603827f8c57d0b123aaa7f7c3350505394e2b285631c8e39440209044892312447294feb892641d27f0c42b20a2393a7e7c3351d393f2628384449f6b3a2c7088e911baa1df27c9d0170e793e3e278842e9efb091403988889ee7124c24a8eb08b6339347228e471ca6390c2a780650ecd16be2d885190b5d14760e18335034208bc10587a70a3a1ce27b8c0a70e713ca642785a69e1b15ac2194dd59baa3a5c36b8e90909b1b644264d0d9a16343426d4eed8656004275fc3bf1f253af619a83371ca53aee3a187ac9d731cd43fc4eb79f423aa62a785aa9d3b385c73fd05b1cfd39c637b86550de9222e4458e169bab1b6c3718ec2913b1344220489181c24064104488b901a1e941044889855e221e2cb821e91031324220487f8ef200423a2c4e30e8921ce7c28fee8f07164c3c1486780d6409a426c57d2035212e02f9014909308b4738410b8762042a3b3c57d0ecd11f62c9847c908f160483d47d980be1f62422c05f1fc10aae03482aa907b01b484d483b87a6408a048c06d012120d63208ee88013070400448338df237520a4c4f1029107860e081e083b707040ed41df8382077a1f1c3d107c50f961e883e490630d847b9420d83860832103c1c3040d08260e1820888030f4c20047f78dca42423cdc7f70f351e3e3fb878e8fcf20f43f347eb907a20ea173c7eb05cd1cfe3f5873e8e8f1fac3a3476f8fd61dba3b2c7eb0ec91d763f5875c8f9b20d43e64743906a1d0a413c835104d202e41a880a8edb20d43b647b590e61ed23b9c8730ee51f4644387d08fcb22443f247bb91221eea407c89d101d1f4e44e87d28f73219c3dc482d90ce22023dbc87f0f6d206643f8818884b222c212476191161d823f1c8890fc51cd644487348abf21342af4529909614a2415c8490a51204e42385289023211429444c79066131a407c82b098d1f9e41884c68fcb20b42634425902210923f1c80f08491f36409842486ff1f9c1bf47cb8fca0dfa3ddc7e306fd0b9e3e682e68f731f2c173425f8f72097a3dbc7b704bd1cfe3dd825e80231cfc008473d8e7a004239ac73500211d0e3a180108e8f1d1c0084e8f8e1215a482343fd80ce0ff273fc06d210139960e48fea9c971bec7944e1780da3bb26b6c18d1ad91c5637c87149bdf08d46f7412f831e04ba330c6fb0cc1087e0e5821e843b072c10e41f7839207da0fac1c903e907c60e481f083e707240f9421b8396086a2ecc6fd0bb11c4e37c87128e231be4388470f8df21c3a17ac1cf05e911961ee846483df07240f741b3831a06ca38bc6f90e2d378e1da8f7086a701f41a94dcb80f23c326d4c0811f91344627a8f8e9a1f019c0368dda90b3058c016401d8e621a0c397400b8016061c00e42218e161cba105c57d03861d6c105401d80160884725801d00d6018c7548de30f5f1674153c07303960914156821e8443392c73f8069003b392c110800b003a3a3c37182a71cfe070c2be822f066a40443d787eb10b2376420a8e9c8ff7142422242a7803a072c110800b048a3ed41968e4b1d1e1b8c05084151d3a36a400e854f039608842ce800b00ea091410f82af1d7215dc1538fb50dc63444687907f1b96169c3fd88509b970074315862d1d6e0a3416d4da99d7a125483047fb91161fec81b893b8082056a417c5790eb640b2412c0490835200e16c8f7b05b5)))) (q (q (ReplayFast.packedGroup 6 0xa1c6e14de587fa38ec045475f8e6a1d7c0604de1a0523bda6efc041060a077a6eec069066a428a6edc2e9077e0d626eac4c9094d374e0a38f629b8b059c0974dc38ace07ca687cfe510a216aa599c45921092a6e021855d14ee0c14400874903bd29de23683e8947715740ee8faf07d1147685b821f03ea1f7c0f9434f8ae607d20b0c34f1dee05847be851d088524ee2b981f28a3b0d3c77b8f7d1e8206247208415082e3c9479e8f390aee18c42a7893b1f6e21446e185a6869f061c1a78f3d1cee147420b8f2e8a3b062472081611c0601942c4834b092620241958283066a3c621a7cd0f0afa0d3c0b08e0300ca06247208a3b1d8e011c78c86e30efa3c942b981f3050e37440538039030e39dc08f851c9477154451d857d1fca2144495cdc30b590d3e0c48e41044a093c1248f3d1e323b1c2be8def1fd229da0f7c04703dd0a9e28484a2830b19047a241619b8a01bc0b08225030a3c9420c8f3d082a3cbc59981871cee01ac249834b10120cac141832d1e3208bc77b82ad0435061678c8161044a01bc6ca8d9312563b1c0238a9b1e7a0614599822f1ba23bdc15382ad0a56167410d81f303ea3cbc174828505020e7c1a78e7700d6407c7754a9b9b96105c77b8f2f0b122a6c6e2c1891c812a6e0d08dc50ff124ae11a82271e7a372c77b4161925605841278f3d1666091477b84151e5e40cc53b416182c23752495ca9b1e49058678c81871666062472086e30efa3c940378115082a3cbc1e981851ba200e473b84a9023e0d2c03584931ba62014404892b1dee1ce419582ad014a058254dca9b1bab3cf46e58ef7082e3cbc6e9c589030e062478c8e771fd6390254dca9b166715d42be82a71ded2a6e0c28dd11e722a6c01e8fa114ed061679c8b331baa061412282491dee3b1c2be8ddb1ba63c926edc5510afa16ac4279029082a3cba0c2cdd51e722ccc0568045022a01bc6ed8ec70aa2061479283d9082a3cbc2bd85ab109e37fc814834b1dee39dc0e582ad105e086a0c2cddb1d8e375479c8b33030a374c77b8575054d376e0228dd51e720a1c0f9852b07da0a9c79281851ded37560568045022a37547638dd7850e033a6eac2351e31374e02185510b5637264288fb71c0137166ff834b030e39da6e1c6e31e312cce3188f411efa3bdc5998d0f845e3c62599c6311e823df477b843b1e5e385c40588570afa18ac7728a7784923c6476386e30aa216b20c2c57d030a29dc754418590a2213c7db8f6f127639040c28f1901a639da54dcdd10fee29de31586311dca3d0251dcdef1e3128d62be8231041128ce02f8231211128c654d8aa1110f12bc5494883885e132421f41598af63bac0ac880690d30ae4443482f805a05d407e4161843603f4196819f02c11fde75b803c8f070f041ac434b80d60d2a3bbc7c10f9516c617483208b0b166c10f452385e2392a28fc2690a8d0f96268844480cf019c03982451112061c221806700e6091408e88890b3a419410f83bf07c9124626a8440889b15ec2a7904e87cb3f240de815f8a1a06ca0acc819089d02ae2c585610c6e173a038c5610b9d019e05180ab00ce377436786e30dc21b6c6f28de71bd216146f54067815601c420b841902b239f473d8067030e390c249903f100a20243bb832b031239e4707888306ca0a0a0acc0710156028c03281591c2e201440388091f6e20641958fd5023a106420b800b030e06242d8815f089a18ac324844b096a387c02083e4889b1b3c0058491089a12dc235846d1c22386c36d85630a3e3872226c4b50892113462b415f8016148c0af449189261244703858d1ca6173a291c4b3096a2a34226c881113a120a0acc4171d1a1b3c37086db1d5e3ac42c28eb280e302ac0c3818902b201c470b8809065601946ea844d1c9a148c748444d80ca1b3c3718e451c22124c08f815d065a1b1a0acc1591d0101c66ea86cf089a3aac74885990dc201c4760444d9baa1b3c37186dd1d1a3a54106c59900e105663718e78815702ac20b841902b2376c6f08ddf1a1e16240c38dd7092610044048fd5031212ec2368dd282bf385c72f844c82b302ac20c841702b239f473d8067030e390c249903f10123f540c484bb08da383a0acc0ab02b21e0c08e81870312385c40687a510123f5419588051f6e162403287f7041a384470383350926057a3fbc7f709262a6c25d846b08da386c3758e1e8fef068470347839c2e20241958065083216c60c381890b62391c7098493050508364028fb70343010423683e482b302ac20b84191d36061c724806503123a3470a8335008211b408f905302b23dcc25f850f1d6619243748730815702ac1068ddb1bca37847f88d0f030e375c2498401101a1e940d08ddc8d933f54404420d8156106c005820d1d0239f4033857b1dd637fc427848f1d06061c72186c9020610ac6e246c99cfa124c08e857b1dd6202419580a3146a39e408e81891c1e0a0c1b38a82856f1e1c7a4420d81560adc74886c91d55057e0af820c8d93385c404832b00ca061c0c48e4d0a4738642498fee891f152c31985a6856f02ac20d8189030e01947f8800b056e040c2478e8d1c22391470b8493101237fc1958fd5109e0a0c25d84bd0682119c23784491d2e3a5474c85a70fee152c749448f845e123c42785231f9e0cd47568dc88a473f846e1448f80ca) (ReplayFast.packedGroup 6 0x380c0b08dc100b60fec77b8e4100663c64116818501fe02243ab8fb7007a0684792403d9c820fec77b81611b8200cc7018f19045a061402d80ff01121d5401e8f3d1bfe10a201ec3fb1dee3c640b08dc11c06016c7208033045a061407f80890eb23fe43ab8fe51bde3b1c01e8f2500aa15cc79c81930dc60ddc17b8d9303ed064e0c2811b1c06390478c83fb1dee05846e0822d030a016c01980ff01121d547b790a3065e082414b8dd103260214495403d9e3205846e08e4100660fec77b822d1c06016c0c280ff01121d5c7db803d023637420c2ce4102c2370478c83fb1dee08b40198e0300b6196428c8f39020a02243ab87551fca3dbc1048295030a0b5c1368d9303b63b1a0c2c18502b1364e0b08dc11c8200cc1fd8ef71e3208b4701805b020a02243ab876104da0a1c6e880a7018124ae3f683cc83b70c140ed46599e7239040b08dc11e320fec77b822d0066380c02d8159020a02241ae88570cb218ac31f8f3d0afa16aa32ccf1907f63bdc0b08dc1045a39040198e0300b6041404487550eae196479e8dff1f6e385c7978a771c2119660b08dc11c8200cc1fd8ef71e3208b4701805b020a02241ae88570eaa3dbc3ab8fe50afa37bc51a90a31d8e16b414a82d905ae0d941b481e314c9149632c82f4885305846e0805b085114767fc83748853104c214449b8ae6015428e447782c2024c6e043fb9c060fec0ac82af0b2e089410f807d0102004c79783d31cee05846e0805b1e3208cc7638de71ba200c4053810101161d5c3aa8dff0fc23bac81f80df0a4a3a8a1fdc1591c0611dc79e906d010201f473b849b0eaa37fc79781611b82380c02d83fa88ef380c23b849b82c2370402d83fd1ba2126c7638035011d126e0b08dc104820a1c02681f30ae640bc792447782b20abc2cb81611b82380c02d87551bfe11dc7638241093511de0ac818502b20abc0b08dc11c06016c2cb8551006a1d5c7f281df05ee3c642ad8f431bde39044958f2f0c5214b429e8159086e16840b08d951b26100c21184770d3a13d426d8ddf824e1192495c7551bfe221224dc21f0102221479743fd8062016c84c415982b20d7442b83fd1e7a126c7a08f190dc616bc3188f38905f045c16c415982b2374424d81611b8220bc003c007012520be0b08dc102b23744018849b011d10a67758f2e82b33c640b08dc10852016c70180ad00be3bdc0e5805d1cee01641fe8f3d1c3a3b1c2a881591e5e0f6c7a08577093604441568da9105e013c0258f391e4a39043188ea91fd2377a214c3fd1e7a3874763855108523d042bb849b02c23704047835d10ae24aa70ec429093605846e08e471c06016c0478e471c3a380a723c10f009a392270ec1611b82016c02683fd1e7a3d043aa835d1ede215c73d8ef71bd30a7451a442982b23cbc1fe8f3d1e8205846e08d951b2600040178003006a00dc0198ec71e4a39042b98f391c3a391c2148e03050e37a41208ef7053a038480c8a34885302b403d8ff7024e10a483c4e4782c237040828e491c05387679c83fd1e7a00bc0b08dc1006a3b1c01b8f250066390470e8f430a9a03fc7a08577093618c42d5885706ba024a70ec573063e032c0fb41599e820ff479e81611b82018470e80ff1e7218c40ac4e1d9c8e013c026804b1e4a3b1c7208f4107fa3cf40b08dc100c215dc70e83fd1e7a153c24d87a11bbe3c62723ce471cdd39ee7a083fd1e7a15dc24d8287048207cc2a485711e3216b436f8f429cdf0fe42214e4782c2370472380351d8e39261438fe28baf15dc2eb4e4787fa3cf40b08dc100c23d042bb849b20cd38f60878fe28ab70c1c2ad81de9097157470043fd90960ff46e8849b1e8205846e08f3908263cbc2c08031020e38f2709c14706493796174835890970ff421847dda0020dd23d4d0290ea90ff67a083fd048e3bdc2c181611b82017c1258ec7006a3c6479c849b1bca380c08880ad0f52023c3aa8f6f1bba39dc03b87dc8f5305847098dc087fb3ce424d8f4102c237043d48ef70b22372c701805b020a024c3ab87551f6e37fc3f083fd1e5e0204154829501c2000c4258f43208a38462098f24909738442b185cf0dd63d123d4c49b1e8205846e0805f0b06212c7018105053a08243d487ad202e0d7483b484b9e82160c0b08dc100be3c6424d8111015a391c797807b08263c9401b808f10961d5414a8f6f01fa37740d58e769c8f3d042c181611b82017c24d8eeb1f9e203473b87a5035601dc104829501f9384e14a884a9bd305846e0802f006a07cc7634de58b06017c082829d011a39bc10443e787ce023a24dc1611b82126c6f28dd1009a384a6f2cde51e7a00bc0098de91c373bdc0b08e1b1b8138764058eea9bd305846e08dcb0552380c14a805b014e04040458eb50ea937960b08e471b81126e7a08de91ba205846e080311bca3cbc70e8e0300b6040404587570eaa1d843f08e4902c2370408080a700b639ec76382291dee020424d82a89cf705846e08031044a159c0f98e5384da030270ec1611b82394c70e8f3c9ca701ec11281611b8208c477b82ad1c3f167410f4de582c237046f28e031c3e392679e8e4784723c6270fc1611b8238766e58ef71c3708b478c4de5806204046f24de982c237046f48e139d8e08cc78c4de580b63792708c6491e8937a678c8de7844a05846e082391e7a)) (q (ReplayFast.packedGroup 6 0x32ec0888d8f00de327c03a8d15006a01dc8678cf89b1f13540c8818d01fa0ad421f4d49a1be32ec02783d90222212403a8d15031e06440c6807b01fa00b415a82ad05820af46c78d2f0826360c1158631127121262678191019e013c2164075831e133c0c890e500ea135422090df197601340c881111bad01d603f807b00ea327c02c90df1976212414390e89093333c0828cf921c234bc1258d830afa21246a450e189aa439c03c90e0a1d30134267893b0859439e0c884cf031e43967fb842ca1af0ab403c888921ad438e114808ca1c3020422050df899e437605a843291230a742c18890a1b7140c0d350d98a9608c42d550d789aa434c21f50d589d20ed438250d38102387a868c7c10fe139ce0c681bc90ff21fc09e40ab8baa0e3c1ca8561015639cc35b8358a19f124c32c50cd87b6135426784d90312061c2418cdb094a33b469d8d3f08da432e24989d89a1f154468750c987b610fa863c1730d7a0d62862c18f03220f64024802c9c37140c70d50c382e6062a83fc05120fd235e46b84af119d43063ab8088800f00c400350bf80c2100285ec5d51ce542ee1fb8482a17315e436b85ac9e17063c0c885431e1542d607f844ea16708b4047509d831e064484e47498e9214a2858c683090942ae85580550092321a855cc91008e3422419c4f3077220ca850c1470315427e2f685f90a8d426e1ee83db09493a7e2708e9ea133142c35e817f094d424637e84da82fb0fbc211417782ee05f4016508f87d610b2843c4fb09c61f92840c459090541fe18f9052a0f70f6421650778bee17ac2a350758cfa1a3c2a350698bfa10d2833c4e320ad407680e842ca0c7138c82b8fb30a2509fe2da8409083509ee13f837b04f5418644d8f5b1fe2069c30680d1088d417622c85090806416e80384a50d4205348065057876202f40cd5055874a3d02829c57103ed411e2e486f4a08714240b384a6a08317f4216503d841e0d6a81cc3c9206f3d4438e50338f860a7a80fc59b0439406e230812e8353140c35881a8a03301e410d501184aa07ec15050018c2e3fc6281871e9fdf0be40424feb8fa20c3a18ac3ab03a60dc418a4fe98ada07ca724c1311c913f8629b9056824f049c7dac65b08c906a60ab87211eb206a27d7c0850f7a09e27d4c68506453e8603e821a9f3b15b40f847c98f321f227b9c1fb053d3d961be830e9e8b185c38d4f4389f636827a0c25504f9224e33788929e7b10442214f398e4a3cbe34287129e4b183438f4f1981ce02ca77bc1f90d420d6a775c2151e6917ee3a1882a8bdf17ec2f785469dcb13fc73d4ec78cc6378a761c3af0cde1c0a75ec1e305d60c8275cc5010d46364c6f04e8387763a0a75bc36d07913ad60f183209d63185c38f4ead85d20c92753c7e7112d3a967c487029d471a840a6835a9d43140c6d04e9f87923a6e7bb87049d2f3cac38e4893875e224c38147958fae1e52741c4ef1d053a2e2cb821c9d0f11740974e858f1e2072741c7271c7539ee351871c9cef0ed427485db0e0939be0f183229caf11642524e498cc60c92723c1fb068939062078171095138ee2ff8fb89c3b1f1c1504db18d620b7c6d84e1b8e3a38467ac81a69127224c1884e03913e223c7ce4de789ca199c3814de18cce378a6e8cf950e0537063f388a49b633ccc3904da38d621c726d0c6a50e39365616f80849b273e5438e4a77829a28d6350835890d3159c0f847598eb221a4036806b1b4121a63ac8db100d2368a3acc05d00be018472b465980be16240478e3b0801010623680411f520fa22adc567008e07ca1fdc55b060e1f720b0c0771ec900f601e865907f605846e0803504963b1a155c5890411056634d869505d2428201ec659007a372c77b8759055605640b08dc108764154797475982b200f40b087591b81196601e815902c2370432c875980c21d6232cc03d02b21d6479e857b02c23704434802f006e3c940198e41006237447758f3d0af6202c42b86591d8e15cc79e82ab1e3240547a1831f050e07da434cf3d0af641041558161011e370232cc1611b823cf432c8f2f0af6018401a88688cb300f421d8158800f001c04743fb807a056421d81611b820fec763803502b200f40c98ef700be0aac83186591e5d21a6155906687f7056401e83fb0eb310ec7974477806e399c82243fb82c237041fd8e410066056401e81931dee017c155905488e306ac0c0442988e240421fdc159085205846e0803d03263bdc02f82ab07f6049432c875508ee023a32cc159007a064c6f04477806e00c47928dd1015a3fda214c03d00ee01ec79783fb82b200f40c98ef71cee0aac7e78f18855700f40ac82251c36064e03c8868807b064c01e41858afa1b8c6ec403d9e3205846e08e0300b606147928037085202343aa8f6f0eae3edc1fd8ef7007a39dc1558e00807b060c01e442982c2370470181051e7106160c9818486ef154401a857d00b61d5c3aa8fe51ede00240ef8a3521460b7c1d5829703b702143de827c83270fec70d41859c0605846e08f39020a11dc0c981851e79064e3aa8dff07f63bdc70b84131e5d06163aa8f6f07f63bdc0b08dc11c06016c2be90a31e320fec77b803d066a060c73b403d87f63bdc0b08dc11c06016c72080331e3208b40c280ff01121d5c7db803d0a3216242be8f2f1e7a38440198a76807b) (q (ReplayFast.packedGroup 6 0x15342d18ca700121e8a24bc0ab19360784111853908da32642eb8ca30b261b5c65441e1885212442148c95044602ac64d846d03c232643188ca30b2e164c24b41e18446427401785750156326c23681e1192215ac31cc8511f6e37ea0f0cc8d04464274055846d031e0e1c1ca819107be3fdc02990ab19020c841828b2d04a2045c0f0456b99363aa46484429844602ac64d846d071e0e542ce85990b2a32246548ca3082242746468357066e32643188b3704a2015466b42238156326c1118ca30aee11b402d818f0322326431880090ce2329c2a685ab10a2214c7f28819085232441ec856b190e175c31c802d12aa10ac63d80bd089d175e31885770b56213c7b7801300b2175c64a808100f632248528c7c8ad702ac64d846d0c6215dc2d5884f1ede016c0c78191196e3fdc1208059191a32242eb8ddd192a01fc64144298156326c23686310aee15342d58853103221447db805b0ad61fdc6438c7b085242d467c40098156326c236805b051200246878c868ce332b402d8569194602ac64d8c990c6215dc23687090ce216bc4288fe50012182c3ad86e5195232344058c911bfa1df4640811b02b5202e055853f19360fbc2108c9f010201644268c888eb73a3c386c3eb084519c60558c9b0dc63232214c02f00a210a231cc02f00a6077c1858c808ad7010c7db9044844732b40558c9b044632a402d85d508da15ac2b487090c160a240048c871fca154442890b88ad702ac64d8223195215e402d85d508da063c1ca84d90322329c33086d10a9a193c2d688511fca21dc004842307b215ac01185470c163fdc00c83eb0dfe321c33882f70616052c640442988523202111ccad044602ac64d846d00b618e414a82af056a100c6448c7d206a15f40328ca70412153436e875a80771c3410440098156326c236805b04da0a3c1448c7b190e00ec0044223992a32b4236805b0c720a541578cf5191107c619a820a8157016c111858b03e232540558c8900da11b4684888a892f32a4644858900da063c1c78395031a32341ab8f090f5a202c200848b092e320c03b8180844707c426a843e815707c402d84d5048e435c055844683e3016c26a81f1048e22220f8c1f100f606440c684130446324423684cf01da212c1258c87191a2a6c640842f02b7016c025815a9097324402d846d1bfa056c03a804b190e320454d8c8c83e3322463e806500b613542228d0b052a07c4643846d0826101c2018c911a1a212c3d341f1849607c2686c18f031a081c196818119060cd4646484b8086212a685c58f00b617546734d09852a18e46564d018c52111267cc1910522033a67ac06d1115211e03688468f471e8c3054ce9808615740ee402380463bba673c6370c51212e7db884a911716244454ce18856357a31cc5d50c7218a266acfb10e0901d6026807488db016c2368cd519c2005465d4ce1844a044465b8cd7809a37f20f8c58b0baa19142b08387072a0724088828900a2006c0f8860b20ea0c9266ac22509aa222686b84450157164444482af004601f4055821c999f01440884cb780aa04423d1c709195911b6236805a8f4341bc0ae446d802a1e8c3d0846d199d1e8664687a119351e8e00a822502221e8c1128013111232da3d1c7a3193632241178c8c997733546438c89044e32320adc19102b532de26a90d70889260665d898119351e8e3d18cb699ab3354119822d1a01335668d82291a09333e6a282371a0911b611c846c997732ec69582291a2532ee11882371a0132de6a282311a352606644822b190d1e8e11c822d1a551e8611a8239190d11b664d82331a2507860c8818d055a03f20adc28f019d01d62b6829103e500560c38189002a02740f08419082e056c039807482b7135426c84a5044a0e3c1ca835508da056c19a82270f46124c04b87a08f47135426784d9197634323d0c18f032226744cf802c82b713642678483031e064466b8d2302b6347a236c22519d2089c65d8ce683c3336c676818f09aa133c26c81910832105c2418d3b094a34fc0adc46d092627644eb8097005900564c08047002a01046a28d13044e34aa020c041046a08bc68040419a0a08ac68d4015808a04740238049005e089400a804119da336c0098f7d1a9a15dc0248d3b005e056c3fc8dff0696333c69f40418026011c0418225046a339c66a90ab0a9e1b8c0208493199e342a00ac387072a0c8467a8ce11a8a344c65b811f060a358c2ae8ce1099e136424187a308da005453387a1017a07824c0c225031e0e1c267839509b2064467c8ce11a8a32ec1908d13044e0c1469581cb00e643140168d63090611b44c04cf9844a063c0c88cbb19f208d41158d1b039601cc86290cd005933e60c784d5099e13640c88ce719aa34141178d01039601cc862802d090634241ed909b08da432c6864ccf9efa135470f82ad088932ee0238110993f063c0c8853f0a8200b21bbc601019d04461448fe880b7016c6bf407589aa372c836844680b7135408884411a92105486f8cbb1a92013c1ec8111199e01d468a8c9f006a041402d8d7119f20204697808d06ee104c6c14081831e06440e58081005935c608884909a93133c2164cf9844a044403a8d1509aa08a4697808111121112088c4cf022235242164111a1be32ec08880751a2a363c0378c9f00f234bc1148d7121be) (ReplayFast.packedGroup 6 0x35b2368c6d121ce43ea897c1f9053e4406068815ea1f70ea41e687ef0f0e44bc1d483cd0fda3d6c8a087ef0f0e44c41d483cd0fda226c17483c1101605ac0fc81cb06b21a842cd871d0e3613dc27f860d0366034403c90fb043e2e4c35f9100a1cf439c3685147831a0f040b583591a7e451637e8265073d35361db81ed0d120c8a368c6d107520f343f78787225e1b441d483cd0fde1e1c3f68f5b1a9a44c48a0c503208921fe43f82a09a9b450436883a9079a1fbc3c3912d1a9a0ea41e687ef111e3b1c3f6889b19121e1c1938dd7172605b48a1c24903154506368913f81fe0b426d9c88d113231ec3fa473f875243ba368cfdd0da21cfa42cc16910b11cfe31580a9875202a2368c7db0fde1e1c1d48d4d0fb61fbc44787870da203441db83a905963b1c192838b0a1a057c891877d088a061c14b810302023a2c6d946d18c560ea436880a9879a13a41db826d0fde448c3c3888f0efa378c38280a90aa61cfa368c3a90fb61fbc3c38d4d0da124de286913e8da31f6c3f7888f0fda226c1db82cb0da2171c7639111064a1bcc0e782eb0d421c6c38e860d09ee24dc89fd0e508891b463ed83a90dfe1cb487b8df7035640647318edd0da20a6489146d18fde223c3f6889b0e3e3c7438d84c10c7e0d043818f150da230b289ec5e304aa09e289dc0ff05ad3dd60988f74a27343cc7bc5105876e0e7c19081eb1e4d269634485bd0ded24de4d29105126d44de0f68689064d44061d487db0fda1fbc27487c30f0e223c64a829f03321c0c38283850262198c2ed85d9064e07a488051358b920b42899cdd7172544c66eb8abea25f375c5ac512d9bae2dd2895c1631d0d439607b90e4a253055c2809127878e44967ae81a4a20b1f4c3e181fb06ce4412431c0b51bf11cfe2e9873f10c617a2891c7ef0fda3254890c2dd0109447e1be8299068944765c08d711891412607c9048a237063c1758f7aa23333e488bc3210cc604c488ac4e9076a442c0cc5113853e0df41a440f58876106a077c0f501dd44460f58143064d443e0e88320a21b0364773510b9f2e378a884c7c10f15441e300864aa1ef441c87b8b4aa20f0dcc1b38c2ca20b391c1be829ea2071e1c7bc508187d64202880d0c50a8e09544b750ff8c8e0a4a873c2e90752439a87ecc950fdd43ee3ed8255206740cc3f650f989d23d3a87bc369166943d687881bca1e73e2c1e650f182d624ea877cf5d079943b6193855b090d43ae2ec8546a1d3028c0a6818aa1cf0f343f783b719294396078802ca1c33b1c37950df85d2325286cc253073d3dd67ba832687330e4c1c283990a3d435e0c1832681df03bc01650cd85da1982865c323064a01440f950c5929e254c2a350bf8e0a42e67618898a16b3ddc42950b385d600b2855c9a506ce24da852c3b71ef63e4417685468ea70ecc27487531bad427607d81bc9093133c42484328a3f3e4428f839ea13701346e1508f9f160f3a837cc39029a40ec620506d84a60a4a834c2ed073d413e1ec83db0835411606c81a6a087357c1945035880e1072807c65b0a8d3fd6039821a9fd302d40e882929f6313c48474f6588b6120279dc6631afd3c366f181310cc6121a777c0b50ef93b9e28081a69d871d441e64e9f87820e7a747c2650bb139be174880a9ccb055c724c5010349387e1f58dfb828e121a6f4c7ef0f0e375a6eec6a10de5375e27490569b470ba46c1c16b06b135fe1f584869ae33dfc2748f9720ad358e2a38d3f042e0d5a6afc393052535360988f789a93074413d4d3f8d6e1aec2a34d3b85ba0c92691cd230c9534be3e187ec9a57187c31085468f070ba43c14d238b26187c2a34d1f880612a268ac055019d02ae12180aa912301944484d138afa4362687c3a91d3d343602f90b280b3153402c4d0b88c2410a684c4f520d10616117818499f30edc7374a3b80be37a2021c04314750b9e0e382e68f73071c3dc425f838a097a39fc1c50e7d1ede0e287b6884b0f5421247cd87aa1f323f1c3d50fc533d6281871c99af141c44447f787721fda3bec3b50ef932b62768432855701b41554ca989ca3b0a41dc06b10752cde36b8ee69277143459b42918ada0a42040c3db0101156e02a893a849b09342ad4ca780aa3992651cf5b1136140c38e81a50d4205342534c9b9eca09da64cc8990ea21f6a64ac3b509d21e1c44781991c92378a648c3b9028e1a441924c8d841e3cd2644c4ff1b45321e098819499071adc35d909e99030e941e34c7d89ce415a63dc5031eb6226c0d283390e392cde1e180fb03652a6e786842e92ab151c37d82ed1ef5222e0bf900e911313b428b487f91361c6c19e808490a70d9c1e7484b814e00e443f40b181621c72405c16b07820d523fbc6850e211e8e1d48de68efb13a40cd475b83361d4e3c788990e0919c603c8f3a8aa3154422245d78c121c522d1c753034d15ae30084328aa33e7c03d843e893709541e3837f065e0a7a148c04d052207da213c42709b50fa601b854f0af6023c81087570eaa3edc6ff83e9096242fa24bc0350aa24082214c59b216d088e2788ff483c313c459940ab80e6166c24d40598af21b442d6400980b600243238cac801302ac64d846d044615d42148c9503c20164004904f0156326c02d82230a6a14ac2a8854d190e329c14487a2801302ac64d805b044614d42958575092e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c44d87870f7e45bc1748c9122da450430b919f0e3628d60b583c1146909361d383cd0fde45bc1e687ef0f7e1e1c3f6889b1eb645b48ba91410c2e3ac438d84c109fe1a847a78b7517262afc352816d22d21a1419386f3049a062a121c09521ee44fc121514f81fe453a89fc3a7077213d48ae85fd0e2e1c8c34883cd0fda1fbc44d8787227e0efc17483b9079a1fbc3c387ed113617f427a87170d2245f4646820f02d60d5c8cf86a119e945f61dc82e9079a1fbc3c39175064217f427a87170d1e07cc0268432a27f45c48be9057173a1a9467a914d233d090e87b83a7079a02541dc84f50bfa1c5c348913f233a0ba427a87ef0f7e1e1c3f68f5b077245d48b683212282467c0b5880b0486062a8cfcabf18fa2bfa8cec3b90bfa13d438b869122ba1c8c1d383cd0fde1efc3c387ed11363d6c8ba917122fa45b46448f4f22822afc5c9816d2337028c0c5513fa27e43de87b9191012946662ff87230fed3f7e3068fdea32f066c8bec4e718be1304273871d0d4a307a87bd0f722fa02528cad0e5036546363f791658f0e066287dc183127543de16082cb012a43ec87b82e907721be407f91651a21458605a8194a1ef0b2c87b814702620f3c3f687ef11361e1c1d39161231a1a9438e84c1033146368aa8c1ea2c3317c8aac4e7033143ee04a86f922aa43ec04a83b922aa0ba419081e3064a1a3c33e86f901fe45828b3d095228145568aa809507720b048b35155812a4554165917ca3171a947a25189a23e1c6a8aad18921ee025407f83cf0fde1e1c16c9155074e066c2738d110d22307a8aad0f7079e1fbc3c387ed1136462c5f186a5074e45528c5d0f7079e1fbc3c387ed0fa6226c1dc83a723164634190832705ba1a4472386a522b2317a8c6c5ff050e038a8c5cb4b0d4a45568aa819aa313025407f82d9016a17fc071c4f50865025604a915101c51e0e2e386f681c7038c04a40a98d1643b204ac0a90f0602548c68be4a2e71a2c0a38326a21f31f46304fbd8f0a31f204dc0bd0fda1fbc04287870f7e0b748ba910f04ed02563c180a9141a282407f83b701360254071c0a9074e03fc61783cd0fda226c644914f18d902561db87830152283450480ff012a026e17480e2812b02a45f283a70136025458990ef2281026e1d3918a812b0e9c1e680a9185e3ef45f28783074e283450487ed0fde226c3c3918918ea3ac430b8c8909821c6c636819b0d4205b405a91731a16062c04d809521ca00b479380b2a3130e9c3f787872312066c2738c610d1635fa8c4c2cb22e5357e1db8d5f064145ce6178b4d06ce456c8b99181020236f28b9cc2f169a456c1b38ff59fea3b727dec0a917ca1e0c1d3872f079a1fb43f787f11eb6226c3c387b5228232248c48b1318da05b4300818b01063ef434586e518c2401425484e7099610548b984349f7b0c9c16581d1169a456c1b3823a8f0702a41d380ff18ee1e0c5cf83cd0fda1fbc44d87871dca415c63e8c6d0982318438e84590d4240140de478381fe1cb40548c771ce60e9c3c18be51f7a30bc17487df1ab60dcc0de916316993ef61b486a507961fb444d8ee519ea31b48a58b128f0731dc1d383cd0fda1fbc7ad889b0f0e45047728b1318da142c0b68fbd0d421a943c18c2e9f7b09b438e871b0982183430b819b18ea3ef405a864b087e104c2184d49817a0e941dc87870f7e13d48ba8d48a327171c21051918d0a34428c7c68903d20c9a8c6cb9f04aa02f41d383cd1e9e1fbc27387870f7e31848ba82770d1642aa8c5d0f3231304c40a3819909ce31828c3c40508393cf6313802d20923cf28c2c2690bb1415664090d120a9460e201841ca30337dc80c8edca2ff43cc63e517d8e620ee42eb517b809e033a0f3c1e7064d45e62ed870904f2074419151778c061c5a8bac131028e06640ca84e7017a2e2a8b7c7bf0f0e0ee45cd916f017a13d434881471a9145ce05a819aa2e32dd463e8c1ea2df2e6c63e8c5ca2d32e7463e825522d2317a8b6c3b916b202f463e819517a604c43488d498e2e0c9c2ed8d48a2d345a4042516b8d2235fa8b4c2dd1921459e39885d68c23097430882a2a2cb19f43479160a2c7083c40550fb81fe43ea8b0c1bd031a05ac40583c1073e0d642cd82650046087a8afc3b922bb17f438a515b969a07ec5f2515989ce066a8abc77d0c02218a8aac4c10e39454e35086f0a2a303fc87a514fa29606f2899c5cd0ded44c66b88c2a8da3102c25440a981521b441d4913305d20f341df87ed0fde3d6c44d878721e244c42818a7799ea29dc0d2514d8a1a188c12f5147899610d2899c0a90da203fc0de83a9079a1fbc3c387ed113644b4644914b226544ae40581bca247051c175912aa15707441934fdf81a211123b6c7ef0799097e07d844482d3073c85940e39a9a451c0de40a981fe1b4487a86d1057a1bfc054872f0da203fc0de83a9079a1fbc1db8c95075245340cf83cd0fde223c76391110fe21ed43c38261076e09b414a81cf05d613a4891877d0e0a174c05a80b70bb60a4c12f81d10eda05a485580fb01c505a605a80ef127605a47ef40e39bee04040718065047545361e183cd0fda226c59a8c89168e03ec6b6514b82da24ea054c6d10c560a540545149899210ca87dce730fbd1b46368913b0da203fc1d483cd0fde3dd64478ec70f0e3dd47bc50e7a1ca) (ReplayFast.packedGroup 6 0x1e404a8b8089372f245ac8bd305cb0e9c8bf41df84aa1e143c587870e9e1f0c04287730f821fbc151829f038e042413e82770c36186402f82290aae00d40ef879d1ede428c172849b13861cda887cdd7221d47367bb8de2a397198c03c8095189a442c5c05135a26a192a7b4c6171ed23ac28e4c6170545471e278842ca38b130438f51c38a1a11128dbc50b02fe06ca8cbcd2b0889459e3a788a4a217442c6eb5159a21209da898d13116e90b5607f82d49ef71e3c8db4f23a2ce375a6dac5690ac6192a6d7c0bd173d36966d78da5046a36d276bc4450c42151c84f856f085939be84a90da90cf1324241407d9c2e3c1203cc07d076e175c737807905961cc2338d1c703790c661d39158843302cc313802d04320aea03cc07d0df203fc04a91c506320ba40de818d10163dec03c431980fa02548e28b3b06320254160807d01fe06f4688807d0df206347bd82ed1892305c3428c4b06d616946258c170e621a9479191a31e290c6604a807d238a27044e283b701fe0b642ff81bd1ce60c6488887110c82465c17589368633025403e869118721a3c33e80ff05b246648e281bd1ce6465c1c98319033e305c59d8c4b06d62f240fd89c1138a1a9433891c31db6388476b85ef0d8e166409a861b091605b476788671ca9465e04a807d1382271437c9197028604fc8e3c1832369471607f81bd07820f0c07f82d90bfe0edc0de81af036247148df8710a38b03fc16c91990cfa312c59d8c1706d62f240fd80ff037a06bc0d886a5088a470e74588711db546ae2868f849dd705bc7755197876e0e7c1408320a0171a840a6900aa12f163484b86c49cdf464403ec07d1cde0f0c7ee4429895201cc21451198c1a3fc2737c07d0716465c1db8e6f03c64462737ce6f00fa3f741e081af03623a2c22251a18d46386a7bac3b51ef139be04a8bc900fa465c07f8e6f059631248b78af50782305c7ba91a118953dd673781e300fa0edc1c5832103124692737c095179201f407f82d916763f741e081af0362305c0fd8f750c0201f41c58d4d071a02548d58e6f0b8e14dc29e86f7106a11128d5c07d071635341c68095235546fe3208444a35719e4737c9c1138a39bc69186410bde402620284429a47348c37a4e6f8c7e16cc2f7480388be1ad433c90cc8bdf17bc875473d8f6e1cf2108c4d3036501f67ee818d012a084415e8b3b10060ab416089c1138a0edc3978e6f05d2085c3ef914509a61bec0d98547030e01f48d54e6f857a419415682af0a1a111a4aac50320123fc2401cfdd237e470c7378095182e063410882bd16760b0407f895518960dac3528d5b1e46200c2c982ed0d89255604a8211138227140c6893b0c4a189c0c1913712a9470e1088261238303ec15d51bf842246f6160872ea37730b43518c26a3730ba41aa475b876a13a43ad51b791321c1a6c1c88d1136322203cc07905d2087c2cd8d82a36b43940af41ed9912310203ec3b703d901e603c807ca3671a5419151b1829a439a8d7c403088136fe20191ac9b6f36fc6db51ad8a1210fa0f6c1ed0ac60c8a8d5cd5b1b1a08e465751a98c1a110a8d3c1fb1db9468e2c686c4a32b119426d50ff8a0232240ab9008a12f14bc2e75019a1ca0bac1cf4d998cc61bca108cfdd04224064174816b1b32202a80cc2110ce202541088b3b1792305c07f82d9212e4062873c1310315406604a919703f63dd40c689c1138a0edc87381eb050243fc320893705d604fc0b19018a1ff3b746db82390b8e3bd2873d1050a1a27044e283b721ce0c8409f818302864652873c9c1138a0edc1c982eb21fe02d43be87850f1e226c44c8c891d8e310488890e6a20b3b746db82331d11425e04a821101fe0b641db910503d60a044e089c5212d441604a89c1138a0edc0c48321072618046af8045212f06340c3818902be43941759019825e135c1cf4f7598961cb41b58edc9b330d642cd821f00f2057a338c21b203201f603e815e842303fc0de8f75048e02541658c49179227140f183b7031a1cbc30b867105d208441098321228a04fc3148d99220919c604a872f232e03fc60b8671212e1bd46255097979246846244671a12e19c40af4f759fba39bc165872f012a31245e486172346312c0f1919701fe469412786f51eea1a8444f871aa34b173412851a3812a2f2460b82cb1892465c07f91a1a316227c7bac3b51ee9467e3508720a33b034470d5197812a3132882c3b7073e44140a18f26a2fb01cc2c24ff59fea36f28b8c787032d45be30b91411eb23fc28b6d1450a8e34fc1098356a2d311bc381446b88d63bea8b0c4ff1d61456e35e817f06b13ca635586af0e6e3ca28a7c89d094944fe80f8da9043601f42544dbf9b5a08ac6df50f782624582862c4f11ec535263f787da849b456c617424387521c0a04dc7ed079d025687b83a7012a090c1e687ef0f0e1fb444d824d07721be407f91751a920ba41df83250d0a19f434787310e2a39cc2f8839f04a6026c5ce90c51dca085c5c981731e69352687b83a7012a090c27a83cd0fde1e1c8ba87ed11363d6c12683b90df244fc3428d490e2e0c945ba86030be20e541768c89218a2e4c5998627081a452c2848447233e034486d513fa1ee0e9c1218095079a1fbc3c387ed11360934398883322e2465c64480bd229e2e4a126c4f5074e0f3412687ed0fde)) (q (ReplayFast.packedGroup 6 0xc0c05a8c1f010a10d4129910e869f03fc16c86490c8e0b4403c8f7b1bd20ebc16f834f1c060f2c3f687ef0fa6223c72386a121c21cb2701c1fb075e14348fc82df075e1e143c7889b0fa6462444c8c8906861a84654906e9bd303fc16c864100f23dec5f983a907961fb444d8c891b7e301229bc4e91c063a82009c07900262cac5a68b3516760d8429b8e251bd22c7229bc07900262cac59a8b4d243a2cec1b0853723cd4876009807916562cd416f8b4d075e03fc90e8b3b06c20f1c3f687ef010a1e1c1298f790efa04ec05a8b4105b21804910c435221f0a4c1fb83f503e9004e29b807901fe004c0de8f7b244231341d383c70fde1e1c9128b9f1b5e443c0ca9227826235fa912c0791ef630348ba8f20a44303fc0de80132442488e8a682daa44301e47bd80ff037a004c29b91e71e4245d45f551e781fe06f403c8f21225a45d607d893b1bee061c0c18dbd1c5e04041858dcf050e3a62896cbf307520f1c3f6889b216b452c6448c049c431634366456b80f22d9c6b88c08802714dc03c8f7b002630345f28c2f189a0b7c1d383c70fda1f4c72386a10d4a1bc463b401380f23dec07f801317d6305c1d783c70fde1e1c8968f790efa04ec05a8c1f09e215ac16c401381fe0b4403c8f7b01fe0b641a781fb00f23dec0098edc843b0c2c71040139ef6087410d85910a56004c0fa8e991fea08dc78a4fe980f22fcc1d483c70fde46047fa878702021df21a7c079175e2f2416f83af078e1fb43f780850f0e094c7bc877d0c0204ec05a829317a610d402a834e8eef1ddc13b4f878f121f441864f459e8a30aa64dc787111e3de41848de28f2b055c28083470f2a069229bc6630a6e479c29b866300f23e1c5f58b75185e44b41d781d3017a1e2c3c487c10fa23dec64d4f8780f214dc3318f7b1fd230345cf8c4d05be074c1d5830f878e3e1c1874fe980f23dec3319175075e0b7c7f48b81216a378a8bac07922e93fa60e98fe91bad487603c8b2b163a2c945a68b35234f0b7c12a8feb87661e346eb4fe99fd61e2229bc66300f203fc0de85371fd22cac59d8b4d166a0ebc1b090d69fd301e47bd83c304c206346ad839f0a4a04a6094893a8a6f198c03c80ff05b214dc5958b3b169a2cd41d78361078e0b7c3f687ef010a1e1c3e782530efa0c3c3008fe88a6f01e429b8663234d473605a8430a34f01e47bd91cd00f23dec8ba83af234e46ea8fcc77d1ef202d409d8df9187147361268edca34f469c86b8c168a6f407c10e85910a6e14ac37a8696a377435c5e4517597e643661d490d7a39a0f1a7bdcf7b17d60db460b4f7b86c60d9c5f947119f4a0c42343c6870a8d126e05a84e9076a3dec3be4211a3761a943588c6a8367476c3f64095874a09e203cd1f907721be424d807901fe06f40c683c3012a3e445c089c5017a48748b18c17042206cc38881e721b20bac0778d6d18821cc403c809517020ec405e91f90772322444f87870f7e45d463e8327187207443bd85db04f51c468fc86850e6106ce07f8095093606f490e8079170202f44e283c323f20ee437c818d1f2220cc61c8c7d0f161f04910871303ce1c4486c84c90bb60bac13d80ef03a2435c0d95221812a47e44198c3909361a14625914b243f12c4620521d80f203fc16d821181fe06f48fc83b9093648741748210a43b025403c8b8123f2126c60b921d0c8e485461c8c7d0f0a226c644914b188148768af91f8a4370ee42ab8716a4330c940288322a42f140c0d2521587721a442798716886b13c421a521391363a82908cc691ae22e4a7edc623088908460c683bf02d6202c15682111fb5483e2048420a3f3025462680791702126c8fc8fdca41b159c2b18326a417100c8a752098f0a375a903c55b0861453e284914ea40b1164901c3eb1f9548062b4860aa3ff210438f51fd84ce02ca3a6c74d0c693ff67fe87009c233fc42818e10a3f715b430551f99ae2453462451f78d621c828fad1670e3d424e37e9092a3e718943138546a3e3116427883eb090147be63d8784a3db05ec0ba802ca3d71644379516385d2458a19fc50319ea0cfc0d251e984061c12834c6fb20d1479e58e910b1699479623084daa3c73d448f0c3a50799477e0fc8354a2b70f048ad5159913245643a883cd182d47567a88c88a2b3223444c889b0ea232241e68c40a1970cf414f4a778a063d6c44d8a769daf0c842b883249d3f1a8425641ad835a21ca173c2e70a51187e222861f1dad1e761748e9e8bf709cc3dd4557864615b4865449b8bf60ee424d879d0aae0ec405e825523aa44848ac51dd89ea17f438b50d9a1b245628edc89b19e9476627a8716a3af442413e487fa38a1c12338c7c310fd079e0a181e68bf7025433842038bb637e2100c203040217ea8eac3b10f0a1ef40ca90aba15609da8acc3b106460c940e8813122b1462644d87d3231202128e9c25504ed47468b081e1172545668ac8194a15704c485551cf8866472e216917f809e3f8a338c49b00f231345e48b810766375c05e82550f0a1e2c3e0827703a20c9c0a1813f22420c8c1c089c1138a03fc338449ba396126c2ab80bd07621a4434283b9012a2f2461c8c7d0f161f047a085db0e621c523cec0951791126e8e5869100f2126c2ab80bd07621a3c33e869105ee02544e289c1187231f40ef80d101b22bd428691968aaf) (q (ReplayFast.packedGroup 6 0x254e05e89528fab1f543eb8fef1142094c8808720a2770abc22251358d061bc282ac0ff20aa06f2880c60d0575415687881da9fd71a8c8ce4c6b83c231aa32ac6550d89076e0ed8fdc92df180c340870e92a746ec8f345e78b1e151a0edc34503b625bc5c0807916ce0eb41e6807916ce253c4a986f901fe1fbc3c38d0b09ea2e2c2fe85e69a47172c38645e7831a179a4b7c1db16b22e040c683450df22e6c03c8b67075a0f343f687ef11361e1c8e88d0b171525ae1e687ed0fde226c3c38eb10982066a42ec4f50ee717f4219477189ea17f48e741df8bb644d20edd13b068a076c5928bc900f22ebc0ef836f06c22f8c5de85c912de25ac39186f70dea1a0433a86bb20ee348a0efc079175e02f41d88c810fda1fbc3f887d30f0e3fbc3b9819506fa04c40ef8bbd233605340b683470d622f6a0efc3c11fd5076e89d834503b601e45f98255017a0ec407f877103be2fac1b48c0b0e4621743c2878b0f8602143e0832f04fa0a842ed860d2269077e03c8bf3017a0ec41e0816b20aa44040ef5055876201e427a885d181617f41e68f5123012176391807918fa13d45fe85fd0f971a0c387477180f226244c680bd031a1be407f8c8120aa1fbc2ed878709ea31f45fe85e78a1a10cc21684db07ee0fd422d8fe3232d076e0ed825506ff3fbc0f6c7ef23c1076e12a913b0c5606341a286ff03da076c60b41ed9fde227c1d886f905be0dfc3a78c7d187207840f641db84aa3fbc3e28771017a0ec419683c102d6057c06882a3053e042430d861903f2017c851880b0f4e0b7442e87cb03b61f0413b81d70bcd47e6022818a9fdf02f47f751e7817a0ec417d8194a37b226c75847778f0a1e1c44d87ef079a312430b91610ce202146208c1705ba456a17dc30505f61dda8ddc3ab23753fbe1d887870f7e1eec0ca8ebb85fe09da1a2c3451fb936be7ae8e64855701b475d82aa8ad7198c7b143459fde15ac6d78b9f068a31341d88079181a46f461782df06c232043f6808504aa0b145f251bd989a0ec41e683c107621fbc3f887870ee606540988feb82d6062c041910102110d162b58b9f18ea31348f087ed0fde226c3c3905709823ac45f290f1068a30ba2b5cfef1fd615aa897c255053e1eec0fc82dd10154476285817f20753fae1da80791fd62fcc5b390f31bad3fae88e8feb225e469e5ba8361170144be1da8dd70f0e1fbc1e6914d182e469c5e44feba23a46f43f783b5079e44bc7f5914d17913fae1da8255078e3fac16f8c1699370ed464d511da23a46f61da84e90f0e223c6eb877d1a161c145c58203816a080a898c2ef191944763f782c5223944be1e68b80a23b0ed41e68b811792375c3c287c302d60f0412a8feb05ba44bc405456b8ad6479c8de911d226205340b682df06c23cc490851e782d646f607f893b05ad36c630b84ff1b6146ee3c2878b010a1f048ba518181fe3b9460284332396222a8bac37d05f209da142c0bb02660a12798c6b11e6232223a3c133026e1d1a8acc60d233d3fbe07f81bd00262d342748b1d20ae1e1c3f7878b0f821e1405e807916560eb459d90f1164a09541e38fef04ed0136026856703e944fe17886771c9544b605a8d6aa21f3d6c86d510386b612243508c6d09fe1c82870cf8d1f2a3b92837c5db08653e0635e81730912434c2544e038c5e1c126f4c5db08610e1e33186f0851b142481d41018c0237e2009c07900260e0c1c083a1070e0e240808b2b166a2cec1de836120be0a341e387ef0f0e342c6fc8b40850b199433682008203004c1d0807901fe04040de8f7b050a30bc62683c70fda226c1a2cc89229631b2142c01300f20ef47bd810107420d145f58c1705820a141e787ef0f0e223c7bc8de306161cbc74c43458026040407f81bd00f23dec1de82c1068a1cbc03c83bd050a03fc0de83a11d3237a47bc830b1bc6452c8ac4de98f1e22648ba8de2868b01e4896434386860d140a686a10d623104285900520761bc437a86570ac61a72449c45909e23de47c08de28203004c1c4838707420e041c180791ef60ef40808c0d189a0f1c3f7878720be0a346858df918c10936286903a8203004c03c83bd1ef603fc0de8389070e0e841c0838302020b6482f828d0c9237a41268c17078e1fbc3c38d0b08620fac60f424d80f23dec16f88930e5a093470183c70fda1fbc3e9888f1c8e1a848704de980f237a45f54ff58ba61cf2126cbc917a646ec1e386630fda1fbc44d878719123de45ed84f102623d8a080c01300f20ef47bd83a1050a09340808c17078e1fbc3c3888f1fd33de474c8ea18616378a080c01307420e0403c83bd049a0a141c483870706417c7bd8dcf1d3204040fd8ea0820346040808ff49d432f248dd83c70616440c3f7424d80f23dec5f58baf03f63fa2009c07900262cac5a68b35075e0b7c2748b3b06c20f1c44987ed0fde2d040428787111e094c6eb877d0e0a2c7405a824c9a170eb4273813b033109362ed9220802703fc0de824d002646f4911489389d204ec449434f8cd2442a126c01300f203fc0de8f7b031a0d3c6068c2f049a313416f83a707961fb444d87d3068a1a8416c86490c821cb4644808518da094c28684451a1644fc0d786f30a4a34741cf434f80f23dec07f81bd00260b641688647069e2fac60b83af07961fb43f78787111e3de43be8ca91bc6) (ReplayFast.packedGroup 6 0x2cac1d682c1079a1fbc3c38d0b0bae344400e8b40912703fc0de8c6b169a05fc03c8b2b06862d041d68b3b228643c459a836119120f1c5a387ef0f0e223c44943d38d4a06ca1bfc37f17e60f4c5f5437f9fa20f4c1bf4fd198960d9460b4f4585e20d5a6f0c4c9088934be1a18c3899d3118c3304c6b82fe0af40ed4c2d88c604ba4b5d1430e3d206e2e6870c8fa30e8c85a430f874e0f32142c4ff23ed05fe7ee81db00f206340bf8b2b12662cec1d387d1061e206c142430f83b60eec1d38b2500f22cac4b58b3506c20f1c3f687ef0f0e342c2eb8723061d25ae1d3893300f22cac0ed881b87820f343f787871a163eb45a047d196760e9c03c8b2b169a13a41a187db16821fbc3bbc787111e1df410187048d5f02d4837428587761be41d18285177a2f8c1b086a5078e1fb43f7889b0f0e1c7468584f70bae34445e9901d0e610a161d186f9079a13d43f687ef0f0e226c1d18d0b050a0dbc77283450d5e307a1a2c2df06891abe5998c26850b30b462f8c8918d505fe0bf82850d5e1cc23a4c40308410a160ed91c505090d1e37c84f308b241e4252428582fe01e41428baf17c62f245f28313874e3e347bb90b4850b0a1403c83a7079a1fb43f7889b0f0e223c1898c0d1816378c7bc8ee51bc2198c0988c05218a2ff2189c285074e0f343f78787111e076c68582cb0626317c7c68c6086270a141d383cd0fde0d1c3f6889b111e06346ad8312868f0dbc64d8c7686270c4c7c681e1068d0c4e639916118d50a1603c8bf3189631341d68f8d0686223444b8c3911361d3c7728f79188204c422c84f1090a120c7e8900482ff076c03c817f050a2ebc5de8bc9074e0d841e587ed0fde226c3c3888f1912342c5ed8bd309e20c4c5f2856b8d063442189cf791bc604c42b5428582fe076c14283130e921c8c03c83a70eee30244b587898c1213d486e4777874e0f343f787870fda342c187c3a707761824688877b0cc6307c62e830f05be25ac0e88085016a41b23a4c72f0d5f0b2c0ed431383b64714189430f85be0d8418744c58f0e342a189c28502fe076c165831289730d84617431380f20e9c1e687ed0fde226c4478313181a30246f186170cc6454c38d4313874e0f343f7888f0f9e1e1c3f68d0b11360e9c367831305be0d846449189010a1a840e2825b09721bd43788829049e091c3318dbd1dba378c188805f14161d1a189cc2f1e8a378c3508386850b05fc0ed807917e6305c1428d2f0e46312430b83bb05be0eb44e189bf04da1824688877b0cc630e468584e702761e143c4877711361f4440d825d1d621c6c18984c50d5e1aac239855d0e9233a2697c2cb0e5d0d0e6858f9719510a168e282cb00f2305c6248617050a3224758871b188213dc350816d200a1bd4378903b08be170c34e4285989a01e45f982df075a270c4df889f11421e1c44787bb19361f5c3be8f791bc6096c12e8285068509167c58d0a82ff0f0412286f9031a076c1dd8f9100f205fc5d78bc9074e0f343f787871a163eb45e9417f848a0f040ed8079239e1c8c8b6919d0a1646dc0bf86bd0912034481d81f923aa30241d38617079a34bc15251d587460f343f687ef0f861e1c15286171a1631728cec079233a302460283a71ea645828cec3a3079a1fb43f7889b0f0e342c8ce91d1803a34428cecc5d22c231528b6c3c10df206341dd8f9100f22fcc4e283ad0c1234443bd86630cea1a0461c916d1a1604ec16e839305de1e243e8831303a2467414951cf83b609148e2c3bb0bad469e0b5815ea2870ed444f88a70feb326c3fa48318d7a1bd2154cc9b0fdd09160ed82cb0e5e01e40b5824517ca2ebc5e483ad079a1fbc3c3888f1936450a122c16b03b60b2c1e08079048a30345f98c090fb6185c3f6815f11361f0c0689161054a30140fc8488848b076c165872f048a469c1e083ad05523134418892a8553185c0b583c11936227c38d86a102be0d6c07b82a90de9469e63a8c49092f326c6a4424582d6076c165872f07820cb436791a70c2e3c740af80f708763c1474e8edd055209041228f151d32125c6de51a798ea31241d687db0fde1e1c44791439ef2378c098830b22863a62388c13b0e213eb60c686f90a1a13d426d8f851a22182422e8475233a3eb280ec60109e240728cec0cd018e47b48da51978a5618a28c0c2ef06b1440e4468785075a3de41818de290631f0c44d8c75068e185c8db817f01a2440c0fc82a4868f31d48b08c6c868b1a948c441db868e076c1a288311fb942d61b783ca90632e0403c8b6721e22dd48d38830a0ab17f4387483180f22d9c1d686f9078e1fb43f787d30f0e342c5c5818d127607840a68b930d6220c21a3c0ff068e06f21e9c36106d2302a155c3d305550dfe1b78c2c868f0d1c1d89055079a1fb444d81db00f20dfc85a8bea86ff41541a381db0786143449d80fb229605341d881db079a1fbc3c39057098644ec1bf4347a0aa01e45f981db078606341a286f909ea143449d80fb029a136c8a5845322760d1a880cf5b1136436c7f880d122013fbe139808492df116c366495389ea25ba3ead1d507990dfe1d881db068e0dfc12982bb0c1a0f343f687ef11361e1c8e29056868f02f41d88295137e270c60b8c4105be1ac427f87d5068e0d244a9825304ae0aec3068721113e22843c3874b032a126409981370555)))) (q (q (ReplayFast.packedGroup 6 0x30432680a50a8e461407e404d80c20132028c1831c5d01360c190891c5d00363748efb0dce3c8403e8dbd211620043ae80371e1e0034731805d011e022c1128105020e37dc6e78dcb1dba08a474c8043850e426a006c6e91e1e3bec3738f2100fa36f484588010eba00dc2e0858d0d421b3c0a6841d0b8e17341fc83db06a63b7402f800d1e3a10ec6fb81050115003602f8efb1e42422c400875d0ffa21ec7ea87790ff23dbc01b855908d63564306858300863a640e4804d05ee19cc293864d0ca2151c0068e2f199e014418d83170bb207cc1c69144801b1dac09e84bf09c6003427c87e3103e1262026c869009a0a242184043806e08a40218209011a09b414a82d480fb1ba4373846b1df63c84367824f0ab23e9c20b8f050926398c1a98edd00fa0f8c402407d882e01f27d3c4bb0ab23e9a1f1cfb707c53b862c48ee0a50b04c4941c3a9227140de27f90370fb511ae2358f20a3ab475460452818a0a395a93fc4d10a2d49f60c48486816313ec058527b89e2120293cc11b086149de2758f62a0870edc0f19042a4eb3dd484a81a49c270ba47094e9b8752178c74d91e0a4e71a1492452718bfa49be39187caa4db16dc20d526b87460dbc42052698be21762346c6030d1a1c5a799c2551e663ac2933c3ad033145ae0a3916a87d301841f45019874e40627e0c6e51f8133a607991fc85e70bcc67451858c4a4612830c50320c133562708cd4a4bb0e9c92e52658762066a03dc64100f521f60b9887ca2e3227c09891708153051c054407b80f6045c03d92638c8e378492f501987624062930c131032d497e08d8432a4bb10e40cd5229a452436a6dcc13f1b71496e5db90ff178d496628484a4888f134422352578b3a151a03dc07b063949565ec9253895e2f7a928cc3f095e311a927cb0d095e2c12926caf321d712bc57845ef839e0e4c17690ea84d709ac2ec42658a8e09942f751a789f6469a03dc07b0a1a46fa925c3b1033149261dc8716816302c42895247874e0ade1e682b70fdd48fe27d871ca34f0e9c66f51958782469a745ce8b043e0f040bd815ea15f13ec66f407b8c8201ea84ec4d3087d40661da8b869b570bb46d5479d831a1e727abc5ff2429042e271810a9b7311846dc425182e646e203dc07b0b9609442104e978d4a1ac462243499d2e0d22725c1a71eba4782128c07b058a172c1ed850f1c9636a412881c9037a49049214e4b837a0ba4921880b039649024ebc9d7096612d457e49d7960612bc585407b80f6143c857843e86530ca425984b513ad0ca64f384af13f505a61dc90750e2d01ee7ab82c121a60edc80c83290e46138c324807b07b6143c21181bd01e2490c0b4813f24823fdc19182330cc6392a80cd19506513d5e287909d05a10ca63248647080a01ec1ed850f037a1cb47ab818d035e03ec07883b91f220b449209019247e0e7c0b4826520ea0ca291fc3b91f22108c1dc804f247e0a4c1329074a48b13d42164f4d85d63d328cac5c702f93d361cb82ed23293a060e481cb04a1399673289ba9c9724f485c89269b8b03240164db985d637126d5c67f1c9536961938325076e07ca11ccf4d079908ce11982391b5608ac11b8da4847308cc11c822f1b4936ae6d382311cf108ce6d58db9044e08cc6d24db99da608a46dc4dab9d223a041168daaa48706ac0c552418286490280cc18d076e3e4414081eb2031490609f90e4883f028c20f46958ade1a5291fc3b7009e014c821523d874e066a912d225188a12d461b523b827e050c824523985d604fc097523782da1292859c3a507522572121c4e104850e7e7c890b3073d48d67bb83cea36707240e791b2a46701dc037818aa4632c6425a8b04a1730ea485c8242a367151429991b2a45f1e8c1d48f88a45b13f47b04aab95560d9c564522b834e48a67ad809aa44b12cc2578c3c8d0f0e941d48a508cef19dc3435221819637e290ec44509b6116c8f951bd9f164782420c8411dc93d068de8f408f9713cc3e54ef78a063d6c44d87c3034a1c84150814d1ded48467328c048e9b1d3445151098ab63e7434fc69f08613de689e91091ef146f68de87bc9f0f04ec7c38d0aa3ef19ac38851978c2e140c16f90b504aa227c3c99196a3cf3e5438251978f8a1c848cb82a0a01f0b7c85a4f9b82de08541ad4f7b8ac23e6a5fec5710d2d076e5fe81db18192ff63348bfc804700840118546966b3dec59a8b2b06c22cea25cc4b91819007e012801f01f93e167c2900f09b53cae1b683711895008e011802901f9391e35882851e56391a8e7c4f3090144c60b291309d4f210464444559952115475351bb8d16384a17dc1571e6105fe8dd82fb0339004e07f81bd002647148e7401382fe004c87880ff02fe0b628efc6630e2147565a481d3173510d67ce869f194e10d25fec66717f9473e0bf80ff05b505fe112817ea36f1fb48f0519d8a12328a8cbc341034946261d183a516cd45b61c99100a2a70e8c1e650c58d6a117c2514e398b3238e285ac25507561eea383c3af0e0d402e1df820f0a0632348058356a0db1efc3dd830104f140767cd85d5232d3f461dd839e9d43326c3c94c6b9d423de25a3c56f0d351c461d6871082b315bc0ac47118e22342a010c027004203f2449c37d05ba477c14f45d782d60d6a0edc66b18c105fe635817f11262cec0ed83bb00f2) (q (ReplayFast.packedGroup 6 0x16637e86fb03920f6c02c8d470ace179a02ccd1d039200cc1248c8f00be01646ab858707b6089402e85951a9e07dc75480898c5618b41168d4a80bb161c1248c8f006e089437e86fb0392151c0f4863903e101661ed82250dfa1bec1ce84d3099a12842cc8e390d9a1b0c2a485c3065a1b3c1058d46806709241128391072e0d54125805d191e34746a38cef00be15f402c8d57006634f4044854f0df63aa42d6862b0d9e08b443880d51a9507de02f808990ae0d7481740338492323c1258d4700be1bf41ce84d3099a07241ec85731c72350482684d303920f6426686fd073a15cc71c8d410492323c1258d470afa089437d86f9211a354c01981e305122ff46a586cf20a100ce26981c907b2133437e839d0ae638e46a0907f19ba00cc8674059849201746478d1d00be33bc1258d47044a40b43d68f6f06ba213c04480591aa641fc8448cdc8113092c02e8d471a3a0894677902d1ede213c2be82890112409c6a541f18df61be42a785ad00b21b3c5fe8d528113092c02e8d471a3a0894677902d0f4e3edc1248c8f05120a1c6a58cb30112152c68e8cef205a3dbc42786a10afa0c6c2d583e301ab18b46a740898062152c700405d849608940f880d500ba34b402f90a90f5a0d74044902f1ac90226112824b1a5a42a43d6835d0112329c17b86db0fb102261258d2d00be08941438cb9006202240838d7c80bb07c406a822503ee017411683751a62152c316846a86eb017411686d90af20354112805f21521eb47b7835d109e12fc3ec82f706ea40bc6b34375845a08946538287000e32f202ec6d901aa089431582cb0b5e1b64427885510ae3dbc7fc835d215233ac02e833906ea40bc17b8ca71a4107de0f880d5044a07dc1fe8d330c8234e21fec3fd094f017c42641f787fa08b4235854b03ee34c2235c5790db216a4235847780be1d9a235c85706ba213c0438ceb0672125481843fd8db215e4315822d03ee34c46758d330a9618cc02e85ad109e215c6ff835d107640bc1f18d24845b1bf437c822c83ef017c7848f6f109e1eb41ae86d90af21f6417b8767011e001c8288549005e07dc144828719790f8e2ca824f1ac103561258249044a32746458c850db203541f18247194a165441e8c9687c708948168f6f109e1eac41683370db215f42d4851b0955091e37e86f90c5618b4650822d851247ea06ac2250492093c06a8c9283e3092c1cb839106aa092411286fb045a07c464e8c8b190a32ac2be80d30b323dbc12786c5109e324c3678dd883e30f6c37e839d09a613340e481f119d634dc02e85991c72093c2b88d2108ee34d20f8c05f03e215d42cc83fd1b1507c602f83db0dfa1bec0e4824f0a8e15242b883e303e2091c36641f199fa366c36f81f0848f15f402f86fb09a6135c25386c50d9e07c42d68cf119f6091c42843e39aca11dc6c442479f6e422a116c24b072e0e441aa8249044a0f8c12787590df608b41238c9d191632ac64983350d8a153c367820a848f08b4293846a845b1bec67b8cfd19e633c412386cd0d8a122c3678401209608b2293c3350a4e02440698d6e8a4f1bec3d587ad06560d74818808f091600dc3668d6888d71bec6968d251a6e3484362854f006e1b3c81043e384921d6412582250aea0f8c6968c8b19d63494293846b0ea9149e003808f196200cc1438cd920fe34d480a884f08d737fc1a543e38aea09243ac824b044a0f8c2c98d8b19560ff667e80d30f5a3dbc1ae884f000e023c80a8cbf0066366c143907f19c90f8e2ba82490eb2092c1cb839106aa08942cf83fd066a33dc679846b0d8e41341f1446b89a6135c25243fd89a6135c25282250aea428c7b7884f04961b1c1fe846a897f152c31685a888d715d41128d6f202a35ec3728d7687fb1b1c112857521463dbc427824b1f9e0f8e67b901519fe1b9467d4353933e1a8c4d6431b9a3a33bc6a0883d1aad0c5e6ad86d91b390b5636b86e31aad0a2e2cc84a10d99093e37e86fb03920f642b98546848f15ec2be8d24845b153c7fd42098afa16b201dc57d007507d630b874083bb13f466f408b8766178c66a407d877213bc79c40538fde01463c3888f0e8a378a026c369078d010e3398877104500d6029804903150036882822d044e36b2002c923124e0d8449040038dd2003400184191b79000e37480431cc601740018dcf0062001404581071e1d001637480431cc60134782849300ba0a2a001c6e90086398c0268f0509260174006803500fa37dc81f88071012203480b832b0eba022c0498003000a0894070815d00a20a54196901f1db901f601a86e9001a010c731804d1e0a124c02e85cd00a2372c76e40519dc220343ae81f501fa3a6201ac6e9001a3c3c02780431cc6013478284930dce3c8407f81051bee372c76e842b1dc23c6c40285531fca173407e8fe31d3209b401a822903b90136209800c80870034374804308263c12021c6e70dd23c84021846f00a1010e374804d1dba010c8148874809b091c1a94043801a1b9c3748f210b82163436787a90086203470b404380c21d940268df71e1e041403e8dcf03ea3a64125804283eb00d487140fd850e156a03ec10500620ff4053822504523a64729855a809b01dc3b283d90356013411282291d32045c0e4855b00aa32dc787826d050e07d478d8dcf05ee154c08380310ce6) (ReplayFast.packedGroup 6 0x3e543d143758a0a12921aec19713a50cde435876f01c10c6e0cb8a0c862f13bc282851685ab1a0c1ec83dd239d0aae1ed83dd054d0a762e3841a8517141c86441f183e23dd2143c2e9076e3ad20f2c1c5038e1eea0cbc1f7032e07944ef8343048f08b4123424f8cc64452104c3db07b2173420f41f784120f6427484fb03ee144a125c0a30b9d079627681e484130f641ed8209083a02840f284ed048e0d0c0cb89de848f237403c898c841313ec10441f783ee20e2104c3d907b6106c20e8209048e171c0cb8249849609244fb424b895e278c124c4490142235a123c2090482065c1054241895e12d44fe420b93b212cc4f4420987b2082c12082090f0e223c7868f7484830f641ed841b0a860f7411688cf0892278c2e390071b7e49640b98870845b0f641ed80a10839082e10483b500a1082644f820787ba401c8ac8dbe83ef1e1c447877d21aa02d46f441f19f2e43520f2c3d920f610bc2ed81a1816a1d6a0cbc3d907ba13c424091c7085e198c2ed849a830b11644338e56824b1a4470941078766178c270870481fb1b7c1fd40d5876a023e7c490d4800f023c00340af8b8e413a03ac6d318b1001e00384cd085e01d4216409383860aaa047c007099a32dc044c0fd0865003e43a88790e6e1d8c00780c080bb1d1c29440598dfa1bec1ed9256800f090400340338df6166c361402f8f1e065a003c03300b2001c02e824b1a5a00bc36780891b16023c02a80d5015e024c67140d5844a362c85487ad06ba0a1c65c80311a19023e0448d65006e08946c590a90f5a0d7402f808e815f41fc3794093908a1f646c482f720a502260498d65049e164c6c384d30112072426686fd073a0f6471c8d6f0d7234fc02f8225015e211c6668077024a11c2057c0af19c5024e01b80d51a1a1d5c7db81071b0a15540494107851241fc0d08ce281ab36242ac8093806e017c11283e68113017c11286fb0a5615c42b98d65006e024c6b785890112428c19686cd09161962049cd6500be089437e86fb09421b3419680892146081c2c182951b0e18a43209132811300dc809402f8496017400380590066089437e86fb039200bc1278d6507a202241ed85470a9215b42b881e51b0a362404984a10d85024e69681c307221be41cb83571b16161c19b90a90daa193c3d28c3516f2177c29440898496001c0178d2d044a35bc04986fb0d861b14245832d011100be02e8007049634b411280930b32164c6b78d87005e1b1c1968e9c805f122c32c8847005e00c46668cb9050e38f2049c007049634b402e80590066134c1c8839706ae362c19b8093058a0b3c6c686411afa361c36d8bc114fa0a740838ccd197206ac2a840938df21cac6c640899cfe3b8202ec0070492092c64e400780b200cc1248225000e01746458c930afa153c0448c97012600040328c7f01aa32ac36c86390b52091c21d8ca481ab089437d84a10b321b0c3678fa2812709240448c970afa089437d8185109e3dbc78490a319560cb41454089830a01b4826405d800e089406a805d00c211342bd8089012616ba044c0612099017606a800700b200cc11281c90112348402f805d21523dbc427857d109a024e828862b045a359a02ecd5d0df635a402e84a10b321524366832d0415022606a82250a9e02247db88510b5e0824315822d1a6218cc6944089844a016406a80930a9e02241ae8857041207c2044c22500b20354049808903e3422c69a40938a9e00dc11280930af237242d640938ae2153c37e86fb073a134c26681c903e20f6c2a38e390aea16b442b835d012507c62a780371a4a082442b835d1a1903563718058812734dc044c05f205d017637e839d09a613346b48d5d007b0f6c71c403b9cce429a003c00707f216841248420800f093c2ba857307b2092402c82250dfa0e742698391099a0e5c0e480071916325c0e18e390b2a0d5c6558ca50db20cdc1238caf007608b44d48ca10a96174425f885110861aa42068c288077093c2ba8249044a0b2c3238ca719420bdc25f851d10a9001e003803b1ae608b43238d7a8077001c02c805d0ae60f6437e839d09a613340e48e3900760a241168ca70c8e0bdc18b8d390fb2367201dcd31094e00f2003c22500b2017401981f1049e1654269857303920f6426686fd073a38e403f854b0aea00ec36c80890b5234cc42788570ba221941ae8007012632c407f8d29020a33040d587191f3d00ee2a5824f0aea34dc6cb805f05aa414401d8857053a0d7466980070126035465f41f18a96089402c805d049e15d469280891af2164c6ba8d13109e215c7b7835d1476331c0038093196a035607f8287015a3452044c6d9205642a202ec24f0c5608b402e8d251ae6017c2a5862d1aea164c3b38d7880bb093c2b983d90dfa0e7426984cd039238e42ca805d1b2e18b401e405d849e165402e8d911a66152c23b405d8c5a18c46c04059806609241128c8f1a3a016469e824f00ba35042c785951a8e353c044824f0b2a353c2c78d4700fe01541ec81c901aa213c42b8f6f06ba28ec6628a3319ba049401680ad000e32ca06ac24f0b1e03546a3405d80ba092c6a3405d80b234f41278249191e347402f822500ba413406acd131a9608b43238d5a80bb15d4315822d1a9618b46a785931aae1b5c826905080b301646a0824b1a8e0924647822507d1))) (q (ReplayFast.packedGroup 6 0x73c0e489038642051c8d948f98d4a26ba47ac1cf0392445c19148dd8e3e18bc28948d791ae284c4c9866b13d9235e46b897f0cce263a46bc6690cde279a427c507109d21de1b083ce90b321644168877139e06dc48b83a3119f0f34442c6a70fd9220e0db88b090ef215443b46598f0e223c32c4869911e1e1c1d7886890ef06dc47d88758d4e19da435c3af0fb61fbc3c3888f10d3326c7f448678e522222432c72919ad2166416899312f221561d3885189d243cc3be80b5195a176c3b5484f8e52145a426c019004e4714067477389de1dca425c0a32349211e1b1836d132d21167328996907b342c4da448982e6122241dc6831ec520b63928cd69047245c1e189748fbb0c143ee8dee903f1cc47dc48078dd2173a400c38106a91ff61df82ba8ff31a446e947df841e33223eccaa10d4a29e23d6c509235d1eae877904484d309a493447a9a29e110c0a6860d12a9158e2b18fbe8f4f3db47724707a0da1c1a3cac4fd20891dbe05e91d720cd1dae1d490be88eb13d434686f9031a14347f9845b088a11043b586d908ea1c5a3b5c44508821b648e3461d8806496219bc3370c391d9e1d3918d079d1d967ad8f468ec713bc32e475d802623623accd8f09211cee04e809700591c6644e90068897112c72f8884803702b4025801a8dbf423c82b43dd8b263ee42ea83dc8db317542ca83da821304247a5819a8daf10c4653800a8dab3dd4425877c8d4f140c32646778f0a223432cc77d21aa194605a85db195919367ad889b21b61c7c068860d1f910e261cb86f90712001c190869c82c305940b780288037006c0b04265803609920b4c01b02d117be00d85ee8c73006c920462d803648ea1cfc01b073d187e00d921c8bcf006c33b45c3803647b22d7c01b10b116ae00d91f28b53006c30f4219803608622cfc01b126d161e00d8d2a8b0b006c8da4583803641222bcc01b21c915ce00d8f3c81df006c07745718036429228fc01b0a3d0e6600d83988adb006c6414559803642f22a3c01b1ac5150e00d8d3e82ef006c0bb453f80363f3229cc01b20ed14c600d909e8a3b006c83a449b80363c9a238c01b1a4d0f7600d873a87b7006c2a3402d803600b21ecc6451e6d003e007867286bb012c71e421b8b0a0d6410d435389f6223444b889b0fd61c7c318851285ab198c85c428b89ca42e2125c0451fc5091e003824b048e341a125c007046a08bc6814247846a08ac68e422d9c620f22104c4e924b9081e37d91a2832f0e9c2718238830b112466f411587260e1419040af83a609ea014c01b018a3712011c42b168e1c5a00dc19700520614057853f0a7214c41ed85431b7e110c21f909d01a21354103822d0046006c86d8e1b1eb6045435187ed041225641e687df0746264200dc207032e006c123818509662452103c3db015e081c22180d11b7e0d4c0cb8029030a24244fe892f06e648a2124c373079d081e12581978036091c01480af07b60f640cb878509c60e9c0cd80b51105065e00d82470052065c27183db113648fc3508f5b040e3d1c0a684a9030a13ec14582d5049220e43c38f49026214740c5428b892a2802103c89b0516006c10382468517006c1238185032e246c16a890309be00a427d8249121220e4644878711f23d246858131089a23d2105c3a31d6d08268f08028830b0a2c0c2819706ba11c45004185841600a40cb84b306ba126c0c28209132a0f7449f435d8416063437c84f32355082e01481b7048e138c23884fb0416092441f8751061d00a6116835d0df2006c0de818d005246aa2a7c44909c607d228dc4fb1d61090622481f4846f36dc11482371de9082e120820a883f0ec4799435387b60f642e5841e822b153c1a986b113f9019e08a8066815f02bc145c01b048d02be28d83d9051615648e381970a3627bc25a80af0935159e8f38ff08ab3146c31b904e8aab032c3c8454f8d4a0d4a293c3b91e5d092e1ed83d90495146e29f85390c52146c1ed801b07b2107428ec0a10379146e1ed850d01f6110225fc42f086213d4305424b883a14e429883db07b2092c20d44ab86c20e8c89444a789c6129a1eec3dd06da0f3c3f787871e9204c490144a7874e0772250c369079d126e0cb8a14890718a422144778782368a238c3db07ba0f9a235c3bb1c750a2e27a828a848f27141d383cd138a0e9c12383d90fde1e1c0cc819509ba02d4217444d85d20ff634283fb87720c921bbc73100250c6e16f83650d4e1e52123c31b02620ddc4ef813b048d0fe61d48ea487d30ebc7c48ca887cf142c91b437787b20f7415cc4f3090509261ed83d90a26092420e429d86ce0f1a124c3db07b20a741244207913613ec103418593a606144f784b5142a12bc50084fb07b621f44d88209127e0d9c1d383c70fda226c103418587b2061450a82ab8d1637ea0c2c3db07b212cc5008147030a05b40b9814d123626c41d38f471eba01320fbc89f0353223c86a4029803627140fb84f513a5006e0dd81a900360f6401484ed085a0ddc217428b87b241020d4c5070352145c27783db08820344145853f0a7218a407d81971236274c28183a71ec106a61ed83d9083a413c29c853103521c9412541a98516141c1ed84410a7214fc31482b901f6183406883d9083a413c298824b0dd2061c155835b032e246c50081a913610f8e83087ec87a3) (q (ReplayFast.packedGroup 6 0x6f440588c3079e0b7c71846df87860f0416888bb11861b7c0fd89fd0e4621324fec8c30a76072c2a288e306e61b143528eda930306c447188c5116a1be429d85330396072416d82d90b9e0eec4c08f91079e0f0c1df87ed1162484c46149fb8786263a4fbc859037927be03180a71f2527a6177901a90f3217c43c49e78d6e0bc41ac44d189a235ac87b92028077116c7f94037806e00ea4b5c4fb12d5278e2e1893a93bf04ec3b349db8c1a1fea1c4c6fb0711211e27d8e7a800b211c00245978326165a055c007015526361dc898c92070eec48146378c6e3dea41dc4f3107504961dc81248d1b13d43464399871a0e6202cc1cb00b127662fa8e8e93a7001c68c49c5875641b20bfc3b102fd26c63528f28935b0ed47bc42198a7608622a3c3bf0a8d0d1e284834693570f047d649a9875a31aa2cbc5971d1509962c3826493370e547a642ad855a44ea1bcc37922e915ce29d857287370ecc89e439987360e624cac1e1092206440c7840f005200b41fb8dfc8cc30bc4330499388b218724c8c2ef02ca3cd24c7c6f91fa126360e781c91f510bee16f82fa93133db48004903839a07244814985874e13f425383cd02063d7a4bfc4e3234d25661d3894982760ada47fc019004e3c7a36fc1cd03920eec2ff829283631b7c07f86f912920eec0d88e731f2106c647f81af078606c44bf894907761b7c07f84f50c12256416c80a31d0125fe4a483bb01fe07340e485ff052646fc4264977874606124a4c0ff0032009c067894892cf01ec03c49598e2a1c5c3758730929313d407f86df1ce623fc42e850d0df2136c0158545129235ac23249498a8214ec8a586291b7d24fe22484fb20c5038e37c8f910e16038a488c4e702760dbc3b348ff8dbe3f72423c84712f20d9c4bb4845839e0724838471988061c6236fccd7036e1c9c48480ff0dbe272c47d88ff127e33d470d88a501a21e6490b814d122221143d4c4030f5124fe0e581cf0d421a943518997129226ea36fc1b70e4e03fc2a0853b0dbe008631480211f9124460e581cf1e691b7e0db8909074e0f343f687ef11361e1c49f86a10dbe1a9c48846df91363b9436f86a70396073c48288f7129305cc1df835e927f33d438e84c10336415c49f46df86d21a9467a871d0982497436f893f816a23b43048cac921301f442c47fd839607343fe49038c120a4a47fc963118a271c8b788fa91af104c21748af80ba1cba3a6c74d1fe122b602e8a088e7b08744bc45d3876a13841e682b72172014c09886631afe24a2294c66d0cca14a2190c1cf03920edc190421d83fe01744c4821d13250a5e24a8cf4843b138c1d390b9056e198c91341ff80ba07fc10e8989131e12d44bf421d83fe017410e89031411087646b88af096a0dbc1d390d713d907fe29985450d3a0e9c0e5890903fe27b44c98d0b0f0e1fbc25789ff07960d8424489ae83ff07fc4bf8201874e014c1e641ff805600640a583430396073c0ff89290402326c1b087931336202c47f90e91e8d08061a181ff12520e9c10e83c7068622b41d381cb037e073c3f687ef0f0e223c7a4877d0486435409b81330cda19941818297036a202c465899b20ce02dc4a480850ba60af4100896683ff0db410e81ff211e3d220ffc36d068622b41d381cb037e073c0e4813702661cf474a8303079e1fb43f78787111e1df486a8297036a202c465899b20ce02dc04285d303fd0a5e7ad88ad037e23fc27e898d034e02140348297014e09cc7fa473d86da0c2c91a8242843b072c0e48e79043a3b620ffc1fb03fe1cf2484c05d14122624481c34313b523d6331893e91e7139c3b348af9426263c1a189e680bb22bc479805d0a0a0e9c47a8a1313260dbc1e387ed0fde1e1c68589ed08b206dc651891691eb13a429985450d2e0e9c1e690b90fde235c3c3895891e722bc02e83a7039624241c08251036e1b0c48b8a13135e0da41e387ed113623e467a48af836e072c02e8859091207248b981bb115e0edc36189ed12ba0b9447448af874e073c0e4832111ea04c448b89ed135e139c3b391ef03311e9e1d390ee8d970edc47a4357839e0724365405d80ba0d5c42c86c3839219463288663250a0c9a328c4e921710d5e0e4885922e60e9c0e581cf13fe27b427f84e7036e245c1ab86510d860e041db835512ba05340d287930f0e415c0dd88e88d8721641d381cf03920c84098819923b61e12328c9ff21fe26ba1abc4ff0396073c0e486a10d6226bc1ad8357029a0e040d283210f2604c48b241558fda1fbc042878704de499202ec53b0a8a1b0c32887a713f613fc47984ff142613a445783a7037e06dc48883cb224e035486b876724ba1fb40a681550aa63d6c44d8903034e33d47f8898f014e1ab435485d100b923ce50981cb039e0d6c1ab814d07020f044848911131e3a840d247a78a8a14ec36181cb039e1e9c1b7835b06ae05341c083c1121223cc4c28ee51eb2485a3d3c9910f4e27fa4c8c3a7039213a43d390d70ece198c3348131064e2612328c995079e1fb43f7889b0f0e264477289ff01aa19443be4995932a284c4fd89ab133f1ac481b499586d226bc4ce86a3206d26464fd8c89135523e647c8a12931b13f489349038396073c0e491b90702240a4accf75127f04c493b49378f5a1192497c4e12171246e3f7878720cd24560d983ce9213) (ReplayFast.packedGroup 6 0x6431182c1058a072c0e685032202069467a86a7077e0ac43fd81b121fe009c4a541b1892a2672013c7db0fda226c67a85031eb6069486d87f30fd61fc43da83a918f643fc19f834113e624b404284e10a26010413881050475008600280190c4600540e581cd0fb61fb48a688b122020efc15888c30ff643fc4694015802a273c4568019000a00544e782c112ba47843f6889b0396073427d871f0c1a008488082bb01f6245a010c019000a00544e782c112ba47843f6889b09f61c7c3068295077e0ac441189af21fe1fec4ff400580320a5400a80050a1e00844748a11139e009c15e893d0e5e08740ee83bf104606c44d7421d839608aa0eec50f1ce6273c7c883a103ba06f2013c9cf052a42cc0138917104607760e581cd09f60f343f680fb11363c9415d402792ba42cc22481dd23c2137c3f689ed1eb6226c7a3905d19ea12544ff402180420c740024021804223144e380050042112401380190786063400a80050042138428781cb0e5e249c27d8513107208747c8822b93a61dcc69c421d85b60054002850f0e5e07241db88690e79009e00c82bd128613ec0454021800a143c00a872f03920084328821c804307244354005802a00143978005002a008445689ce8043005401080150e561b2c42c4005802a1d7400c8027057a20f411580050642072468b85410a7614cc2a2857100ba216434b873d139e272c3348ecc864300642a0853b1dd20ac47e4422b80320af400a835e800b1d7400c8027057a072c0e781c904563b74006818703123cd419080048457006401382bd044e08a4115853b0a663c546de85cf03120c8442c483d802a072c4e98d3906be1dce1138d5a86bf01744934027802a008602e8943138e23146b889ce8033009c00c80150042265c4d78961134e1f6c02e87ed1342016e44d851a8043005400c80210e5e1d7402d835f11d225d42a78a1086bf13841d4804121720f3433187ed113613ec91f8f43215e1c7c350862f0de2283a02dc019109a271c462896309c20902013c0210396073c8954021836e150429d8021003300640138963002a273c462805b11f606f48a08f5b0ced016e00a89cf0c02016c44f8787111e1df47ba8de3016a04c4331835712f237e441e405b80b606dc4e0405b8a1a072c0e784fb0e3e1c7430686a1088a0d340d781ab06be265c64484031375009e00a8019004e016c02e8a0909f606f41d384e3079a1fb43f7860111361e1c38f923d0a1a183405a843f1f8e2114209864a80b71f6c3f7888f0f0e005400c877d1eea378c86a80b50262198c2ed83571bf207fa013c0190c5609b400a81bf11d222a445d87db0fda1fbc44d888f00ba236427d84e1247e090c38f876b0afe154c32786191ea9006600c8015037a017447d88c5139e250c7918962803300640138773109a016c46289431382033c276906f0ea5016e3b9805b109b00544e7405b8a1e006401380cf00b61dcc4628019004e033c168894322161d4c33185db1bf226d4899866713951dce00a90b305a20b5c4268773079a1fb444d81cb039e13ec45c923f0e3e06bc0d586a10c1a0d7c429904711f122e61e687ed113622d627d871f110718348e1485389c21dac2ed85cb0c95213600a805d115a236487c894e8ee7143c00c8027019e016e0de82d70c8e190400a877300b62114474405b802a0b5c32086470ee6213402d8df91195213600a82d70c82191c3b98845886237e41a6841512ce07fa3b9c50d1ce62314222843308620d340d784cd082a3e444b383bc8117112404546c39ba23b920d8c503039607341b3885321fe48ac3f689ff01a23d6c44d91010a12100c90b871d0566111c0a68e9e80b70ea41e687ef111e32a436188be808313843b5401583620054462804111c6016c1e081b71186236436fcf431ea2128202dc1b1118a072c45883a700b6230c1e687ed05333d6c44d92171d4633d202dc1b1118a01041d388b111c60da41e983c6808300540d8890911b223140e581bd074e0f0c1e081af1176230c4c684fb117e01041e782df23fe1fb4042829b053237b200ac77303621b7c0e581cd002a0eec1dc88c505ae22fc1e787ed00b6238c42291011105211646c81bd0966452c469405b83621fbc3c38d0b11962314484868311b2489c7a440158ee600540d886f90396073c0e48f91099e135468d805b108a263419186910306062447188cb06aa33b474088c3068212d46aa88d9109a145a02dc1b1117e1dcc0e586f91f22346c00a81cf00b6336c0c1818906aa33b474088c3068235546ac884d8a76151437486c480b706c41d6818d11621dcc0e48d050dbe23841858d511ab21c24462805b1a86140c31791fe8ee706c446281b10396073c0208845131a060c471835506d2230a36fc01511fe2172020c8c50396073c45f836106de230c471880b13ed00560d886f90a7614cc0e581c9116a1dcc46286df121213bc4718373109a3e4465d8041002a35148418fb8909b1dcc36f884d0e4e4572426c1b1116a231436f890911c60dcc29d85330396151447082d91302173c2d283bf030e3b4c73088c30d8a0d0478946df8ee61be436f8e73037a0b641e18f908dbf1dcc0d888b50df223147398f910dbe06f23b9c1b1116a072c00c81cf0392009c1d083bb0772231416d88b9019e22fc1b681d31b8e17f474982730ee6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c92c479b87d61a3428f840524d916be1eb83d51b8216ba3b9c40501811d864de84af136d1d76862841b07da07fa3abc2551ed509fe0f086fb1f6203041f5827e884f03b421347558c1a1cf607687fa8e7732244d147338532083c16d46d99fe611740e546cb8e5e004a31fc88f0f0e3dd447a8de28c73141481d462d966611640c8818f0c5a05c42078e568c5b06c485d802c8c3f1a4468845e7822e109a2d7c2970b5d174e39291c48ae3140c407453f87ae0f542b845338376174c29981b711662464277865d0a7e13bc1d385330e4a244c1e687ed0fde226c3c38ee5120e179c48084e718fa066c47780b50c17182421945e787d642048f881310e1247340ca45d390aa14fa2e1c2e922b515b630680fb07c90fce7d885db034306846b540f5880649648d6914f08be118431e80f503fe0fcc0e545478ada1c1229fc533036e23f229dc3eb1f6201743018f65074114ce29d85330376231a29dc5330a8e170c3928503037623942d588d524d63b94460889f22d614fc27388cc8a67151c2e187270a0614ec29989c88a77170c35387850b56151c28387250a0645bc29d89bd12ca273487f86a31dca266470d889f01a214fc27384411f9226dc2028625024a35ac02e897b016a35fc1d68c868b871d8c2a345af87ae0f54263879b034916ae28185a98f5203440d38799114a167e88c8dbe8adb176c7d845478ada151a2c3c0d10f5916167ad87990fda22941e586db0e39160e24a90368af302840c545719d86131a2b6c50307ae0f54274880f0ced157606887a88a8f14ec4e845458a16395a01bc55d006d150e1748ed7037237922a0c079154508b612a83a504590fee17483fa8a7f0f541eb87e48a77140c29945398c9a1fb2299c3a70c9a24aa298c3b519a9147e27886830902471c22d851d8be200c226ac5c70845076e0ed8c0b18be19bc63b44d3875213841e586db0dc2374491f44bf84e608e2241c7f30fd61fb444d84fb09c22374020447590da21bc44d888f10fd11c6283843e887b11248314437899610ca002c00513c5109e00289948037001400d43dd800a11d21edc0050e75058600281608743001436c438f800a0f72014c00500510996002826482d300140b4435f800a3e121abc0050c710d06002862c8653001430f4321800a179a01ec005007909c600285c2847700142d74237800a26aa118c0050b5508ae00285a8844300142cf41ff800a161a0e7c0050b0907360028582839700142bc40ef800a03ba0e4c0050ad906fe0028546837300142a14177800a05da0d8c0050a7d038e002853881830014298408d800a147202ec00508e100c600283da805b0014016402b800a17542c9843d1f09008627a90548033045c15d400d84aa4722002c0050a8214cc00c811b001a0b2425f8005001a006408b82c3023a08842a0853b0905003600680191272001408b811b023a00840e581c900ba3a246d68deb1b9a017c015893d014e00c4455800501fe06fc0468d6b0eae1d5449487610e721f840608135135a0382015c1c901fe072c7448deb1b9a029c4488ecb00be00c44e98d170056151427a8433085e02343d68d6b0eaa11948148427086e3aca02ec00d00ba008400c80e3036224f43ed89268363017400c80210361038e49c87ef01c624f40d8d1c505a5038e44787871efe3dd44d48de3123a04c4490866306ad01760068005057e247449383a5079a1fb4071805d1265038e0dc86a711d5017600680191272001449382bf123a0e9401083cd0fde223c7bf893d09ea1e1c3f6889b022e046c27184fb1e92055438f82ff0c1a24843fd8d6b0a4e0ca2010c005023607fc27a8005001a00642198021124e0b0c0e68021000a003449381ff09ea10cc217805d0032045c1c780e2804307fc27a842f0866017400c81b1039e0e3c01080e381c608862098e80839f00140d882c303fe13d42198019039b045c37c870b1f2213542a0853b1a0106c60ff800509ea10cc38582210df2003400c853b0a66072c0e68545039e0b4c48e83a5079a1fb40d8851f2202063447541b1801a001407681ff044224741d283cd0fda226c2a0853b106a0f0c1df81b10ff6248c87f892c8443032c48141ff801a001411082c9124e07fc2ed893d124e08a6274876a83ff032c0e681c924420a4c1db81fe8443003400c800504420b0c45789268443006416980050a66150400c860b00ba046c65687330b9a3a02071c5410a76110c220883509a6141c1108f90801b001408e800c804f047c01c89ee801b001408b800d004e150429d81cb0392038c41a8de1088610bc209823281c700640068005004e08a40dd80e30e5d08a60e581c9197500360e481cb00ba003476e8e99045236f210ecde10a4d017608e800480330064013c11b00090066013805d004200140e581c9023a006400a84330c7e3782013c0050042009a02ec05d000a077608d885c80bb00141678927127a01742e98932804f19049314021822e001200cc1cb0392191c3228015846e36dc74482311d8900160e581cd0032001416080150c46009c01088fb118a250c0ee82b1220248220eec02711f61ff43fd899721fe26ea013c1cb039a0f0c8e04021802a1f6c3f787870042001400c82c1229a009c6eb88ec83633f243fe87fb121623dc48286b1247d009e00280150fb61fb444d8f5b0042) (ReplayFast.packedGroup 6 0x1df46f18745016a37e461b41ab8dde009c0d588c716fe311488587530cce176c7d88c36918f310462284b50bde30da0d5cc4109f606ac5bf906722161e14331889b0e3a23162e38ddc8a870edc0c682e902d60f048ca914506ae150a0d5c5ef186e0d0c5f881ab0b8e1e0c34491068bdf18047d841ab8c0214343208445069a06ac07883f3080a30dc1a18bf112ce0d5c89b85ef07b630b413247b78f6e2042458d0450e8f4254833405787de015a377c0271882138445845298e8e14a22e4c5c90ddd230e3538afc917722ec3f648c187da10b237ac67310f6204a0e4c1c90de9217e42f88108137026c4f74529813614a236ac09b0da91d1e04d8746917f026c4d840118136004239ac09b0e69204604d88109057026c41548438136210a409c09b10251cde04d87368e87026c3a1473981361ce245dc6a715791a2633c868903fd22e61f2845d039922ce44789c51c1522c65e38241188522be2e48cca83eb07d42248b9483eb2d5c0fa8b9490f31ffc43c8672915b26140cb48ab9efe3ddc64046358f0e1e2491e460b89ea182a2b6c7870efa02d482182d8804f15b40138a2509f618d2448c691077205240e583dc90db3d4c7584635836e2a5a2b6c56d152e009c0db8a2488eb47448e2435388ea0d4c31a456d912221b42b6850f09ea22ac52486091a222a0c398801d074e49cc546894914d122ae0138a250a1a224454c8a8323c21fb444d8eb10e3e296c306825e8a7302d429c489190da2a0c2718027144a224452488a98bfe14340c68d1109ea49146f8856f03fe0994202834c9123217405a91bd24c921b62b6850f0e5e2a741da856d09c6143c436889b0e3a1a84541872d0b8e366485c456d8ada22a48e28a9c8adb2a0c52488a9153a1be40138a25031a13d44488a9923c21fb444d850d1d621c7c26d856d14b5224654188a9153a45742fe83b914d2491c09d889091532a0c27190b9248e010423785db11233ec4546473b80c6036c3c3873a85cf1fb444683cb0dc2090a013c02714b60b9c54c9001114e1d441878a8290ff44b40cd475f8c2e2554800889f0f0e22943cc90db01ba036c39dc09b076a13a47ba819b023e00e43af42e781362a0c43f82e7153a3a0c54b802714b6140c46884e3074e491c1e687ed0fde3d6c44d8787242e436c38f819b023e037406d829b007221bc39d42e7804e296c28188d115061f6c64c83a90fda1fbc7ad889b242e436c38e871f01ba15fc14d861910de1eec09186530136378c86a861f0aa60b9a43fc02714b6140c524825515060e948f087ed1eb6226c042886f242e436c38f812301a2037406d860d013647843f78787074a23447e48a97248e138c141819b0efe02fc39c41f78bc607dc800486f9eb6226c19f808490db1e1444686770efa43546f18a97016a176c3a28df9151921ae174900a90770ea46d08f51009914e61b7925c804f14e453483ad004e2a5c4678a828c3f026c1d683cd0fde1e1c27490b90ed61df47ba85d1014e1d1c29440278a7229a41d6829511a2138c54183cd0fda1fbc7ad8787242e436c013923c8907120c3ed45398a06187c524883b152e2a0c29c91e09077067c18e461f852a234454183a7079a1fb43f78f5b0f0e485c86d861f004e1a9c54b40278136009c7a4461f8efa48f454e84e70c3e2a321c6c38d14ed203e1c08a768ec3026c33480631f1a445444b811f026e1d3c0ae877d1ee21dfa39dceed05051ad61fb842e8b5f1e4c7f890db0c1a1ad22a2c4fb07af1a8438e43d58d1647c204dc09b07ae0f5484387ef0a8a0c3c04d84fb09c60f5c1ea90870f26227c47e8ff10b5e436c30689bd0d6b03443fd4545836a026c27d84e307ae0f5484388390a2615143c7889f0d6a231c2249067139225143008fb10fd61d8235ac09b07ae0f5484387ef061d151604d84e307ae0f5427d84c681c7200c3fb868501c61ae4378453f8d721ad40184533826220ea04dc53313860e9c2a2853f09ce27741e687ed1eb6226c38e809b121a485c2f3849513e9179e22c919c813714cc4e183a7079a1fb444d809b12da452c878873b13e9026e299809b140e14fc27389dd09d2282c9388a0513861a0c68889510a8a478c758453f8a66270c29f85458a66140c27f890d13ea06d40b6854511b515c637c818d12a6217427a85fd09b610b422f8461009e07fc11045458a66270c03c898b074e0f343f787871a1627742018544813714cc4e186cf01361304281890d036a236c1bb807913160dbc189925d14160a3605a885c813714cc4e185e7126a0dcc146809b0a6624341eb83d51136203c38e8ee509ce1a8435289f513ba44744d1428d8a66270c2f3893506e60e9c89383cf029a1fb444d85710e3a3b9427386a113ea0a344ee45e78a66270c43589a310da25b443788db10fe139c27489dd1416049437c898b0bce49ac4fa487f8a66270c29fc3a70a7d21be29989c3074e0f5c1ea80790f560f344c5890d0fda49ac0b5889b101e27d438e84e70a161a8481d89dc90db14cc36782c311b60b141bb486b8a66270c1b486a51eda1c72434c45f2199216616f836523ed214e3028716909b01748f848458da61c0a316c4f10c5920f62c3922a8ae30f5c1ea8570906b1a2c70f401b88b21eb4901801b1ad5208e11982cd0ab51ff61f584d48e67478439987ec8fd71c7c3068dbe8fcb)) (q (ReplayFast.packedGroup 6 0xae622c82b8925f108420e85651c6d24b60c3920a925318f46df452f8a5e3e62493c6c106b51b1622f86c492471be4316c5090c59198622f86609243100c440417982f227a2330c6bf0cc110de80386d1086d24764678fb080a301443c94629a12218a2368cf9f00ee1b4248ccc4f096a30ea489c3b51225245e1da851b1227014444f47f989e61fe2486c41b00921082159c2b320d1242e1db8f82921323ac0e648d5899610b2412c147240905de41281768b3316642c684208b67190c2d988d4920f13d40b449058c1a47d2461c45921311ae612686b91185240e1fb80cd0861240639191c491ff09844fd48fd8bfe49ba47dca6515020d0c545475d8a12100c2e3875d1b7d23e67a9871c82ef100c28480f502ee03c422048f79eb6226c477d0db1fbe3fc21f3c50f037a100c0b683e70952117c2308dbf0f5a164c47781ca91eb342c53248ef8996233c066843291db072c24d48eb831e4792429c3bb0d02214a24dc49b018e00b22d1c4fd0b4523a644e84ac91cb2f34471c4b5178923862e580a30e9123766548a1c8abb157470d48db8de61bc42e3872e91b3132c6ea48d58bb200c2469ca23144228ac3d18a2c91a3288c25a8a2a919f181c2fa80308937126c01648cd8396118483c9258919716dc2e08030918f103435c84a891871164190853f07ea49ea24dc49b016522ee1778354888f111c92c485f82e6376a0b3c17102cd1f2e177898e8f2b142482d476395e212d457c416782ce00b2326c4b5187d065e1078f4480bb07d40cb805d0ae71c9c3b145118f9644d418cc5f10371017602e8027032e07d4288864d0f2a0c641d383cd0fde1e1c0ca81310ae51e561d380bd11760f32326c609195a02d47d88319874e0f343f687ef11861e1c18c4239874e139c11c405d832e310c0db802703ea065c579916f178e140c326878500ba2dfc05e83b1032a04c463e8c370ae7335c6bf87091f61017628384ef0df234443048cad085a461406680c70f2a11ec02e818f0ae51e56304918509de30dc6858bf102d2101431384708a2306dc0cbc1bd0f2a07d40cb8027188222a45c98f4f09821442115cdf1045514460fa85fd09ea10cc286842d009e3f8c222860d0a2121561c5916c8fd312d45c441978f2a07d43f485fd09ea10cc05a81968fd31e540fa84f50bfa10b43f485c707da1c8c387864b0cea07fa3f4c3eb24491e56013879518d231040fa8079180a0e8c3f48b93017a0ddc7a783cd09ba130427387ed0fde21b462a889b0f0e2f6c341871f032a18340988485090e0fdc45c482b8f7e0e8c12a8ebb21691fa66208079180a0e8c1dd8377079a1fbc3c386091a161dec62a479583ea009c3f48c430f2a13d48e286091f621cc49398c5712b2301a3f4c027089225fc3f447ff889225fa3f4c1f5004e13ec27190630a262dfc41c83bb0f0e47143048d110e621dec3428c371a162fc219fc3ab11363fc42bf8f5b0d5631ec19f814f061a075e0ea81d70bc10aee15682ba8f9b03448ca47b782ba004619580108f2b15145ca47538cb604ac23246058c0a17cc018461f89f621b225dc0cd0c1506ce0d984a083eb01d4623807503ea2e6430f84bb23c1187e03a8c6d03ea2e640138c470a8b246c8f041f580ea311c0fa83a7079a12ee3f681b70d4e2c3215bc3ad033507d60fa82c100ea31b40138c4717be0adc58684fd074e1eaa15bc07518da07d430084e3074e13ec92383cd02621fb43f7850d11361e1c38f819b0c1a02d4222834d0862105492141f580ea31b40138c6f089225fc62341ab89b6197c232407580ea21540db887515e501d601381ab00ea27c40fa8b0700f2301428187db0fda3d6c44d90db0e3a1c7c06b82198afe187a0fac07503ea009c8a686ca80eb06f40d581f5004e01d416084ba80eb06ac27081f5004e1cbc03a8f4f09062e5203ac261056e0f0c1d480fb1276060c0b18041125e0f342ed86630fde01d48c2878720e6121c3be845b07ee0fd405a821900610ade1d4892f079a198c3f686f1113615120fac1f5004e01e460281ab09d21f6c1a1876b0fde31542ed875283eb06ac0fa81bd004e0adc25dc3a900820f342ed87ef0f0e13841d48f4f0efa02d46fc805317110ade1d4892f00820f342ed87ef0f0e1df405a82b70f2a0ea41e687ef0f0e1df405a80410bb61b3c6fc83a9079a014c3f6889b008224bc2a98bd113aa2fec27d871f0cca12ec30d8619104e20aa15bc3a9079a1fbc3c3877d016a01042ed892f056e1e566fc80758fda226c1d484fb0e3a014c03a42b78082176c1d483cd0fde0adc098892f0cc60edc3c3877d016a44dc8888c9505d60bb421981ff039637822b6c85f0ffd07d60d580270ada13847a781f48adb06ac2b681ab0fb61fbc447848309c20ea460383430a8e315a2b6c3a90fb61fbc4978041056e198c2ed81310ad91d0e3e6882a8bc31d0c41541ab835617843a0d14d037917860d58c43004e17846b88b7e8bc331040138c430892138427d851310721e1c447877d1eea378c05b81310cc617845f88ca91afe30da2f0c4e10a2620e44478de3106e226c29885dd0bc220fc1da826d13720a541db8c950e820b7438e87e90c26193c3db47538f0e1bbe7778df88357009c5e38c4103562bcc3ca87930f0e1bbc8338b7e8ddf009c5e38c4103562bcc3ca8793111e1e1c3778601076a) (q (ReplayFast.packedGroup 6 0x29dc14c878704d2279c1c182171a1600c43468c5c8247140c93587d123fe449c63487ed0fde18340a68f5b11361e1c86d8cf51a160344350821118b903ae0a884f502460be458780eb135d0e3670e88a285f305440918c2b17362f8412a83a5103a4782091c151024607560da8b0e824705445cd8be123c205445cd8255074a13d43f687ef1eb602143c387bf21b6485c091809501b603740e881d5077204942d8899718b907565cd83a504aa1efc04a8787140603fc60491d510560c0417f81d303aa0be4685809f016a26ac62e842f138211fc6dd4151836a05441c68b750c4e13d41d38abf0a0643fc5c9875523fe0d841b4836716ce2e7458e82770d0a200c2f88603006214fc2dc86f2871b189c27a80050c4e054427a83a70df22afc2688b67077209dc43585db163a11b41e688e9071a1fb2268c503079a1fb43f7889b0f0e03b438f8d0b0c1a13445c5462782a22d640da83a712f62afa0bdc45f046103ae13b80eb02eb143422289390881001649d817b02ea00a4674842f07de001213bc3b924e6207a04ac0950d5e09da0a8c151132a06d427a86f901da47843f687ef11361e1c4b68aed19122c1c213850911d61fec57f84410c1a18943138d0b081e1c6c56f80290d4202340b48a9b10d20e824b6c0ed09ea1be44b68b07084e1fec57f860d1a161c6c56f86a110bd25b60768ee509fe2c4438f82c30e3a183435083e51f3626641dc82e912da49ca4cccadf0236342c6748aff036242c24cac15109ea0e9c37c81b51329265e0989154932b2b4443691e109ee13fc3f68b070f8623ac00680d10f6d215608f8139013505462818151109b4784188c4ad0fd908461348ebf042e21320a8c31109ea140c0a883b923c21fb47ad889b034e0694068814d0e3e1c7430686a104d2376c10892730d0a180c255855787ca110c866859d006112ae16188550aad054672580d106220a5427a83a701fe265410891e10fda1fbc7ad889b0f0e1f3c0f281a5135a1c7c38e80630c1a183c1f284ab0d0612140988195017202fc19f809b02a2309a255cd0b133212ac60f4211a3c21fb444d82110e3926561d38997077e47843f68f5b034a05344f3821591360efc27a871f14ee0a6430682ef042a085c1348994932f47843f687ef11361e1c4cb8c051dca302a4cbcd0b138626647728c5e932b00a454d803086230c4427a86f90a1223ac3db80d123c2443c3f647b78a121fec2208939081e26f2188c3a7132e14044d087b7062226523dbc86d17790c461d3899709ea0c441dc812505d21edc342844d24e60c8c09885db03a247843f787870f7e066404a84e704aa2f4a3dbd1e10fda226c3db8ee517c50c4606883a7132e14044d8831123c21fb43f7889b0f0e270e38f860d09a31344222451192a61442415c7871056065218cc4f508662a6c18c43118f6e0c445e947b78a0221b2188d1bd1a150c3633e886884eb04d43db426f8f9e1e1c0ca830d062209d413789c4938304746cf49ada4222faa4cec9ad133a302a4dec0290865241e3018906937709548f090d1012926de174868510d6486a4dac98917a5265e4cb8bda93632ebc5b383a512f5265e4bd8c688b931c8c2e44951836a2b7a422c72324de211489a420b97ca2d3460690011ea2082a13ec13f12a102be23686f9015e265c13e49af97c22e6c604822d185510e61d38438871b0e4c1c649ad9e560dbc5a5492f8142100c49749ab8e7243024d4c13f028600b24d3c4e91d35268e1318f18934336bc8f0499d86e62caa0e3c1c5038e02124cccc551a1630124cbcbf304a60ee447449958a02392a361c669075e1b0a0f5c1eb00590f461e88ee4931b0dcc420498b86e60f224bfcee512fd26161b9922e8873342c1b68438853748a414d886e9303434c06891a8845b0d8416f822c87a70f4c3e845498a92210a4bfd21721b633d408f80dd0d4a1eda497c92f1b7d06ce35281b292f7140c43647cb84c20efc3e5481d90de1fb23fbc11f0da917de0a686388bd713ec3c287870f1e226c41c88991fe2380c28945c987721a143fb82e90bee17ac2ab81b90b9100be017881c92f3099c474496585d20f040c6898f04c60edc8a2896492eb0e4c1c283248f731ee4409437986f242d24b6c6850aad259e39c876892cb1a146a69219037209c46f249638c1a37824a1ce970d46306a422c5f70bd606e225fd1b7075236cc43784bf21a9134e1d484d305ce1fbc44d888f108a48fa026c9430099258605f809a8ec33e344468f5b242e1d8486d4921826e04cc04d48e9877e3b7a1c7c403034e0694068814d088624841c788e88f1b1e3482b495d880614248304177880605da49ccfe11271065e1df819692a30edc75e40e38e46038a4a7c7290f0500ee37d803a8fbb1b8c3ee40758dfe01d2373c3e700b9158e37385628fbf0efc3ef494b874a44ba0aac3b102a9014e1da80528fbb08d43ee476f87621dba07ec23501f925261d3886c928b03441f28ca289231fec24885930e31250e7a88f428b5f227c2d748e98a1223a2256c4030a123d6c44d81a7034a03440a687fb113a18348cf84ac927b0ee4046871292733f141d04935875a400a314d019033505de2e38177232512462018491080614243fd8921113a18a23f2c1710fc91b1636284a89267059c30e45d58baa162c67349098a122422493c217124d) (ReplayFast.packedGroup 6 0xb8c170839b00d218540eb41fb97022f246248005189a0ebc08d811703f611143fd84f718824584799889b220507ee0028c4d1a5e13c46fc8fc3085d06a60b29180811f0ebc447870680cf06d40338987000a303407f8adf011e06a413682bf05922ebc59a899d1f02301428081c98fb61fb43f78f5b034e1cec0d241a980ce001460680611812269c5b3408f80ce2b7c0308c09000a30341d483c90fda226c0478b67057e40045d7408f80ce001460683a900c230242f1808e80cf01840d48067036a00141b68b4d05862f9463a83a312f62c4a033c1b5000a01840d48c751626019c15f82c90415019e00281a9173e0e8c58983c90fde1efc3c387ed1eb601846858c6109e207245f282c3169a074c39789d3242e0534213809500ce0df4873826e839300144c48c74835306d410c849707460afc1e587ef07d2018444780cb03f6072444781a91369086624b821884370efc53b421980c20e8c1e687ed11363d6c3f781e504362c3c914921719ea3fc4031821884370e8c1e687ef111e32a43c388ab063507ee62e8e772441072657f81a989e241bc86a406180c206a40cf895083530b3c0308bf3000a0b345b3900315be07ec2ed86470c8a06a404781c91339023e002808f181907ee0028c0d21e646dc3be8f5b113602d48a488ee83530b340308b67058e2ebc12a800520062fcc1678b3517d60bec1e58ea701a21fb460289db0ce10546068889280c306d416382cf059a18ac00280ff03522e044df8bc9189a2cec57a81d30756095428182a902a2002c228881709d20bf40308b35043605fc7c085df016a02e46208df9084a115461c4061800a06a457a82cf16760b345c081d301fe26fc1638bc9189a0aa40a884e905fa18ac74980610bbe17940fd8c1685fb31343968c4b13a619a43618ecd188218b434c41fb83a607ec807889f0f6633d445f823c855309541d5862b0bb618ec3238f9d04f23b2c3e086190c36225418a41a9858e0b3c16680051ffe06a458e8b4d06020aa41e6421b9f5e0bf410d4301964a09540028b4d07d20f2c5a087ed0fde13c404287bf111e02541808de2835300141668fff058e0db41e587ed0fde3d6c44d87bf03522e7c5f28b1303a6095404a84c911dd06a61b68005059a3ffc1e587ef111e1e1c1f481a906372e2c18cce770ddd0c562ed8f9d0e02002c332866d063106a61b68005059a3ffc1e587f10f6a1fbc3df87ed0f8618ac07f81d3035209548e988b3016a176c2ef85e50dae0c540f290b505c60c66228881910210c560fe82a10aee08f2030c2c7059e0b347c0806083530db41f482c7000a0b347ff83cb0fde1fb41678ad117a606a42ed815103a6179c1b682cf059a01860338e990c92018217dc25517e62cac59a8beb190207ec819421b9ffa09e2030c2cf058e08cc869862b1d22369c0058e8d00c2112a0edc1db1e41037e10d835480cb01944b380de800b001417cc0cb0c1508561d8825523c21fb443781ee841b02cc01641ef89ce0ec43f687ef1eb61e1c86d9217247a066403180bf017209d20eec3b922f106fe2fe872309ea1c3c33a895303fe171c3254151994e1a7a0a0c383100100160ee800482470bbc0a08e8680cf07bc03340eb89ce277a00cc8eb005100160028019189102be807889e803306d40028b810032001457a4019815e001407584f50586048c3429273243617c4301838b07260ba41768c17006243fc620853f0de616442c58018824700141618b3b1896169427a873104ee176c2f8874d127a1834076900881d702bc00281230d0a0ee45e491d90762176c07585030c2e31047a0874d21fe02d42d08c1706321bca091c0af000a2f241d88c4b02a2048c60b4151800a312c0928c3901d6487a057c00515ea054410680050df22fcc1d582c31676074c0578c17166a0b7c17d8c411f0e18b461c40af800a2fcc16180af070608541df85030a22254c61c8d0b0f0a3d6c0d2814d13ce3cd40df82f1855e09a210ac4f50e16497a057cbf3042a2cec1d587850f7a342c61c877b0bb644b40574215877e140c53b82f1042908360a8800517e62f241d582550a06465c30b8c171dee1e146858c3920023ccc4aa88a305ba05343e382a103f20d541ad83810d760c643bd868d0856147a0a8c00515ea05440028c4b17e60b0c59d820d1872084608d8d6a841b19ac09d8d0b1f4a0c520eacca71f3a49e20a8c0050df22fcc6258bc909ea0eac12a8151182e1cc407585030c2e40047b58f3312aa228c06882dd029a1f1c15081f906aa0d6c1c0847d0e260834221415190b20c6c61c862d1881048e30b82550a06462c4aa8f3311460cec70e40eb8df22f2428484f511d61edc06890db0f920032002c15103aa05440028c2b09ea2e6c0918c0904ee43fc2f8860318d203ac1b4836718e62d24342853f10061bcc2dc803081d705445cd84f5000a30ac0918c0921fe31a413b83b90a0603ac1d283c7224e1fb40a6889b19ea1a843528c730d0a12a416190650955048e1e98c7306c20bec6348503074a280c1e391270fda1fbc0a9889b10de1e1c3e78cf504b2095c685833f0a663172002c0eb09ea001407583bf02a22e6c1d284f5161e048c17489b714ee21ac63987ed13162d22091c151161e03ac5cd8c0902460db41618b4882470e940918c730a060efc71291ff224e1fb43f7860d029a)))) (q (q (ReplayFast.packedGroup 6 0x471a131c4f50c1209da0f0c2630165019615082a303860192007c1e1001e0abc5d9837d23c20e2c5a8437d83c2003c1578bb30fda226c423923f1e8612d402e86a1174e44745d5435588ae2ed2157c1e1001e0abc1aa8a6108a21fe425a8a5886ab078400782af14c2115c53142af83c2003c15784550a1a06342a284fb067e10445ad41e183c2003c213837d08fa0e9c27d886d14da12d42fe8fb114cd07861be800f084e11f41c5818d0df2138c7a78355067e13e402e81e1096a2d8a23eca6f09c60e9c7a783cd16d618d43f7445789c2134a213c42706fa003c22b83e700ba143c259916b1461115e16b818d0a1a1042213c42706fa003c22ac8a90a1e1cc48e2442789c6003c1be8427031a14342088455048212d42a28b8c88ab1fe4228c4b300b9109e0c6850d09c610441208f4f1741104627a83b922ba21748ee807b049608aa1cdc69110664774398437d801e0abc1be84e309a60ea41e687ef0f0e01042ed84e3247a02d46fc805315250df6554837d071712cc373437d9552138c52891e10fde1e1c91e80b51ad612d454a42af801e0abc373837d09c213e41d4818504da12cc137437d86fa12cc2578c6686fb12cc27c833f0bde31e2157c3a7001e0df427082af03ea13e425981851e9e09ba1bec3a7079a1fbc3c382af03ea12cc8338ba4855f0e9c132c3cd01c71fb444d84fb0fd5003e00780e304ca0abc8c88a52855f003c071826523221b9c27c83a7055e21b453642af801e038c13291910dce23f41be426581c6003c37384f9067e1b9c8c883bb120212bc3cd8bfe81c7003c37c818d01c6099410c8a3f14a60ee434284f523c2491c27d87ed0262143444d832509b60bb4175916b0fd6119202dc05b23c109963ff80e3801e09941578a5f14a61c8c071883300ba0e1e2578a58855f099400782af14da1c8c286857124e201741bec4af14cd0abe34283b9055e293412a83a723c2491c3f681311a760212157c3a70b921c8c0718833055e0172132c00f04ca0d5627183a71e9e0f345b487ef0f0e0a3491e426589c6491c7a7813107fa0bac132805d095e075c4488b8c84cb0ff4175838b0d0a0c9c0b6818b008e073a007c00f04ca0d54373837d14e212bc1f98a6686ab003c1328355148229c40838f7723c10d56007826506aa2ed46b88b5086ab400c30f426584ca1b9c1f383b70a860d521bec4f9067d0d5627c862b0a1e1cbc18084e306aa0ea40c282ae86ab0d544a48a6286ab0e9c0c2433f88920e9c2718cde84cb0864241826514c508661d3861e80b7016c3f6400f801e08645da833f16a21b9c367826e867f003c10c8bb509c23d3c52942198432150c18dc3e70dce0edc287831b17ce1cbc5df83011912244c5ea431b85f612bc3008fb117b1086610c8a5f17ce2d6c2708f4e84330c6c51f821903ea478c91f8c890d4211dc52a421989f628fc0b68219236d0c6e13282fb89c242e43ed86630fda226c462923e84cb15145af400f801e1b9c13282fa862b1adc89f42fb85f6304402085db095e3ec45ff42fb8d9e09b417d826f89c212bc13742fb895e18047d88c0284cb003c13282fb076e0f9c373850f0e5e0c042578a9086031a2c8dd8e130dee1bc41768e2085f7099400782fb09c61b9c17ed0b9206e198c462426f875213e41e690b9008209bc3f642fb8dce0e9c17d8f53247d0bee35086b108ee29fa132c00f0dce0edc13682fb04c909be44d826e84cb20d413242fb8fb61fbc3c384e109f20ea425790b90082154c3f987ed248e325491e82dd017602dc042825d0bd2216c43087e30ef21f9c22b813c84df154c81b871f0d5221e2132c4af074e0f343f6889b247e3224350847718490526286818d028e45cc891868b09e20524242803b226e001c47686d9113a1044132400f8d9e09bc0078a71148247843f6889b008217942ef84e1217222f427d871f247e186c327881310f6014c339400f84de003a157c3cd0fda12bc44d82a9991229d2007c4e30d0e1b3c1e687ed0fde226c3c382a914a222dc85c8041248e48f427d871f247e154c01c846f0c361864327800e85530aa427190b90cc61a1c1e687ed1136143427d871f247e183435091c3087e1bcc1ab841724850aa612a8687079a1fbc3f687c3113613ec38f923f0f76183435091c308ee03448658a7e84df09bc80183cd0fde1e1c80184e320ce48f45b680b5217201043a285db1bf22d8a137c50f04de1cbc1d383cd0fde1e1c3f6889b247e1a848338ba309c20e1c85c426f84de07d41d383cd0fda226c644923f095e1a8423b82a916f62dc4328868b0292332c4578dc28553246c1e6426f89f605b41d383cd0fda086644d871f247e1834350900511b2135c401816d031a231c8e180c106ae23348fc8432841703448e141fb8b8e1a2c27883eb1f621bb420d85ed0bf200f20ebc72303ab13d429341a38ba215b2033c4e9236e03547f7925c80c306d403381a3057e2f240658af517e6001462683af00c231240ea85db0c2e159c2728d6b187107560d1806717e6001462692211a5d068e08b8061000a1cbc0338bf31702068c1618b3b03a6312462685e3023604740ea800b03ae183431884431bc2235c76241d79d963b2415786370029068e030806703f62fca047c2550bc60ebc2748f7f0eb602e4047888d112a1e4c3e280850f82068c7f6829f0c22) (ReplayFast.packedGroup 6 0x1bfc1f380f50c560c6c17491bb115a296207ac50f0e5e0c0407a42fb801e09dc0f7808b05560ea41db84e10d9e23c427d82fb159a051c8b9868b237644dc0f18e1307260bb45648aab1a1e0fe41e591ff0bb617442a987ed0c1a176444d8031247e15d435586f485f70ea417d8053095e0f2c56782c91f022aaa17dc4fb0752138450d818509a10aae1db8acb05562f143458e1307aa496a155c3b707160aac5db90df0f26436c25780d1178e12b424842ab865a496c489859e81eb11f452c408b83de09dc007850f011645cc155868b0ab603d4167831c81eb1bfc3979132811709dc0f7851f01ea0bec0454497895e017207ac08b09c20804264408b8a662d4c07a8497011612b405085c7084610846d482cf10462c8207ac0f5095e223c2d78bc6811713f452b808b17961d7402e84af0a6720d45e2451f801e09dc28f81ee8a4f45cc15582cf0ab5147e2708acb15663a6c268c2fb15a513265aa8e9b17a9121602991e088fb06145ea41ef84ee0bac0f79191179e138c0078ad712e60edc07f827708fa45cc3458e1303c62f0c5938367079e0c443f6447d874e138c5ec847d059e12147c0925288fb49546dc80cb092202848c189a301d207e61f7802c83df09dc41a800f04ee11f417581ef17b2138c07f81f8895b0b3c7c0448592e603fc5e18311125507e65e7897309fa07e43f687ef1eb61e1c9238f47034e215491e41ef81fe121426481ef0d0a0ee48ec86030be212b2264c4af21fe2ee42268131248d07be2718bd116ae25a48f087ed062207ba256c8030a7e1bcc018858f095205343d38f46890b1a141dc8bc523b2180c2f88485092f12bc5e34485900611fe29f80310b6e1bca23ecacb159a2acc27d91e10fda12bc44d87eb159d0e2e25786e6854b0f8c0d3427784ee138400782a509fa0e2c4b88bcd0752115639f8f47034e0804228c3e30f0e35221f1c0630fee06621c5c00f04ee0a9427e84b3096a0e2c39f81a5034e053406883f324162f421c5c3f311c90a9656a84e109a62b2a13bc00f04ee11541528be9096612d41c58bde854b0a941f1845117ba12bc5eb812521fe2f02228c4b3096a2f4409281b317750a963fc88e50ff213f422882a5014211f45e08173031604c47a484ad0f0911f607f8bd709be25c418887ed23c20b345ae431189fa3d6c63d8f47034e49743b3814f03f50a9627e83110549114627184b50ff2114405081b3177205cc0c581311e921d9c3c286db23b5114627e83e70622114222acad515ae12cc25a8acf0ff22b32228d1e116a90a961f382a484eb0ec493280b9033200e413a427784ee11445f484b317bd114622884b3095e45ac5eb445197ba12d48b58bd087c72f342598bc685d7003c18e4277801e09dc1758be9096a0e2e4128bd885d71fe4472850f0e620ee427a82630e2a1c4c2f8808d069a0bac5ae91e10a1210341f1434d82e61b041ad859d09510bae27e84b5178a2ee41b4883c854b47845ae427795aa2b5c3fc84b5159908168cc85c883f700e404d41f9979e47845af40f59796041c5a940478bb64882007c1b5008e003c5d48a5709c603d427d81f9179e0ed40fd8b530a861b9c5db8c89113e244c4478547178907ee04583f317962f14257875d178d07e627d81d723222f2c21e8b5281eb2f3407a8bcf096a0fcc5e240f5979a143c1be88e2808f06d4023800f01ea29920bbc205054903d6023800f01ea153c5fa40f581ea0f9c023800f17e205dc0fc890117f107e625783f317dd03d6023800f01ea29920efc4b3181d05d632f82f481eb011c0078b61127e2fd407a8bf70a1a063425a84b302ea2fba07ac047001e2d8407a872317f20fcc3ae8bef095e2fc20bbc4b317ed05d62088bf0829314348698597087d042e224810a821300ec48e4047836a003c023810902922a241c58a870a36227c447850f148a041c545817509ea09da0a4c10909c6090462784b30dce0522084c109151211440b68a89096a264c540410982120f9c37384b3244a3d5c1f98c528213042402e81770d4211dc4a1417789f61c7444f84b30f0e419c5c2410991c20b42023c00f008e04241f3805d02ee2a1c28d919107ce0edc287872f15160c0422a417789c609042578835187504260a48a45150e146c44f8175111e3dfc084414989f6138c1208b8304aa419c0fc87851832226c64481438fd60172084ca8b07721a148ec4047801e011c1f3810900b904562578a80821305248cc8543021201ec08a84af076e304c6448097013a227c47682eb192904562578c3e82130d343c14047801e011c084807b02ee01742578a8122e60aac051855a8213042402e84af106a2a02084c803134a020e0ff8dbe808f011c02e81150e4601ec80c8083170e12bc1f98b7c8107020c0844115808e017407a84af03f62df207ac4fb20ce24140ef404782da03d4023410989c6419c05e87850212226c06888b4808f05b446388031b7226940ff80310442470c06085d90286490c023811483bf09540ef876e88ab244c54041f985d2465423b880b01a21a840fc871d1ece0a7a0bac4fb150e291430b82551ed603440ba420b8c1a082a213c6a30d6229f21a6c5c70cf21a241a687730c9507ee286818d03f5006e00d899288230a8c6df400f836a003a1cdc1210f710df61dc839a855f0edc18042a38c4200ec0ff80c107ea)) (q (ReplayFast.packedGroup 6 0x28b49188b05095e1674586448582a6086c2b881ad090a0b1c5114485858e12145104153843615c40d68575145a2c142578153161915d610d81ad0aea0c6c44c875123c22bc22bac1ad0ae2086c257859f0b4215d42428af28aeb0284401873d080615d48c145a189a2275a2cfc4af004e13ec48987ea8b3b171c050874887e3028446d83f11d8d0a968068e1b054a33d22c8c9a9031515de0a992248437086c150c2c703cd086e27e857109c60a5410d82a1187e27ac8f087ed0fde491c7ad87871e8e069c932811f12c10a8627e8295095e0a848f087ed0fde491c7ad8787026204e409a8f47034e49940a6809b0316028447342a1988e1344545421b85ee0ec4150821b1efe269c446889713663d6c3a78576843730ec10d91b6854312bc2ce85911efe223c2d782a08b23014c257859123c2310a10dc4bf043630822cec4fd095e244c3f580268b2f1934629459181da1ea22bbd21707c6436a2bac4210aca08c210dc2e9043515c607f81e684a31af442f420f841e09422a7c1350a7f485c04d90da8a67137c5cb452d87e62aa228fc509013a100c0e6844089bf12bc2598b8e88fb0c8c003821c857712cc518425f8cc643b210ec2e91dd626a40f4c19112f1079e28781bd035b06d487881ac80f7143c03d872e835b06b428781e921f645343979223231e079c1188679226507a6911914b21f61b1c0f3821d064e07a41188dab09bd08768a5847d09bd079e286825e835b06b434283c3043a079c07d893b0a1a43ec11d83fd231e099c1768231057508760d680fb05b61c8c311821c835b45340d644df80ba143c91284b3095e138c5188f4f171d0c665be84b5170906b62878731229620cc1dc86f90359085653f831920c62dea072c88f076a43546f181e5010a154c2e887b8818b13841da821480af015c01640b384ce039406280b28853419421444d181da1eb20f9c52b0a5a241a0b4c9090f59044608881f30a5605a2060c45b018113268fe802c835b13d438981ad127512b62dd85c5006111f6349867f046106b60c681ac88ab1b14252402989e203a407380290d6a00b2228d0ff18490c6e580810715750c66619844914fd0a968b383e284ef458461d42158bd606620eec3a709fa47848db87ef00a63d6c3c382a51e8d016e201892d0839010602081dd00b601742e380a1084201ec20287831ce21a2413b41ff8f0e223c18c4051876a014202dc1dd00b60104045831b03fe0854208c4e3074e43cc43f421580ba104416684e309a627e462c8215172d104663884b518b507fe02e83b922be17f48ee868f0cfa217403d924503fe105408684428637077418d433b84aa3dca13bc0c10c9509d652384b5149d077602d84fd0b5102b6056802c80b70104007805b03ba2bcc0eb8b0d075213843ed876b21721fbc2ed8787247a02d46fc874515f90776020800f0eba016e02d8af30a1e275c27183a7079a1fbc3c3888f247a02d41be91e91619016e02d80658a1209dc208405b80ca016c2288db903ba020c7a780f511a1077616686e681072b0c25a8aba80cb016c57d83f30ec5016e1dc91dd0cfa1a3c041404180ca022c17d805d00b6310c0ee8c6f04ea2e54187804100a6176c9108c5684eb0ea412a91e10ca21fbc02981d10f7e315c278809483bb0ee434284f5232247643898b9504aa0e948f087ed0fde02143df82dd03b9016e17d80650116003c02d845500ba09d462382a116fe245c61b917305124882150c4fd00ba041c05083f084eb26e427e83b923222dfc12a90010c2e227c4518f6b0f0e1f1c06e82a10f3630dc26f83b112aa09d419d8f3280b72bcc02d84831619016e579919100b62af222bd1190ff5115627e894888a3138426f8b0487e3223444b8f5b0e9e06948d88f7487ab13f44588a86873b185c3ab406585d6019417d831b06ab0e9c92383cd0fda3d6c7a3814d026215e218dcc450636311c25a83f3186d0c6e8b5922485f7054c17542ab934e07220fcc4590a12100c050841d07e224cc073844082a736e407ac40301421eb420e80e901ce07e2032c00f01160194584821915e50196007808b05d603d40a98065162a115c58b40658036019213bc39d0c59019627183a7079a1fbc3c3923d111e1fb43e19247246242e42378b0301fe0194164892e80cb01945828e9b1575019601c87a3026a2b1412a80b91b7e18340324153904a1d8a07ac2eb1b7213d43db80e901ce00a401683ef085d022e0018ba90006022c1d384e302a6003c56380f509fa257c17c8bb50e7e3d1c0d384af08a1054e0018153176a0e9c271800f158e13f44af845482a703d417c86e681eb000c5d4800301ea2ed40a98bad095e0fcc5d54153801e000c5638b51236e054c2f38baa82a7000c5a880f5090a2ed207ac00316a2000c0a98bad01ea491c2578131175607be3418d7e82a7003c0018ac709fa213207ac00317662ea41aa8003176612cc0018bb3175a12d44918baa8117000c529800f115a2b1a001c277001e07bc04582ab05f603d400182cd01ea08041db86ff0a1e1cbc0a9830109062f520a9c15305923e020a9c3d51771000e007827703de022c15582fb01ea0b340f7800f04ee022c15582fb01ea143c37f872f04020ea46d982430cc61bc437b82c90d42000c8068e1b06ce31ec0a78153123e1e1436a40f5840213f41d483b709c2) (q (ReplayFast.packedGroup 6 0x5840898de3020e1c1433185e50bbe0494088901905ee0134029804109f201ec054809f029a069480692750f261ab435481e507361eea03dcc3b0f06028403d416185ee013402084f902c247843f68f5b1136069424a923e82c30bdc02680410222014c24592510d1602a4050807b2265051e04c811100a60bdc0268041028e031429384af027a0e9c0b0414785ee01340208111013212bc029848b0a1e1cbc80c8161028e1a2c05486f10dee16e44b7907282c304f42288125a3c23e2c106409982220bdc026800300a6010427c848b001e143c2578161035a0e9c092850f172202644a3854f054906b617b804d008212bc088805309f2003c2878b8712820ed4152854f03790586287872f02c20e9c0a9886d171905860f981538d1644cc054414f901e437a092c0a9059e06f2088c4e300a6075c17b804d0082000c029814f095e0444092844d0262492c3c2878711361fbc8f082768223053c1d882f7009a01040018053095e0954062868509f204448b980a9242a027c0e885db029a06943c987bf04f104461d88255027a478492387ef02621efc19384f50221053e029868503b20bdc0268041095e13e42458003029e04940f989491719053e17b804d008245ac13a40c585ee0134175409983e622b45234053818a026402982f7009a010400781528133138c17b804d008203140018053028e053c0d684b3013215e40b08d6a835b12cc1f98c53134230d20a7c2f7009a010425980c500a6051c23384f91e762e941da81131bc5026623384f901320ec455481130a8d03168b5805385ee0134020848b001e275c27182f7009a010424580c500a612cc2578c6713ca077491240c585ee0134001804109160ee402982550762031491291e1248e1fbc09884f50f7e16c4088c1d10129031602982f7009a010425984af1846268461e40998e8e4432029c2f7009a137c020404d80a6013410780a8809b014c08881ad018a053c02981e7009a026406284e3040204440d684d3048712cc586404d818a08040298111035a013412181531615090e36f84b315d5013612180c509c608040888053035a013458c8e9b00ca2c52026c0c504020e9c08881ad009a138c2698aee8487031410084e3022206b456284d3158507ee2598af282a712cc0a7c3f31631044602981e702220b0c05440c580a6143c1be4099818a026204fc09f2141044e44688971eb61d3c19c411183ce0b1c02982f7041e0f5c1008111024a044c2338295017d044e27183a709fa0bdc0a3846721da198c0898703029e07ec4464113973212cc5d2411184020bdc0298467052a02fc10082f700a6079c0a983a7041e03fc27e8467052a138c08981111e8e069c0a784fd06220f8c173895682a7014c287815284030f5c029824307e60802121d16b00a5083627084fd236e07ee1888764829f051c3c7889904be090a089c4fd0222069c7a384e316f6256c58f8367029e49740fd9246813336e40a382e91dd605cc42f892721da062c35f869302320264089839904190f5e412805286730694188cf5b034e071c1f1420f8586079a100cc470966314a0a9c731106504467ad87ed0e7e2e942508b7a81070ba46464053835a04440a98abb00a6020c25782011579020e0d6811102a6020a0ecc7230f05054e02981530622044414a81d903e60e9c13a820f16e509d625790ff16e107ce5be84af16fd07660a9820100a5054e088815309be1fa429941538222054c45684d104e9044602981d903e60442150cb01095e2c220f9c3b90d0a47642f881f309f6478492387ed0262226c1fe82ed006216dc1eb86f2822307640d6811100a6080492641d9835a044427181d913ae3d3c26888d083b306b40888762827b43fc609411185420442070c89b19ea018c437814f0d56095c0708769084a1ce442184c707c20764234855e8223044414a82f7017e0a5409e431187721be410e844c841f24ac0e2c4e3115a0c440e2886e827b22b427183a509fa478492387ed0fde04e409a8f5b0f0e3d1c0d3926503ca026a05fc8ad09c613f48f092470fda1fbc7ad87871e8e069c9328063023e02fc05c813d01c21f843ba411180a604440a98c3b09fa10f454081f309ea26dc0768c1321fe30dc40182310ff5054e0f384d1244904460298153095e04441008c4282f7232c379411180a6054c257868509c613f41dc843d02f607cc8ec80ed0be204443c2889b09563fc467a860d0d42155a088c3b923b217c427a9265249602d4098842f064e0fbc16181108403200c34283b903e647642f8847e82f71a141dc80271b72200c0f991d90be200c4465840d0a3e10820a9c053123213f421e8577096a143c51881f3080636fc0bd8794818b0efc1074053835a15c40a9805314320b1c0d68ab9158a120c5604053818a121427e81530ae2138c17b850f076a08040298339128e0a9426986a107e22e3a19cc05302a6121427e850f122612d419c854f19e90ce627e87eb0a65014e2b88153090a03141008a4704ea244c0288053095e33d47a38e25004e0ce41288a4284030b1c52240c5890a054c062820109062e322a7c6a107e1031624283b502a615c42718295170625045be85eb018a01440cd81390a9d15d61da8787111e45a40cc448582a615c45c88a5101da12bc3d48b9884370ec43cf4153843615c40d68153090a) (ReplayFast.packedGroup 6 0xec5788bc509fa02840c5814d034a1e644528276817f12bc05f87ad188502fe00180bf0f0a226c3d6851b178d02fe68580958f5a2fc202bc08709c600ec00180b3012a2bc45f780a10f5a30dc09e82c32212015c05cc78501373d6c44d8297242d015e15b9267016a04c40c5816f02ca015a04ac0b3052a021c27180ff0076000c25784b5012a13f404d87ad17e22dfc4dc8c450756342c1a187850f0e1e3c6238f5b113620e427a90db242e3fc467a8513029a1834309860f0c6218bc35082692012038460a83bf13ce051c01880c91535026e27e84b5095e0a540018bf517060eac68587851eb6436c05f9216812b1344579408782c202541d38087017225641678b1b06da0f2c04d87ec8173000c5b184af096a2d942ce8b6a810f021c0b1815d074e138c27e91e121e61fb4923819b1eb6226c0e38137026602e47a381a70e3a125406e80110505058e4ac82c7236e13f47ad889b1e8e1c7c38e84950c1a1fec5e8415d845a0e9c43b81c50fd902be1d382df015d021e1d384e30006021c4be81dd21e6300c146819a810f0e9c31584fd01fe12bc0ae91e104aa1fb42539247089e3d6c40a8f47034e021c031886f0505057625784e30c5613f407f821b0a2646dc1d38f5b038a057205fc89b00c61c7c38e857f02c6021405f886f05c61aca0b1c25704b20cda0aec4fd1e8e058c0d340bf90de0214170815c812b058405f809512b20e9c495809b89fa3d6c44d8f47247e1c7c24a860d0ff62e2204ac161017e25641d384fd01fe026c0d0809517a906864f083a709c613f414a91e10fda1fbc7ad87871e8e069c0cc89210335026e0b080bf074e138c27e80ff23c21fb43f792471eb61e1c09b81331e8e069c0cd81e510da026a0b1c063089e20543f080870f4102fe00180bf16c612bc3d68b64817f0e9c27e800302c62ffc43680be82c713f41d380ff000612bc0d0886d02c5068625780030f5a301a0b1c3a709c613f48f087ed0fde491c7ad8787026a04e47a381a70336026c3d6898282c300ec271800302c60e9c0b084fb03422aec1638acd012b478412a87ed0fde491c042889b0f7e0bfc38f89630129068627d8d0b027612bc3c2876711360db438f860d0ff60b3c55741638076058c0d081a9a48e04ec58082191599068601d81630746138c05981a116022aec24183cd160a1fb43f784f511361e1c3d6923f24ca2bf435086b1016a2ba421783ef028d068668587870fde454a0b1c00302c32b6c25787ad15b9057e0a5818f20d5051e7cd83bf035200b2029d1471f9500ee01d81b500a6006c02e414589e20634285816d08b2129481d86b90dfa41f207dc5fd1f6100ee07d8053031a143401d82a3087e1dcc7d8414382d6048c1e081cf024b05141fb91f91f1d0446545807b14fd03ee27c800301f604440a3812503be050c2598c4e824b04948788160828f06d40af814709662a920afc4b31511051e27c83a710da12cc53090f114f9044607d84f900a604440a3815f02c22ddc2a28c1882c310f43ff8b6e82bf06d40af4147800624d407d84f9036a051c53d815fa1e20b5a0a3c1b500a6051c52281539516178c0d0414790da120c0da821521e2298a0a1c54524d62e82092c4e3087a09043ff8b5281f713e40da812501f6050c0a384b3189e10f45c2414789c613e47a7833f09662e820a1c4b300f62a2207dc1b500a60cb400180fb05ad04960c681b50a1a014c01d832d09f2000c007893b02c60bd4092814303be10f42598b6a8287299453783a706d23a9a092c93b030e0f0c0c6850d007604441de909307d6232c2114111831a143437c8683020e1b64088815f07020f72088c683030635fa07dc18d0a1a00ec1e1893b21f6058c17a80fb077a424c6bf92011f6103ee87d80fb0a1a13c40c686f90d06121c1fa8328820f05141fb848681c702843fe40c586c6391a057c36100cd027e8788c2280a7027c02980af001e0eb407184fb04ca2df483380c50f09038e029809f036a291c54080e323c1031644d87ea815f452c029c09f00a60314057800f075a138c5e28b7d09f60954833878d0f0a0b7416f889b182628d438e40c580a6027c0578b7d09f610f48a68c3a815f014c04f81b51501014e04f81b5074e0174057800f00a6151403d8b71079a05ac1e087ed248e057c44d813101e248fc0c586a103520f6a029c0af001e0e9c04f81b514b2291c8f0825500a61fb4042816b078246543e18150815f027c00180af0a8a2d8c03d90f116e102be04f81b50006299c03d90f114e9027e0da84fb013e342c3c2889b095e050a04fc4972296003a03dcc891ea221da029ca75015e0aa2026c9e7207a0d6c1ac8193042e0e0c13480310d0245da001c4e3018a027c03d82f700a60134020800f000604940838527095e0442083c2f7009a0104001800f00f6027c09280530a1e1cbc0a98106824b014c34281d905ee013402084af013e01ec02984f90916003c001811322e6485464881d10bb60b744dd841f15ed044e5788219054104460838af105fa2c12083c48b095e0a84582831b0bc6185c1d98352813f031403d805305ee0134020800f013e2b1455c8483158212bc2938aba813f0bdc026800300f6014c02084f9001e1a1455c83a710da07645604099a1fe307203dc4e30132051c19680c505ee013402084af0006095408884f92032))))) (q (q (q (ReplayFast.packedGroup 6 0x5d63048fb082df0fcc54840c189c603020b1c3b703d2087417485b11dd607aa0b0cc3d07160032029c4e324ce0adc1f58131016a014a0a8c789056d044e1f3800c81e712bc25983f315250376373800c81b7122c28782ba811705448ca405789ea1434023c7710455010612a878c802f003415f808b008e0104006816101860be4166801700ad017e61d84af1885015e27e84e30a1e1cbc92883b501b6144c08987850f62223403380f31eea378c86a8eb10c2e198c3a285dd0c66227c4aa9133186e26cc59c805700be0f8a06dc3b5106e20e47ad889b038e1e1c44790db242e33d47f880671eea1df46f190d501b6037408f864f0afe186401c85530bc105860b0800c81e730ec2578d0b01e62fd2089c89b12ba026c7f88c430c2e2f1a07acf5b11360a6486d89811fe1022e1aa8046802f005c07a4047836a0034166808b15ee0afc56584fb1d62011c57882f912262bea023c1b5011613ec00682cd15ee0afc5658eb1113e223c271816315f60ed4023870480bf326c181830b0f7608f411f825b00be07f4294408b836a003415f82cd082206a4045816f01e60bec257811282df05d4045409582de303a020c00d057e0102042cbf503662fb2020c085001a02540b18c53019635ac61e8343095e01045fb409586aa02520b7cc7907e60d0c6314095801a06d404a82f705f6275c0b0c0cb1ad5025604281b515f20e9c271816f079a491c3f7813b0f0e025458140e3875a20e43fa883e802f005c0ae408582c200342878731010a068404584b301e6038c5f881f9096a2fba071c4e3074e13f4269886d1822038c60383bb071d06860b080850966068425a800d034e06b4800889f111e032c6b582f91f1a165a0d6cc3b03f2310a0d3cbc720ba2f120d0c3ad09fa02841b79127029a439c9234175836a2b8410c8ad8810b058c2718085036a06840ba84d315c902160b184e305ee12d40da81a703f22c142698084834f07ec189824283432b640bac4b301e505be0da8ae282c70be40064161859a00320aec4611265031616f80c482a713a42ba4149875a3e1a070c5bd01c1032628680c8828f45340a4413d831e1f2a090c18d11fd042e0458bae81f309b400640f385ee0102076c12d02e903a606381e08187030c4d140e789ea14ea072c18d1199038e281858481c318f42d940c9831a1b62047c3eb24ce0adc09880b5011e35fc2b48052818344b415b40bf8a6e1d82047cd7f2406116c34b408781421352032c4af1875015e24a8e1a80a312bc580402989662c0a00cc1b9028d003601d831d001a006402b8065005203440018051126a021a028c0d1037e0142032c00d003200ec03280be810f138c00190db0f263d6c3c3888f0c52021c6858b7d187e440c2fd8704810f2fbc2ba8bf880a313d42fe84e321b61e4c18c878721ba4992006c019000600340288bf518a20d0c1f98c3a80a30034271801900ae034401d8051010e023c064810b02a5023e01d8057003200340148050810f00ec02b8019001a01440688ab90216021c5104051800602140288b61170e0d0c5be405181a2042c02880ed11f5014627e8051018230fc4d9808f1789030668587851eb6069a028c4fd17de2fe402881a6810b2b64578834315f5003600c805701a200ec00186f9001a2e0c57b8bf5018230ec316802918860f545e584b301f203cc62781b103dd0036271801900ae034401d800d010a2ae401480c9948a11242d1408580ae034408586f9001a18b400c803b09f60214014805d21fe29cc2598a8901923ec2042c0d1144203b4042400d8032015c068803b0006003455c8b6116fa03067378d0a801b006402b80d10076000c085800d14422a0473788f4801b00ec02b801901a203b427d8085034e1e4c3cb87870f8e00340334085873a2b2a033c08b1a162f12014c0e701d200a40d883eb08ba3f2a00cc03b0a1e06f41d3805701a248b407084e30076000c00c8ab500ce2b140df885d0a722b0a033c03b00062ad41a180c115750066071803b01c2015c068808501d20394060803b13ae019c28486f90031039602b803b01a203840718085037e0304033c06703d902161d384e30006022c27d825523c2491c7b587ed0fde186c44d87c3010a1e1c91f829f067a194c090923d01ca02d442e8ae481c703b402b40678f0e342c7a4888f074e2c1407180671bc5048e0b2812281c71e1c64d8d0b160903861d38057007603b40708ac10c3e2aca070c0ed09c600ec00191e10fda1fbc44d8787247a02d40708d6b03510386570851b0115006627a801910b90326288870b0f35015e01d850f00ae06f2033c30300cd01960718af90966019457940c181420fac8c3924702623ec4060920281670f9449c889c810f021c56584e315ee146c070889e810f02cc27880a107d60fcc6b58fb1230e107457d80c90be2021c29d88b881c31e1c896926480af084402b4095a25a48f2043d203080e06c202bc08700ae025416380e10f5a30da070c003091648942e380a10846108465382cf1672434c1194095810e015c05f84af096a000c04a8d0b06861e1c2d78c45037e311a05fc03b00062b645788343096a2bec57c8723095e2bcc05085c72326108c41884090816329c1678aad216e005202bc057010e138c05f8bc50f5a30dc0708785113609da070c7ad186e000c5f792670262) (ReplayFast.packedGroup 6 0x38e37d86fd006103760018a8514f20d8453540db8372175a060c3a9017707fc3b640b9837601860018060816f000c0dd800481630fac7d887090901027e04f8b371e221b6c79f409f8cc61b4c59b86e11e25026e0018b67173e0fa45c540958006312c5f9866b1871023e001869903b501e6001918880cb000c4ce8c4b17e60dc459d405f800629ac542836f1541014e0298b450cd22ca2029c6670cd62cc2028c003097100ee001803a809b141c26d403b88d6004a019cd830e0500a60018540802f000c03c400f86ca0d12006c7bf06f1001e00180131509000e007800d00060b040068003017613e413682f7000e00cc27084d30752005c0c2826e802f00cc00380bb133e003405d80030066001c257850f001e1bfc39784e109a6098400b83e703520f0c01483b714fa0c0405c4033800e02ec1d387d5000e00cc3ff800d0006003c130801707ce06a41e180290a1e098c6194033800e0e9c05d87d5001a000c0078261002e0f9c0d483c30052143c1318a7e800f0034001801707ce02ec28780330dfe1384397803b000e1ac425980b10892017c1578c4e800f00cc287800d0006003c37f872f00761384130801707ce06a41e18029017613e41db8007183100ee0068003001e098400b83e703520f0c01480bb076e29cc64484b312262a241808a8080670034001800f04c2005c1f381a9078600a405d84e3007600cc6288051183900ee0068003002e143c1318a8a800f112429885130bb620e448587870efa02d41498007223603bc074823b127500ce0d0800c80530edc2a1879d02d611dc01991b880331be409e8162801b005c00c800f0582003200cc01907e600a200cc019009a00ec006812500510136006802900320494538403b98221ffc5fc4029803200a45338bef0ffe2ffa014c4af0175006600b804d0052003c00682c1001a0f9c00c8065017612bc007803b00f622b43ff83f3184243c4580403b87e6138c05d84f9001e017c02984490a2620dc04d803a80cb02ec257800d001e0194047807b115a17bc61290f1249d023e00685ef24a1019605d800f00ca01ec45687ff162e43c4619406589c602ec27c800f18a2112428988371136026c6448afb21e2307200cc0bb095e00340078019022a120c160816e8033003405d800f152a04447d88d6b0c0e17d406680c7003100a6007800d058202ec2598029009a14b404a80bb09f2138c02684490a263ecc0474029801e003405d83e7096612bc06d9225115a01ec04f8028809b005c0268065001e003405d84b3095e01ec05b82c10ad602e653a87ff184102de03d800f14fa138c07182c118610196032804d09c6003c00683e7058215ac029c0bb095e304c0e2805f00a31ac422480b0809b005c0068053009a15ac007800d058202ec25780b7152222b48788050816f02ec00684e309f6003c19f90f1144602e40a8404d801a0eec02684f30ef61a0c42985f30372148c0bd404d801e003416080bb095e04f427183bf09f62a0461d84f5238a344422486e50a263e6c41b883901361e1c578926702d604c4026818b013a126a029c0bb001a003c0328053095e12cc27180db01c60b046314065817612cc006800f02c2014e1608124807743c4875400f801e00ec2f7800c801f02ec00684f9007606a4032800f00a612bc5e28bd900f6450c5dc871d00cf05ac350835b0596051a029c03b115206a201dc0b700ce06a403280ff02260174007803b00f61ffc0a18bbe8077019c0d480650076049400784fb179e138c5e584490a2614c441c85db0f0e014a033c0ff00ce030406e406780ca138c27d81a9001e112428988390f0e019c071c4fb12ed030603284af17a902de03280b7002e297c52b848314c502de05d80b7024a003205dc01701b902de0328017070d019607180ff01f2003437380c109c209040d380e301820fcc07180c109c209040d4800f01fe003437384af075e03e427d8065136603cc28981c7113e228c44d8787111e1f1c881877d1eea1c0c38287bb017602dc08181330cca19b412e85e910b61cdc39a861b02ed071e286871f0e3a322430686a1182610fc2eb82cb21a503ce1d788371072226c447871f0e3a1c0c382861b0c321aa4336856c818303fc00686e7035213ec00780f3074621b48a9807b0fda1fbc44d87870e3a12bc35080c11152180416581470bae3ec461240c1801a06a400780c10352003c63284e302a103ce07f800d0dce06a407988a90c0212bc7d88c3e81e703fc00686e701e60494271824118a10496287847481e7138c120806481c700340e3811501c617bc00b81a9001e003437380e300f613ec1d7886d14f646540b5812301ee049447640e3802e003437381a9001e01ec07984fb075e21b425784e30a1a232453a896b2286038c1e0816b0c1a186c30c871d0a26279c21f89d90d52113c20288170a9200c208ac017001a1b9c1f98114838f005c00686e7096606a428684fb001e06340e583a310da076445481c70c02240c08882a3024608820ecc6e7154e2a94257856b1521072e00b800d15162a242b581c4838f005c00686e7110e24042578a94838b005c00681150dcd06b60e58049090d06a600b831c834f12cc3ed903704de1fbc35486ad091a25ac8438619111e1e1c1da877d1bc643540f280b70aa61d0a028c0510dcd0686001850f04c5)) (q (ReplayFast.packedGroup 6 0x10ec3968db4812b217421886010135023e0d780f701e206d40aa805b000606c4047809501ca073a04ac15500b606d400180f101ee06c4068914b02da095c0a881e9012a08fc3888d0b0f0a1f0c449425782aa016c0da800301e203dc0d8808f01cb05540da813101e203dc0d881e7055e000c0e4816d0df204c43b384dd01ca012c68441e7800623cc124405b836a016c00b827503ce222c1ab90c283cf016c0aa81b502da0adc0f383570315079e0da81550006079a02dc1c900b636e407883da849f05841a3824883cf0e9c1e387ed1136220c38d41e384ea09240b7843903dd073e0f4825b047e21640fc41c982aa05b401a84030c3a12a426584d708be03948ca8871088d023e396808e80af22a402b4155836a452c3ae815505b1069e301851c832b182416b41558806028c2e68420826f07a411f834303f9038637980e10de104ce0f784390491024e0518184811b024c0a88255036a09d400b81e9075618ac157813305ba0b7c12d83c1232a431c068808d00b904ce12a8f3309821e32049c1b504ea02f400b81e907560a548a5805d127643c40a6825b05be13fc7988c890d620d8c44f88a106921e1c3dd874b20ae065412b84c3026e04cc04941498376005203ec3732071018e0028278807300e451481b7051900e601c828d150e0e8c2818063154a0dbc9359127122a03ac013814d0d4218e45484063851a018c553872500f9029e1b082df0292139c0aa887680fb335c1464039950e140c03e8aa5010a0a3446f81b3074e29ec0d38a3906e6389448a91270fda1a84351814d1eb6226c01390db0c722a44273925d0ece217c01c80a712fe297a0d3c1a7149a021403e8aa5036629ec1748063154e0e9c67c82870d2204c487991551521069e146888523c101f6042828d00fa2a9c031ca8709d20ed446f83cd21721dac3f687ef0aa63d6c44d87870efa3dd401c85030e3a3fc490b90db0afe193c2e88063023e029c2f041a583f6313c3928c50833b076c00281de829f0ba43f6814f0fdd05fe174847d1d590596333828a81db03b426d411d82e6347a088cfb1126d04062838e6d12721112061c4ed239632b2046c4ff1ed101e642281fd024609d403c808d078205ac8ca80f1039e03dc0d8818b008a0402046c21521b61e4c3c3915680f303448ca821501b20b040a84065864e02d4903405f8f0e0e9c05e8dd710560782006c34f0395000e00182a9001a005c0b1400d80ca000c1548369002e0a8a001c065011a017c1578003058a01e4006805f055e0194165800280f3051c1b7810a801b0194046805f037a01e41e687ed0fde1f0c061836f035202f400640c3818607ca046c01700ca058c1b9816f05d239cc0de83c11016458c10982a10196077c1db81e319f245142d88663011a04c488a8160819747843f687ef0f86030e3e6894a80cb09d4061801700c9030e13a80c3002e0aa2061c275055e0b1413a801703d20abc06182cb055d030e0a88275039602f412a800d02fe1e4c27481fd0ee246548a0821480ab173c71b9008802b06d400a8117023a044200ac0cb00aa00541448433022e378200ac055057e0b3416480cb036a09b4869800501fe045c08e84451bc213dc217872f0826005202ac2bf0592434c03080cb000a02840ce8431082601541db82930726357c11983230262093c0bd4055836a0afc06180610196067421984cf099a132c21883b700aa0a04203839f005a48e40b283c4833b0afc166893882230afc16682c90196001407f826d0882220422184f722922a6c3978fe10baa0a242ac8015802a06140ce81a702f607240d2409381261262042c08502222b82042c08519ae079a001c00313390016001800485c3000c36542bb8006112a15bc0030fb10abe00183768027000c00942a980060dfa152c00312990a8e0018a788543000c52e429f80062d6214cc00315a10a5e0018be4851b000c54f4279800631d213bc00318ed09d60018a8484df000c25b4269800612f2132c00318a9097e0018bbc84bb000c5f5425b8006305a12cc003185d09260018a8e8487000c57f42418006307a11fc003187108f60018bd28477000c62f422d80063182115c003172508860018c40843b000c634421b800631b210cc00315bd08560018af4841f000c587420d8006289a100c003137d07f60018c4c83f7000c62441f98006312a0f9c00316cd07be0018a6a83d7000c60241e980062fca0f3c003181107960018c0a83c3000c60641df8006292a0eec00316e9076e0018b9e83b3000c55f41cb80062e020e3c003173507160018b8a8353000c5ce41a7800624c20d2c003164906860018b1c833b000c558418580062cea0bdc003169905de0018b4082df000c51b416380062a820b0c003154505460018bc8828f000c5f1414380063172092c003185504560018b128227140c31f889f0f2633d40d286a10bed02160018c09010a303c3928c11000621d46044111800606dc6044085810a000c0dd8c08810b2fd45368503010a04441b98b2d074e1eac5d882bd0e662da2088c0030d9e140c5fa8c09079e1fb47ad889b034a1c74772814d0d42301c31c800317fe30240dd800317ea140c6078c0914da0e9c27387ab1e9e2ec45b482bd165a2214124410399ee124c6b740f98de61caa079d0ab033903be00181bb189903a627787250a2d) (q (ReplayFast.packedGroup 6 0x6440c783da838f3ae454041b183d221040f24137878204da0aec02502b9054e2798152821b043412541af81de2a2a0d6c49d0ea5050e0a1924881cf1654073417b89d212fa0bcc0e306bd042e04b9034817302e4085416f85a6052416c416d8026016a0b1c58d100d0586231823082ab0c340d341538cf63d92059c0b304620f920a2c0050135050e0bc84ef013504ce1288f80825302a40a981c4802b005402d4125884e009a091c1f3035249ac0e540f3802a026a075c7bf0f0e03ca023c341064d008674185fd10921c9c01084ef0a0e011a070cee5012903762818f5b1136485c38e8ee5029a1a8431c805c81970ea41e587ed0a06449c3f78787245e13a418983108193132c93f40bf800a0a5c0a482cf02a20a7c4d3806281730bdc05c81bc815f073424d409b802e016a019c05b0066005c12e86cf055e096c3158313005100ce0de86cf00b6005c157862b005200cc33481e9107613fc00781ea80671b3c02d82af0c5600a437f872d002e014400181bd015e026c02e84e90065026e285816d013502be37f80e5107613041fc409ba07614bc7ec8f2080b7016c0de4085a1c202fa02dc09b00b6021204dc08504ea0e9c057800308ee1a84064408584ea0e9c057800301d5016e0b5808503de09d41d380af0006058c02d926b013640e2057c0cb054602bc0de80dd04ea0e9c091816f01c20af4150412384ea0d9c753809481c309d403180851291037605780cb04ea0a8c06e8367059605ba06ec1bd01960a8c13a83a707961fb444d8128819709d40de83a7019606f406e80af12ca23f416581e281bb09d41d380af037a0584274816b0a8607bc06e82cb02de0db41f483f9232a03c407b82490cc606c409181ad0315037613a80cb810a018c43690f1054102be05780cb054102be0de8085015e018c0ef83b110da09d2065d0f50546077c0de827523c21fb4007889b1912009a057c1bd019609d405782c502de0374013816b01c211dc10286a1206e0582070c1df02de07bc1b6843903a60924938843502c2160c72240dd8b86230c09940af819609d415180af06ce0b140b740af84ea18ac06e82a303be0ec40708209236e03540578273224102be1d880af078e43f40f740e1837a09d431580dd0dfe0a8c04281df07620e141de903921b21a84358866300ba200c07040cb83be0ec40de82a103be0954042827501960a8c094889f1142228c45387bb0fae1f1c3a883c906660cc419781250416444a094cc8902aa0172092c38d0e41029e393831680af0ea41d981ca80a30eb41d381e8805300a406e806300a2063407f88a90a1a015c3b884450c820082028cfdd01b900a606e80ff00c6014401481e080a301440fe827704b2216411680a7022a0634935827f043504860518d22814f014413b83d304b101467ee812103c209640fe80510746029c14b88770fda1fbc44d87d30f0e342c116814504363654358911f0509029e09081fd04b23f740f082c103b6029c116814500f6086a090c0ff0051037606e816100c60b3c06e806302c207f412c817b06ce0b1c14b825903fa0e9c0da83c9022a1fb4281829b23fd037603180dd000a09d41d3816300060a8c0d980eb0419037600282a30e4604840ea80dc824300140eb81ef05be1c8c00292710042477c12440eb84ea0adc064d039010b13fc007802680c7032409280eb043a018c01c8c89114e1d44064812503f6005c43b808481d703ac031c06303f606d410780c9024a13a425f8149038d03ae007820f00720324092812106f607ec1e680170fda02142f38c7b01d6050a090c03903f603240928017010a0b7c1d18e3110ed032606481bd025202e2083c3a3024103260948085075a06d401c801303f60b841e686f90fde1e1c6858143232a007408380c88253005c01c81fb00c60ba4094820f039206bc90b8cf5029a1a846f28381192a3522094c017025106be00b803900c6227c44d81ae8393005c01c80630f263d6c0d7cc95236e0edc0e3413784e222ec0164129836a00e2090c0bd1055001e09481fb011a072c09b8121036a001c13a82af04c6344429286e51a2219d427a88530bae085c1788030825307ec04681cb026e04a40904137836a0b8413a40e5802e04da029c05301ca2d3a0bcc4ef0009039637f8053168619bc597404d89da013204dc05d0d42093204ac00f00b9023e0858d0b0479016e13a824903ce04ec0f7400f836e003c047818902aa06d404a8275055e016c007808f01e207240b6850b0136073c0bc83da812b0394007c223232a016c0aa81b5000607248a583a7001e042c0f781e504ba0abc352824f012a40e405a84c124b9003e111919502aa06d48a5824f001e051c12f88590479003e1d380030796003c3f784c50481003e1d383cb0fda1fbc0078787035d093e111919502aa06d400181c902da142c22c903b1cae103432a8487090204c426e8766844735b41c8919502aa016c285818d0446073a047c16d011e062a072c08f00b607240aa81b5229605b428580e50542042c0a382af0fa2026c3f784c5047906be685823a81cb0e9c02d8155036a000c0e4816d0a1606341e587ef0f0e223c072816303de3e34685824e81cb0e9c1e587ef0f0e0abc04d8095016a49743be84dd09ce10b42fe822c812b0e9c1e587ef012a217402f409ba076395c15c84871fb2) (ReplayFast.packedGroup 6 0x3560db823e818311841ba40a18b7e190c31e826b02f1023e0c88053831e00b2002c0530e4e023c002409b88de3f4a03eceff08323be2002c72d000a06f203cc1a702850186527809b004e291403083a70142291c02d80791432140c0d989111486290403e8a3f10da00e43938a511932379a03ec0791432140c435885f145e1a8403e40a1949e026c0138a4500b602843fc8a410fa21fb406e800f1431028604d80270182016a030c05b0136009c0508a4700c2030652881b702262862050ca4f148a01840b28a5080c3026c0138a4f0142291c522805b036e286448881b31482290c7dd834d00c10286522805b106629040db8a1901421f4204dca45149e1a8c045c3a7012901e60db805a80bf0a6400a825e808308c46df4015808206d402d801503f20abc06f809b03d20eb402f81fd09d23e3400688970c021d3c431819a80bf00540da805b055e03ec06f4041808206d402d801500060f3c3f7809b00a2003c02e88410362017c091810721e2051a02fc23701bd01060da80150006037c1e787ed1136010406a8203041101060da801501c209da00ac04101be06d406d81bf002a01e2020d0f101be06d404d805100b6017c02080bd0182072a02fd0f1036a016c04d80db037e076c0fe829700be07b2020c16b078213a43be87850f0e1f0c3f787db02a2072c045804081b743c406f8315036a016c170816d003a13cc16b885307761c5c2f9860501b606e48f5408d811a072a06fc11701ca0f0404781b500b605ac04d82af21e2465407880f702da053c39786f902d6062c28680df1f5600d40af40df81ee03c4878800f078205ac4f3818d01be087c17785d7026e119437490791219053e05183db05de037a08bc08f036a42b40b640e5811e06d4878805b232a0abc295853501b6084c417409589fe23e2047c14f01fe01ee315808f0052026c0de807b03d209743ed87ed1136003c644805c80f7016c047862b00521bfc072862b011e00a40de8343048201ec04a408f837a05dc04781170129023e0de809b00b6014487a8177030a000c1e387ef0f0e023c685810702f622a40e24185800606c404a41778136016c0df817b09ce05dc0f48f4f002a07ca0bdc22d047e13a47a78015038905de04d80511a161e1c3f783cd00b606fc072416188f2377a0aec3a3075e07f2079cfd70b4d015e0dd805680cf2b2c3ab8ab8802b005403381b50135019e1d3806703c206d402d82e10c023ec41e682450459019e00781b500b601741708067206d005600a80f302ba0e9c05cc3cd0fda45447ad9141017105761d3811504320d0c05d806482ab0c4c0d4400782a2001c0de414f836a016a0a4c47b0d2904d62828f5b128a436a099c09d02ba0f6a094c1cd009a0584238411b82361b6c3698df2823738143708df4822f07e4258823e819f099c13080ce801b00340fc40f58f4a20a2077c49f04d103ae31982ba815315ec36e80a8819703241ba40bf8dc615ec054c2690d921002050c0dd0fd9021e80e843280cb2bc412180650376288a032c087157647843f6889b0486141c0328f4f098203a43f58b031dca2bf2043c3a7048601941e686090ba61fb43f78cad1606226c3c380b51dca48f457e84c10fd5019658283a910a2090a030c1550d7e069a02bc00500ae06d408a8149000a015c0ed80a909ce03bc8f087ef0f0e0ec40cc81310fda3d6c030821b1c9205342bc406180ae0014077814903b647843f6889b022e115a02bc149017e018c02b82c7059e02a4030808702a20a7c27292830ed60f3409887ef0f0e0194139923c810f05240438131036a028410a81f11eea046c2ed8785229223da050c0572271021e03081490152139405f8063059e0b1c0658087014206d4075821501ea1e144468f7508de378a075c14900c202a427280bf00c60b3c02b80cb04aa0192050c25500ae019412d40878196052405f806300ae0b3c054806101d6061404381f91bce22343e19011067612c430680d10ff60882043c0bf00c60b3c0c2832d02920b3c16380a1010e15e42e3855b1f4208ca075c4e504aa015c032c76b079a42e42ed87ef0cc6019407540cb80c2052405f806300ae0b3c05481cb034226140d480cb03ba0d9c1e481290fdd032e0e58057036a07640a783cc817f052406580bf0bc6072a05fc0bf015213941da8705111a226c06581b520020852065c0bf036a02a4272814901fe3a6c152875f03b102fe05484e5029202fc0da81d90bc61dac10a40bf82920ed405484e500c202fc1e6876b1d3642e43f785db053e198c3c382c3250648f40988064817f02a40a481cb1efe22347ad85e303e21d6c09a8139040203fc29f40a9800a052405482cf00c6075405482cf00c606d41618005017e032c0778115074e25ea065c0a9058602fc0a482cf00c6032c0da813303ee0852099c0a9059e018c1618149017e269c065c1b501fe0a940e5819d03b20aac280801b045502a610881b502ee02a411d823f06e608fc1218005019608b2054c1d300c205240028133015206d4116823f038a09040bd824283ab075c11f41d380c2074c002814903aa018c05481d7845a269c0e241d380c200140a481d3036a07541d380a9079a08b40a7824283a7052403081b503a60756054823e83a718ac01480570152090c120817704ca14040ab91250539073e283805a8393)))) (q (q (ReplayFast.packedGroup 6 0x12a408a83df0312122c715807d0afa0f6c00e80cb1dfa3c042a5863300a63c0c2b786e5014f10cc7df80c70143029c16d405388de1b74079826e808f047c812840080830074062402f810e02f40299084805700bc906802f005636e400d801d010e0284020858d040e195484b84550286011a020c06700ae007404384a308be1c640208436808f028c0b8804708390286017802b0036029c6dc801d010e16d422a80e3030e05c420e804709461364064845f029218f401889750bb1011e043849d0ac60c9c05e8ff6805f00ac04381830952163422a402b80360074033817324b2032c254845309961364350802b031210741ef843312521cac0a18663016a04c42ae806509ce00bc239402b869a05cc6dc8087241a430c8cd83db0142173a00ec1130c061be401d8117008e136422f81a701661034076802b0462175400e84a88227021c01d805f002a045c39540bd8076064426d407982b637f2023c7e50076005402b8087080636fc803861d07fe1d642c981730a5e05e200bc015022e019c02b85db010e01e45108af90226014402f870900361824301801715e22ae456584e7017a415c09987850f162b9c44d87c10d4a216438d827b15b218340e88047017504ce6df8661046101e600a81170bb6021c03c86ff0e56017c26e876a80f300540338057010e04cc51683a700a2017c384870b003618242f88a2300c2139c8f087ef0f0e342c9328199143a02d40988007064a0c9c2ad82ed014601e4256920e8267005408b8113022e019c099801b0c1201941728ac08267021c028805f0e121be400a8067074e0f343f687ef11361e1c00d860900ca139c63e8d0b247a06645618ab5016a04c41fd800707de2adc0b4918b1565044e3958092802b045c033808701d204cc08985ab15f62c5c1d383cd0fde006c3c380651a16139c57281370029044e09a85db076a13a486a8567111a183408941379006233c463840d030e03b42c58420826b045c0338057001a176c114400d801a2bda099c08701d2019c02b85db0246435444c87510fb604a607b8a20824728b40d783a702330f3406a87ec822f021c32380b88183015c16d40038182000a08ad2810005032e0658002822704d400141078252000a080c573000503260648002814f029c001404d809a000a061c0c3000503fe2e9800281f7155400140e981d2000a07bc875000503c64a7800281db11c400140e59cda000a070c8670005037e427800281b719dc00140d58d4e000a062d023000502ee7e4800281732224001409399ae000a046ccad0005021e2828002810b141c001407b89d6000a03ac7290005019e0db800280c71c94001405f8a2e000a02dc515000501462778002807713b400140338d460252014c1190845008600184ed0c06230200cc0030a0e110415a8470802f000c0108295032a000c00b805d00422bdc30b829509da32b4216804f003213040148fe30f5900a6001804f0042141c2a880b509da1be4475882d018e00b472086a120b204cc38d91712185006600184ed085a32b4027801700ba008414a85070aa202d437c88eb105a2bdc758889f0f0e00a4063802d0036390400c905909ce04cc93090c28053000c0108295002e017457b86170b0e019a00bc00300422bdc30b829509fe005c16b80030ba62be42588fb100c9005e001860902020344033400d801a00a400b400d8006141c27686ff0c56100c6df865d0c4a1cac862823111960fb400640298cb2000a00bc00309da1bfc56586170c56227c8b08eb10e3601d427b86a1002e12442018dbf1a3e1b448628433010e233c2ea801d830e483a00bc0030c561cac32e4015a032005457d8d711571005600183cd1e9e1fb43f786a70cb22b12009cfd70b590036201841a800f1e44001c00300ae016a001c01701fe06f400181e90026001c315801500520074165800c8007007407f80130006001c3158fdd002a00a41e787ef0f0e0b2c02f401d803a3f74003862b002a0144014401d803a00ec00981f901fe00ca01dc1e9002607e4100800701fe01ec00a8215010a07f42ff84f3007613cc1f588d50161017e6eb815503e5007607f80070e820b42009c013002e001c0df862b00be057400e8029065a005405c80d4803b001c0df805f02ba0074009405f8026005c00381bf03c201461d48007003b03fc05d807a80273f7400381bf002a096c0fe800701fe01ec00781f5191207fc44f4007803a03fc00380ff037a018c00e80510c2e0b84009873107220e0400a825b011a063402f82f701fe003c28684f51a221e6c25d805d10e6057c06280930315014600e801504b6018c046818d00be0bdc02880ff05c21be4007850d00ba36c412984f501da263a02fc01d002e07a200ec0130e5e004c07f8fdd001e01740a28051002a0f343f787870fda226c0cf80631912458412e805f1a1643ec120801d1afd035608a801504b102de11f884f187a035405b8bc50c4619dc11f889b026a3b9461b40d5837608fa05bca8122821e6405b88a51876035461e850301b50356432823e816f1e6445290008033035403291c50a0608fc3928c3d00321e6445280da803308fc74180b7150230ec8b78bc50e4a485c86d80d101be006460981570b5630da06fc23f0a0e13bc7368d110c12408c656804f168e03766f884071e15036e77287eb186d) (q (ReplayFast.packedGroup 6 0x10542c8400f80ce015c007802700ee2a2451091a101a2004c042805700ee024c395800f004e2a24222844109622a047d885f101cd01de049806300ee06ba007c057001e16ac510407780ae019c09440758026015c01c80750c2e286c07b8a6280eb13fc38f88a70ea2011e02b87db0245009604280570026023402680c5018615440238fe1004a0442039c085072e06aa038c10701c901be03d80b080470144011406d8026030200fc18f003d01ae32b816080d3004c07c405580260152024c08501d1011e02b917a805f0214220803b0e92460c1f7861d054e163403b8053005d00a6230845f01da0214220803b084210742c58565005200c41ff84328007015c00180068053013c056401f8df6118c0264011803e101c1128085003e004401d840507da0fbc009805702de0b6c014853d1e1605e46f882f3015d00a601888cf2309004601d8225018a10bc008802900263cda008c225007610bc062801f012602142c7864300e203a400883d8803f01a407680e5012600ec112801f08662a6c00380470842162c1f780e3020e1752023c09300ae00ec1128069003e10cc00e805d000e2a6c00980e5008e10640c3804900d6041c0b7406b848e040a00fc0e5003e031420e828f0219007e033805701ca007c210806f00323e7a00fc05701ca45fc0278067002603b404285650b16058c0718109009a041c7f0801f0da21192034c0e5007608940c7846d0bb610cc062804f039a017e009816e80a70fb40714047844a011c86980850559011e072819301d9010637280411b49010e34e813f1352119405e4041824e013201fc08509b5004e0208043008e017c01f801300ce040402980850d46386c06880d91fb62f3a02fc03f00ce0404029803b07e612c405b405395f612c41f98af08087011c01f80130202314c1da84e900a6375c0cd8b85016a010a029c06715f200fc00987851eb644347738bcd01a2188c05d404782020e9c08c8067007e004c31583a709fe00cc4878b19008e13a43ed903704da1dac85c87ed0d5a1aa42a9889b03461c7a023cb1921f22b0a01fc03f008b015c02e401380ae004c0e780e080270114009806701ee288451583d11445004e0908012808b004c2e580a3084604040208aa909620fac54a401380ce011400981cf1442038454483f3038d004e02283a900ce040427f84e900a6011c5158ee50d46227c3bb801280a703dc022404785aa03c2022c03b020206bc51e83a7131a037c55440438c020232020c075012500fe043803f125202e201fc0010e91004e6c988d28023031400380fb021e18dc05d4005810a017a001c04500760394216806f1f3e15846c781068003028c0208187082a045400183db003a0014000803f0026496422f84d909ae1064254818909160044214917d06a20cb443e826702b20c9c0218eab1c2a3abc371809a8087010c7198f2d060a01a2021c6e30fba08d471a8307165d00467718e231cfa1b8c6f78fe704d100162ad80c7011900062458189030e010405184150832004c01f80010022001492c845f000612a41ed801d019602940298e5b008e146429085811de221c47e086cf1de609a4184846f0085011e08f806b008e0d2c40288091faa09a4137836906d6249409c873880a71b8c2bd82691042209c6ff8857080201ac72c848f1cb900467048e2700d602fa002c001007e004c0c380a30082105492c845f0996045420c80030312122c244814107b6007406580a500a616c45a3871700221cac7138e0f1c5208d400240538ab6031c219401182820cb42d88b47002215ec3ee80471c85000601f81870146010420a925908be136426b84a90d42045420c800300920624033848b015601cc214917d06a200b4196887d04ce00740528159064e01b4371857b04d220846ff8401000201ac03e87dd0016394472786330a9a014a03ece0701fa3832036c48b002238fc70c86e1060e1574571401180223934760806b023e1b840774011860a004473a80698dc211bc600401180d6047c008404780d6011a01fc1870146010420a800307b60294009925909b2106425483df0312122c034807d1da638b473080ab0852047c0358e91065a004614181c1007e0042034c1870146010420a800307b6004c92c845f09b2135c2548115031201a47678e2b015610a48be83511d1a21f41338159064e3c0c36e846f06163002034c1870082105400e800307b6004c92c84d9099612a4034859b010e0fb40bc8f7d04d501a672a8ed11daa01ac075401380d2004c2c4806d0386061c02b80a30082105492c84cb022a106400184a90312122c1ed8401003a201404880891cc10246245858900da10044048fd504d2106405486cf00da0fb404680c701223c5c0758f06812302847df4089814a1064716811f0e7200fc21980f31d2101a6009858900da061c02b80a30082105492c84cb0832000c0c4848b07b6100400e8809101a0cac7ea87a504d21b3c37086e300d20cd40488283044e022470c4069882a49642658115083212a473a856f014d004e0648041030e028c20a84190006062424583db003a01a47348e6b0dc615f4117854b002609a2034c0a5038649642658419091601a419a80d31c66047c141877f0e7200fc2198eab01e7031c2ad40d38dc6034c07a82688193061c02b80a30082105492c84cb0006) (ReplayFast.packedGroup 5 0x1fc3a4817d0e1a0fb401a808f009a1bf41c4803d0de500d609581ad08ca195c034403387de02440b340318126016c024800d0066108c21080310e92108421180350316012438683ed007e010c035869d063e212c04080590099010e38686f30b321b34029807d00ea020c67c804e807f01140208679007e1bca020c01f029500c60c580350e92011438680310df600fc034867900f900fe350808a80631c341f68407080a014c018807d00ea010c64f80410de500ce051805f0066105400c40338002024c023805b0836028c02f81c9013a025c0c4803300f200fc1cb812f093500ce20d840500da028c02f81c9013a012426b803307ca0734158812d20be001a019c0a300be07243128033064249f2036c7af010900ce04a806900da00ca04ac65b1f6a264436640859efa02ea03cc1cd20f20e5c0974043810a010a02bc05700f1024604280bc8113015c067408780ae030a03ec08502bd003e7a7800e80f7015c1ec4075810a266a01ec085007901ce02b884880df015c6c7401380263f82036c0851be1018e06b800e80c30364007405d820a003a027c01300ae0b5a013c0130e550036009800d15ee004c04980f703490036013804f001a003c008916f167a0af45e6400d809e009c0068b85001e00e406a8fbd1879013e04280e90019009e006804915f100360138afb001a003c02b805d09fe35c455c801101b62ab444d8eb1057a2b2a006c05700260032013c0f718a616ac02b800f22de2f3c02e80990126016c0088b3f2262402c1ca802700e5011e051806c806700c446783ed11a900b606388cf003e00b2007c093001e011c0318032808f004c00780930e5600e600980931ad600847d883eb02ea01bc3848153090e0d740594033804e015c008800f07e628f2013c0a31035003e0198067004e00e400e808d016a16ac02b800f00ca2874273834324ba28b41b780ff145500e602b80388067015c01380330073007406187ac8067024c0008db9003a023406680c7005a390420784210dd200aa013c067010a015c013804700ca00cc07484b1145500ce0098057001e024c0088a170066286427f8039145a0ea44368a1b00ae004415e8a168067004c02b84ff00720e948f08095006621b43f786a10d6228ac50d888f143e018c3ef88dd1459011e02b800f012603543f691e1008e018407b806314a1011e03a800f01aa1fb4023808500ae03a46888609018a02342b7804f00ee03440e68e1b027a049203bc0850076111422080dd046101d6009808500ae003c06a87ed23c2009c03a80e900c2344430480c5011a15bc06385510c1a3f8470889550d3603440a68441080e))) (q (ReplayFast.packedGroup 4 0x1c242f8870b0bb600840088051005200e400e80450056039405d8055080e104c1d08007003e00b40318031032e05fc01e8291001201740058ce1096200da018c19f0302062c025805700820224159402d801e000c01686c7023500b60018197007a330c3708cd08057000c00e8feb008900a60118025004200a407680bb080a069c00f817d039900a6118801f0842108c203843b07de10ac26440258006003c0cf802300421be40438073018a039405d87ad004a01341f784130f0201dc04f4023801e009c0494019801e0004201802b0e91004e0498003001e004401d80270c120eec68880c5086615bc0668fb10b5601148d080d100c2039405d8077080e004c258849b004609f4591400f8d9e000a006c4e703323a14239400380ce00341d3800302320032001c00d0126000c1d3802700720f3403287ef09ce1e1c007923d0f122b0a00ac0b50119000e04980310dd21bac2e085b701c6005400181831afe00641f7841301da0394919806f009a01c4095801308c900662e6800700f60312001c5c10b6e038c02480190006105c0c58007018a042c025802d0c6e38f405d40038006107200cc5cd0826006402f4015802a00a42548413018900a67208015000203142e085b701c6104c01480328063024c02d80490062061c0c184230842) (q (ReplayFast.packedGroup 2 0x6c032801d002a08e2002c0030d4600060038003000a002400d800100ca100c00c9183005e2b641ef8453075a19ac09d800c800b003c0018007007601140028027007212c40324009861e000c3f6889b1dca011438e84c10fde1e1c1d3819b016a001c00b808c800f004c023804f001e000c0498023004a) (ReplayFast.packedGroup 0 0x338003000e00043528005008a1a84004811d15cd00260038005008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36628 : (runProg 6 (evenMask 217) (s36628,get4 s36628 0) p36628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h63 h64 h76 h80 h88 h92 h96 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u100 Z2057 100) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z953,Z4688,Z953,Z953⟩,⟨(R Z1791 u39 39),Z5635,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u102 Z2776 102),(R Z7150 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1122 88),(R Z4852 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z2183 u108 108),Z5962,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2983,Z7495,Z2983,Z2983⟩⟩,⟨⟨Z354,Z4227,Z354,Z354⟩,⟨Z1316,Z5294,Z1316,Z1316⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7700 u92 92),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z564,Z4444,Z564,Z564⟩,⟨(R u93 Z1484 93),(R Z5459 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2587 49),(R Z6612 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R Z4773 u96 96),Z986,Z986⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5689,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u103 Z2819 103),(R Z7216 u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3883,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4895,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2235,Z6012,Z2235,Z2235⟩,⟨Z2999,Z7527,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),Z4262,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1354 u92 92),(R Z5329 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2496 49),Z6412,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7731 u64 64) u92 92),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z742,Z4494,Z742,Z742⟩,⟨Z1500,Z5503,Z1500,Z1500⟩,⟨Z2628,Z6766,Z2628,Z2628⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1016 88),Z4800,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z5738 u96 96),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u88 Z2875 88),Z7285,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z270 u38 38),Z3999,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1231 88),Z5218,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u45 Z2297 45),Z6120,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,Z7554,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z489 76),(R Z4325 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1380,Z5398,Z1380,Z1380⟩,⟨(R u113 Z2517 113),(R Z6500 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,Z7844,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4534 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5529,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u100 Z2668 100),Z6876,(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z4823,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z5845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R Z7347 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z323 u39 39),Z4034,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1260 29),Z5243,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2332 45),Z6210,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3068 44),(R Z7597 u104 104),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z538,Z4374,Z538,Z538⟩,⟨Z1414,(R Z5432 u96 96),Z1414,Z1414⟩,⟨(R u113 Z2549 113),(R Z6540 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3373⟩,⟨⟨Z908,Z4657,Z908,Z908⟩,⟨Z1732,Z5577,Z1732,Z1732⟩,⟨Z2745,Z7086,Z2745,Z2745⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z959,Z4702,Z959,Z959⟩,⟨(R u100 Z1799 100),Z5643,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2780 102),Z7175,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z162 u12 12),Z3866,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1134 88),(R Z4856 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2188 u108 108),Z5978,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2987,(R Z7500 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4232,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1323,Z5299,Z1323,Z1323⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6362,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3195,(R (R Z7708 u92 92) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4450,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1488 93),Z5488,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2591 49),Z6664,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z4780,Z992,Z992⟩,⟨(R u102 Z1968 102),Z5694,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2835 u127 127),Z7224,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3895,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1177 88),Z4901,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2239 u108 108),Z6022,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3011 63),(R Z7531 u104 104),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4286,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z5345,Z1358,Z1358⟩,⟨(R u49 Z2505 49),(R Z6420 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3307,(R Z7772 u104 104),Z3307,Z3307⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4499,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u29 Z1504 29),(R Z5510 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2650,(R Z6798 u104 104),Z2650,Z2650⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1027 88),Z4807,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2050,(R Z5743 u96 96),Z2050,Z2050⟩,⟨(R u88 Z2884 88),Z7311,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u102 Z286 102),Z4021,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 Z1239 88),Z5223,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2313 109),(R Z6138 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,(R Z7560 u64 64),Z3049,Z3049⟩⟩,⟨⟨Z505,Z4342,Z505,Z505⟩,⟨(R Z1386 u31 31),Z5408,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2522,(R Z6514 u92 92),Z2522,Z2522⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4539 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z5537 u96 96),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨Z2672,Z6950,Z2672,Z2672⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z4832,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2139 44),Z5853,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2959,Z7364,Z2959,Z2959⟩⟩,⟨⟨(R u103 Z333 103),Z4042,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1281 93),Z5251,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6242,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3083,(R Z7608 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z543 76),Z4397,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1420,Z5439,Z1420,Z1420⟩,⟨(R u113 Z2553 113),Z6564,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3384⟩,⟨⟨Z924,Z4664,Z924,Z924⟩,⟨(R Z1736 u36 36),Z5584,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2757 u38 38),Z7093,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z4714,Z970,Z970⟩,⟨(R u103 Z1810 103),Z5648,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2791,(R Z7204 u92 92),Z2791,Z2791⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3875,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1140,Z4885,Z1140,Z1140⟩,⟨(R u44 Z2197 44),Z5990,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2991,(R Z7516 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u88 Z382 88),Z4242,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1330,Z5304,Z1330,Z1330⟩,⟨(R u44 Z2440 44),(R Z6372 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3206,(R Z7720 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4460,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5492,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2605 113),Z6676,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R Z4788 u96 96),Z999,Z999⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5702,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2846,(R Z7257 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z232 65),Z3982,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1182 88),Z5203,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 Z2245 44),Z6052,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3018 63),Z7537,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z459,Z4293,Z459,Z459⟩,⟨Z1363,Z5350,Z1363,Z1363⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7803 u104 104),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u80 Z760 80),Z4508,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5517,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2654 u36 36),Z6809,(R Z2654 u36 36),(R Z2654 u36 36)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u92 92),Z4811,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z2054 u38 38) u39 39),(R Z5748 u96 96),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u49 Z2901 49),Z7317,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z300,Z4025,Z300,Z300⟩,⟨(R (R u88 Z1248 88) u96 96),Z5230,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R u109 Z2318 109),Z6158,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3054,(R (R Z7580 u92 92) u104 104),Z3054,Z3054⟩⟩,⟨⟨Z525,Z4351,Z525,Z525⟩,⟨Z1404,Z5418,Z1404,Z1404⟩,⟨(R u49 Z2526 49),(R Z6522 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩,⟨⟨Z883,(R Z4547 u96 96),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),Z7029,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,Z4836,Z1102,Z1102⟩,⟨Z2156,Z5860,Z2156,Z2156⟩,⟨Z2968,(R Z7373 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u103 Z341 103),Z4197,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),(R Z5261 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6256,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7619,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z547 76),Z4409,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1428,Z5447,Z1428,Z1428⟩,⟨(R u113 Z2557 113),Z6582,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3393⟩,⟨⟨Z931,Z4673,Z931,Z931⟩,⟨(R u100 Z1753 100),(R Z5602 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u102 Z2768 102),(R (R Z7120 u92 92) u104 104),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z4769,Z981,Z981⟩,⟨(R u100 Z1860 100),(R Z5659 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2802 63),Z7209,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u76 Z178 76),Z3879,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1161,Z4890,Z1161,Z1161⟩,⟨Z2215,(R Z5998 u104 104),Z2215,Z2215⟩,⟨Z2995,(R (R Z7521 u64 64) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u80 Z390 80),Z4247,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1343,Z5310,Z1343,Z1343⟩,⟨(R u49 Z2490 49),(R Z6400 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u63 Z3228 63),(R Z7725 u92 92),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4471 u96 96),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),Z5497,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2615 113),(R Z6700 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,Z4795,Z1009,Z1009⟩,⟨(R u103 Z2021 103),(R Z5733 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2868,(R Z7267 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u14 Z255 14),Z3990,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1193,(R Z5211 u96 96),Z1193,Z1193⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6080,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3033,(R Z7542 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u14 Z477 14),Z4298,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1370,(R Z5366 u96 96),Z1370,Z1370⟩,⟨(R u113 Z2513 113),(R Z6448 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,(R Z7810 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z812 80),(R Z4529 u96 96),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1533 93),Z5525,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2663,(R Z6833 u92 92),Z2663,Z2663⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R u29 Z1051 29),Z4819,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2110 109),Z5840,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),(R Z7324 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z308,Z4030,Z308,Z308⟩,⟨(R (R u88 Z1252 88) u96 96),(R Z5236 u96 96),(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨(R u109 Z2324 109),Z6184,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3061,(R Z7585 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R Z533 u12 12),Z4360,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1409 u92 92),Z5426,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2530 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3355⟩,⟨⟨Z902,Z4652,Z902,Z902⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2731 u101 101),(R Z7060 u104 104),(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1117 u24 24),Z4844,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2172,Z5869,Z2172,Z2172⟩,⟨Z2976,(R Z7490 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u103 Z345 103),Z4208,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1309,(R Z5265 u96 96),Z1309,Z1309⟩,⟨(R u45 Z2383 45),Z6274,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7688 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z554,(R Z4426 u96 96),Z554,Z554⟩,⟨(R u29 Z1469 29),Z5451,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3417⟩,⟨⟨Z936,Z4681,Z936,Z936⟩,⟨Z1765,(R Z5606 u96 96),Z1765,Z1765⟩,⟨(R u102 Z2772 102),(R Z7129 u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z954,Z4693,Z954,Z954⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5636,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u102 Z2777 102),Z7165,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z141,Z3856,Z141,Z141⟩,⟨(R u88 Z1124 88),(R Z4853 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z2184 u108 108),Z5966,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2984,Z7496,Z2984,Z2984⟩⟩,⟨⟨Z357,Z4228,Z357,Z357⟩,⟨Z1317,Z5295,Z1317,Z1317⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6352,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7702 u92 92),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4445,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1485 93),(R Z5460 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z4777,Z988,Z988⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5690,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u103 Z2823 103),Z7218,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3884,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4896,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R Z2236 u108 108),Z6014,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3005 63),Z7528,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4266,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1355 u92 92),Z5333,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2497 49),Z6414,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3301,(R (R Z7732 u64 64) u92 92),Z3301,Z3301⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4495,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1501 29),Z5504,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2639,Z6770,Z2639,Z2639⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,Z4801,Z1018,Z1018⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5739 u96 96),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2877,Z7307,Z2877,Z2877⟩⟩,⟨⟨Z276,Z4002,Z276,Z276⟩,⟨(R u88 Z1233 88),Z5219,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u45 Z2298 45),(R Z6126 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3046 u127 127),Z7555,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4326 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1381 u31 31),Z5400,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u113 Z2518 113),(R (R Z6502 u92 92) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,Z7846,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4535 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5530,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2669,Z6918,Z2669,Z2669⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4824,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),Z5847,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R (R Z7352 u64 64) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z326 u39 39),Z4038,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u29 Z1261 29),Z5244,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6212,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u44 Z3072 44),Z7599,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4378 u96 96),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1415,Z5436,Z1415,Z1415⟩,⟨(R u113 Z2550 113),Z6546,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3375⟩,⟨⟨Z920,Z4660,Z920,Z920⟩,⟨(R (R Z1733 u36 36) u38 38),Z5578,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2749,(R Z7087 u104 104),Z2749,Z2749⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z960,Z4703,Z960,Z960⟩,⟨(R u100 Z1800 100),Z5644,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2782,(R Z7180 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3868,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1135 88),(R Z4857 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨Z2988,(R Z7512 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4234,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1327,Z5300,Z1327,Z1327⟩,⟨(R u109 Z2421 109),Z6366,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3199,(R (R Z7709 u92 92) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4451,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1489 93),Z5489,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2602 113),Z6668,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z4781,Z993,Z993⟩,⟨(R u102 Z1969 102),Z5698,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2840,(R Z7239 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z207 1),Z3911,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1179 88),Z5194,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2240 u108 108),Z6024,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3012 63),Z7533,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4289,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1359 u92 92),Z5347,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2506 113),Z6426,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3312 u96 96) u127 127),(R Z7774 u104 104),(R (R Z3312 u96 96) u127 127),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4502,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),Z5514,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2651 u36 36),Z6800,(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1028 88),Z4808,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u39 39),(R Z5744 u96 96),(R (R (R Z2051 u36 36) u38 38) u39 39),(R (R (R Z2051 u36 36) u38 38) u39 39)⟩,⟨(R Z2887 u104 104),(R Z7312 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u102 Z289 102),Z4022,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1240 88),(R Z5224 u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2314 109),(R Z6140 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3050 u127 127),(R Z7563 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z510 u78 78),Z4346,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1400,Z5409,Z1400,Z1400⟩,⟨(R u49 Z2523 49),(R Z6516 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4542 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z5538 u96 96),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u100 Z2673 100),(R Z6951 u104 104),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),Z4833,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z2150 44),Z5854,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2962,Z7365,Z2962,Z2962⟩⟩,⟨⟨(R u103 Z335 103),Z4190,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1286 93),Z5252,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2356 109),Z6244,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3089,(R Z7609 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z544 76),Z4402,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1422,Z5440,Z1422,Z1422⟩,⟨(R u113 Z2554 113),(R Z6570 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3385⟩,⟨⟨Z926,Z4665,Z926,Z926⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5593,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2762,(R Z7094 u64 64),Z2762,Z2762⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z4722,Z971,Z971⟩,⟨(R u100 Z1847 100),(R Z5656 u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2792 63),Z7205,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3876,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1146,Z4886,Z1146,Z1146⟩,⟨(R u44 Z2198 44),Z5992,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2992,(R Z7517 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z384 80),Z4243,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1332,Z5305,Z1332,Z1332⟩,⟨(R (R Z2459 u16 16) u64 64),Z6378,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3207,(R Z7721 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u14 Z688 14),Z4462,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1493 93),Z5494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2612 113),Z6682,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,Z4792,Z1003,Z1003⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5703,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2852,Z7259,Z2852,Z2852⟩⟩,⟨⟨(R Z244 u101 101),Z3983,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 Z1183 88),Z5208,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2248 44),(R Z6060 u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3023,(R Z7538 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u14 Z465 14),Z4294,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1364,Z5357,Z1364,Z1364⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3316 u96 96),(R Z7804 u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z776,(R Z4525 u96 96),Z776,Z776⟩,⟨(R u29 Z1509 29),Z5518,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2659,(R Z6810 u104 104),Z2659,Z2659⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z4813,Z1042,Z1042⟩,⟨Z2083,(R Z5750 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2908 49),Z7318,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z302,Z4026,Z302,Z302⟩,⟨(R (R u88 Z1249 88) u96 96),Z5231,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u109 Z2320 109),Z6164,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3055 44),(R Z7582 u92 92),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z529,Z4352,Z529,Z529⟩,⟨Z1406,(R Z5420 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2527 49),(R Z6524 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3341⟩,⟨⟨Z894,(R Z4548 u96 96),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5567,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2688 49),Z7039,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R Z4838 u96 96),Z1105,Z1105⟩,⟨Z2161,Z5863,Z2161,Z2161⟩,⟨Z2970,(R Z7374 u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u103 Z342 103),Z4202,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),(R Z5262 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2361 109),Z6260,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7620,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z548 76),Z4413,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1431,Z5448,Z1431,Z1431⟩,⟨(R u113 Z2558 113),Z6584,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3395⟩,⟨⟨Z932,Z4674,Z932,Z932⟩,⟨(R u100 Z1754 100),(R Z5603 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2769,(R Z7125 u92 92),Z2769,Z2769⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,Z4770,Z983,Z983⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5660 u96 96),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u63 Z2805 63),Z7212,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u76 Z181 76),Z3880,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1164,Z4891,Z1164,Z1164⟩,⟨Z2229,Z6006,Z2229,Z2229⟩,⟨Z2996,Z7522,Z2996,Z2996⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4248,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1350,Z5320,Z1350,Z1350⟩,⟨(R u49 Z2492 49),(R Z6406 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7726 u64 64) u92 92),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4486,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1497 93),Z5499,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2616 113),Z6704,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1010 u24 24),Z4796,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5734 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u88 Z2870 88),(R Z7268 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u14 Z258 14),Z3994,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1200,Z5215,Z1200,Z1200⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z6082,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3034,(R Z7543 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u14 Z478 14),Z4302,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1374,(R Z5368 u96 96),Z1374,Z1374⟩,⟨(R u113 Z2514 113),(R Z6494 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,(R Z7813 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4530 u96 96),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1535 93),Z5526,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u100 Z2664 100),(R Z6836 u92 92),(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1056 29),Z4820,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z2115 109),Z5841,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z7326,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z314,Z4031,Z314,Z314⟩,⟨(R (R u88 Z1253 88) u96 96),Z5240,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6190 u92 92),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R u44 Z3062 44),(R Z7586 u92 92),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z534 u12 12),Z4361,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1410 u92 92),Z5427,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2531 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3357⟩,⟨⟨Z904,Z4654,Z904,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,Z7082,Z2734,Z2734⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1118 u24 24),Z4845,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2179,Z5954,Z2179,Z2179⟩,⟨Z2978,Z7491,Z2978,Z2978⟩⟩,⟨⟨(R u103 Z346 103),(R Z4210 u96 96),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1310,(R Z5266 u96 96),Z1310,Z1310⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6284,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7696 u64 64) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,(R Z4427 u96 96),Z555,Z555⟩,⟨(R u29 Z1470 29),Z5452,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2578 49),(R Z6600 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3418⟩,⟨⟨Z941,Z4682,Z941,Z941⟩,⟨(R (R Z1787 u36 36) u39 39),Z5632,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2773,(R Z7137 u104 104),Z2773,Z2773⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z955,Z4695,Z955,Z955⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5638,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2778,Z7170,Z2778,Z2778⟩⟩,⟨⟨Z147,Z3857,Z147,Z147⟩,⟨(R u88 Z1132 88),(R Z4854 u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2185 u108 108),Z5968,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2985,Z7498,Z2985,Z2985⟩⟩,⟨⟨Z360,Z4230,Z360,Z360⟩,⟨Z1321,Z5296,Z1321,Z1321⟩,⟨(R u109 Z2409 109),(R Z6358 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7704 u64 64) u92 92),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4446,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1486 93),(R Z5461 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z4778,Z989,Z989⟩,⟨(R (R Z1894 u38 38) u39 39),Z5691,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2829 103),(R Z7219 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R (R Z1173 u24 24) u31 31),Z4898,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R Z2237 u108 108),Z6016,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3006 63),Z7529,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4269 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),Z5335,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2498 49),Z6416,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3302,Z7761,Z3302,Z3302⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4496,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1502 29),Z5506,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2646,Z6793,Z2646,Z2646⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1021 88),(R Z4802 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z5740 u96 96),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u88 Z2879 88),(R Z7309 u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4006 u96 96),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1234 88),Z5220,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u45 Z2302 45),(R Z6128 u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3047 u127 127),(R Z7556 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4327 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1382 u31 31),Z5401,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u113 Z2519 113),(R Z6510 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3326,(R Z7848 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4536 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5535 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u100 Z2670 100),Z6946,(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R Z4827 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2133,Z5848,Z2133,Z2133⟩,⟨Z2953,(R Z7354 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z329,Z4039,Z329,Z329⟩,⟨(R u29 Z1267 29),Z5245,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2335 45),Z6228,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3079,(R Z7606 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z541 76),(R Z4379 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1417,Z5437,Z1417,Z1417⟩,⟨(R u113 Z2551 113),Z6548,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3380⟩,⟨⟨Z922,Z4661,Z922,Z922⟩,⟨(R (R Z1734 u36 36) u38 38),Z5579,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2752,Z7089,Z2752,Z2752⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z962,Z4704,Z962,Z962⟩,⟨(R u103 Z1808 103),Z5645,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2787,Z7185,Z2787,Z2787⟩⟩,⟨⟨(R Z164 u36 36),Z3873,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1136 88),Z4883,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2192 44),(R Z5986 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2989,(R Z7513 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z380,Z4235,Z380,Z380⟩,⟨Z1328,Z5301,Z1328,Z1328⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6368,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3200,(R (R Z7710 u92 92) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4452,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5490,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2603 113),(R Z6672 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,Z4782,Z997,Z997⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5699,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2841,(R Z7242 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z221 65),Z3947,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1180 88),(R Z5197 u96 96),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2241,(R Z6026 u64 64),Z2241,Z2241⟩,⟨(R u63 Z3016 63),Z7534,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4290,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1360,Z5348,Z1360,Z1360⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3313 u96 96) u127 127),Z7784,(R (R Z3313 u96 96) u127 127),(R (R Z3313 u96 96) u127 127)⟩⟩,⟨⟨(R u80 Z757 80),Z4504,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5515,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2652 u36 36),(R Z6805 u64 64),(R Z2652 u36 36),(R Z2652 u36 36)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z4809,Z1031,Z1031⟩,⟨(R (R (R Z2052 u36 36) u38 38) u39 39),(R Z5745 u96 96),(R (R (R Z2052 u36 36) u38 38) u39 39),(R (R (R Z2052 u36 36) u38 38) u39 39)⟩,⟨Z2893,Z7314,Z2893,Z2893⟩⟩,⟨⟨(R u102 Z292 102),Z4023,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u88 Z1243 88),Z5228,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 Z2316 109),Z6148,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3051 u127 127),(R Z7565 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z512,Z4349,Z512,Z512⟩,⟨Z1401,Z5410,Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R Z6518 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4543 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z5539 u96 96),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u100 Z2674 100),(R Z6958 u64 64),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z4834,Z1095,Z1095⟩,⟨(R u44 Z2151 44),Z5855,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2964,(R Z7371 u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u103 Z336 103),Z4194,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6250 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3099 u108 108),(R Z7610 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u76 Z545 76),Z4403,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1424,Z5441,Z1424,Z1424⟩,⟨(R u113 Z2555 113),(R Z6572 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3388⟩,⟨⟨Z927,Z4666,Z927,Z927⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5594,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2763 102),(R Z7096 u92 92),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z4724,Z979,Z979⟩,⟨(R u100 Z1848 100),(R Z5657 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2794,Z7206,Z2794,Z2794⟩⟩,⟨⟨(R u76 Z175 76),Z3877,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1148,Z4887,Z1148,Z1148⟩,⟨(R u44 Z2199 44),Z5994,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2993,(R Z7519 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u88 Z385 88),Z4244,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1333,Z5307,Z1333,Z1333⟩,⟨(R u80 Z2477 80),Z6382,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3208,(R (R Z7722 u64 64) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4464,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1494 93),Z5495,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2613 113),Z6684,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,Z4793,Z1004,Z1004⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5705,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7262,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z247,Z3986,Z247,Z247⟩,⟨(R u88 Z1184 88),Z5209,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z2254 44),Z6068,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3028,(R Z7540 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R u14 Z466 14),Z4295,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1368,Z5358,Z1368,Z1368⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R Z7805 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4526 u96 96),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5519,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u100 Z2660 100),Z6812,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4814,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),Z5838,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7321 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z303,Z4027,Z303,Z303⟩,⟨(R u88 Z1250 88),Z5232,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3056,(R Z7583 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z530,Z4354,Z530,Z530⟩,⟨(R Z1407 u92 92),Z5424,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2528 49),(R Z6526 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3351⟩,⟨⟨Z900,Z4649,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5568,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7045 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z4842,Z1114,Z1114⟩,⟨Z2170,Z5864,Z2170,Z2170⟩,⟨Z2973,Z7385,Z2973,Z2973⟩⟩,⟨⟨Z343,Z4204,Z343,Z343⟩,⟨Z1304,(R Z5263 u96 96),Z1304,Z1304⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6270,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7622 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z550,Z4414,Z550,Z550⟩,⟨(R Z1437 u12 12),Z5449,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2575,Z6588,Z2575,Z2575⟩,Z3412⟩,⟨⟨Z933,Z4675,Z933,Z933⟩,⟨(R u102 Z1755 102),(R Z5604 u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2770 102),(R Z7126 u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z4771,Z984,Z984⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5661 u96 96),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2810 u39 39),Z7213,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3881,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1167,Z4892,Z1167,Z1167⟩,⟨Z2231,Z6008,Z2231,Z2231⟩,⟨Z2997,(R Z7523 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4254,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨(R u49 Z2493 49),(R Z6408 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7729 u64 64) u92 92),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4490,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1498 93),Z5500,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1011 u24 24),Z4797,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z2023 103),(R Z5735 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2871,(R (R Z7271 u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u14 Z261 14),Z3997,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u88 Z1228 88),Z5216,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6084,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3035,(R Z7544 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R Z483 u12 12),Z4306,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1375,(R Z5370 u96 96),Z1375,Z1375⟩,⟨(R u113 Z2515 113),(R Z6496 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z7835,Z3321,Z3321⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z4531 u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5527,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2665,(R (R Z6838 u64 64) u92 92),Z2665,Z2665⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1057 29),Z4821,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z2116 109),Z5843,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),Z7327,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z317,Z4032,Z317,Z317⟩,⟨Z1254,Z5241,Z1254,Z1254⟩,⟨Z2329,(R Z6192 u92 92),Z2329,Z2329⟩,⟨(R u44 Z3066 44),(R (R Z7587 u64 64) u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z536 u12 12),Z4362,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1411 u92 92),Z5428,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2532 49),Z6536,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3359⟩,⟨⟨Z906,Z4655,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5574,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2736,(R Z7084 u92 92),Z2736,Z2736⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3852,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1119 u24 24),Z4846,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨Z2979,Z7492,Z2979,Z2979⟩⟩,⟨⟨Z347,(R Z4211 u96 96),Z347,Z347⟩,⟨Z1311,Z5292,Z1311,Z1311⟩,⟨(R u45 Z2386 45),Z6288,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7697 u92 92) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,Z4441,Z556,Z556⟩,⟨(R u29 Z1477 29),(R Z5457 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2579 49),(R Z6608 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3422⟩,⟨⟨Z943,Z4684,Z943,Z943⟩,⟨(R (R Z1788 u36 36) u39 39),Z5633,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u102 Z2774 102),(R Z7146 u104 104),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z957,Z4699,Z957,Z957⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5639,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u102 Z2779 102),Z7174,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z153,Z3861,Z153,Z153⟩,⟨(R u88 Z1133 88),(R Z4855 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2186 u108 108),Z5974,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2986,Z7499,Z2986,Z2986⟩⟩,⟨⟨Z366,Z4231,Z366,Z366⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6360 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3183 u61 61),(R (R Z7706 u92 92) u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4449,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1487 93),(R Z5462 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2590 49),Z6660,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3730,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,Z4779,Z991,Z991⟩,⟨(R u102 Z1967 102),Z5693,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u103 Z2832 103),Z7221,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1175 88),Z4899,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2238 u108 108),Z6018,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3009,(R Z7530 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z441 65),(R Z4270 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1357 u92 92),Z5338,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2499 49),(R Z6418 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3304,(R Z7770 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4498,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5509,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2649 u36 36),(R Z6795 u92 92),(R Z2649 u36 36),(R Z2649 u36 36)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1022 88),Z4806,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5741 u96 96),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u88 Z2881 88),Z7310,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4007 u96 96),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u88 Z1237 88),Z5222,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6136,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R Z3048 u127 127),Z7559,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u76 Z501 76),Z4341,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1383 u31 31),Z5403,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u113 Z2521 113),(R Z6512 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4538 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R Z5536 u96 96),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u100 Z2671 100),(R Z6948 u92 92),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),Z4831,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨Z2958,(R Z7362 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u103 Z330 103),Z4041,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1278,(R Z5247 u96 96),Z1278,Z1278⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6238,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3080,(R Z7607 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z542 76),Z4394,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1418,Z5438,Z1418,Z1418⟩,⟨(R u113 Z2552 113),Z6552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3382⟩,⟨⟨Z923,Z4662,Z923,Z923⟩,⟨(R (R Z1735 u36 36) u38 38),Z5582,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2755 u38 38),Z7092,(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z967,Z4710,Z967,Z967⟩,⟨(R u103 Z1809 103),Z5647,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u63 Z2789 63),Z7202,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3874,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1137 88),Z4884,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2193 44),(R Z5988 u92 92),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2990,(R (R Z7514 u92 92) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z381 80),Z4241,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1329,Z5303,Z1329,Z1329⟩,⟨Z2435,(R Z6370 u104 104),Z2435,Z2435⟩,⟨Z3205,(R (R (R Z7711 u64 64) u92 92) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4458,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5491,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2604 113),Z6674,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z998,Z4784,Z998,Z998⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5700,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨Z2843,(R (R Z7247 u64 64) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z226 65),Z3963,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1181 88),Z5202,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2243 44),(R Z6028 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3017 63),Z7536,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z455,Z4292,Z455,Z455⟩,⟨Z1362,Z5349,Z1362,Z1362⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3314 u96 96) u127 127),Z7789,(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨(R u80 Z758 80),Z4506,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),Z5516,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2653 u36 36),(R Z6807 u92 92),(R Z2653 u36 36),(R Z2653 u36 36)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1034 88),Z4810,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u39 39),(R Z5747 u96 96),(R (R (R Z2053 u36 36) u38 38) u39 39),(R (R (R Z2053 u36 36) u38 38) u39 39)⟩,⟨(R u49 Z2895 49),Z7315,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4024,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1246 88),Z5229,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 Z2317 109),Z6150,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R Z7579 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z524,Z4350,Z524,Z524⟩,⟨Z1403,Z5415,Z1403,Z1403⟩,⟨(R u49 Z2525 49),(R Z6520 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4546 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z5540 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2676,(R (R Z6991 u64 64) u92 92),Z2676,Z2676⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,Z4835,Z1101,Z1101⟩,⟨(R u44 Z2152 44),Z5858,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2965,(R Z7372 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z340,Z4195,Z340,Z340⟩,⟨(R u93 Z1292 93),Z5256,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2358 109),(R Z6252 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3100 u92 92),(R (R Z7611 u64 64) u104 104),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u76 Z546 76),Z4404,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1426,(R Z5443 u96 96),Z1426,Z1426⟩,⟨(R u113 Z2556 113),Z6580,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3390⟩,⟨⟨Z930,Z4668,Z930,Z930⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5601 u96 96),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2764,(R Z7099 u104 104),Z2764,Z2764⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z4768,Z980,Z980⟩,⟨(R u100 Z1854 100),(R Z5658 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2796 63),(R Z7207 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3878,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1160,Z4889,Z1160,Z1160⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨Z2994,(R Z7520 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4246,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1341,Z5308,Z1341,Z1341⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6398 u64 64),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3209,(R Z7724 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4470 u96 96),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),Z5496,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2614 113),Z6696,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z4794,Z1005,Z1005⟩,⟨(R u103 Z2020 103),(R Z5732 u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2867,(R Z7266 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u14 Z249 14),Z3989,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1186,Z5210,Z1186,Z1186⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6078,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3029,(R Z7541 u104 104),Z3029,Z3029⟩⟩,⟨⟨(R u14 Z476 14),Z4296,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1369,Z5359,Z1369,Z1369⟩,⟨(R u113 Z2512 113),Z6444,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,(R Z7806 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4527 u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5521 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u100 Z2662 100),(R Z6817 u64 64),(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3521⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨(R u29 Z1050 29),(R Z4815 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z2096 45),Z5839,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2927 113),Z7323,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z305,Z4028,Z305,Z305⟩,⟨(R (R u88 Z1251 88) u96 96),Z5233,(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨(R u109 Z2323 109),Z6182,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u44 Z3060 44),(R Z7584 u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z531,Z4357,Z531,Z531⟩,⟨(R Z1408 u92 92),Z5425,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2529 49),(R Z6528 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3352⟩,⟨⟨Z901,Z4650,Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5569,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),Z7054,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),Z4843,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2171,Z5866,Z2171,Z2171⟩,⟨Z2975,Z7390,Z2975,Z2975⟩⟩,⟨⟨(R u103 Z344 103),Z4206,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,(R Z5264 u96 96),Z1307,Z1307⟩,⟨Z2382,Z6272,Z2382,Z2382⟩,⟨(R (R Z3104 u92 92) u108 108),Z7625,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z551,Z4422,Z551,Z551⟩,⟨(R Z1439 u12 12),Z5450,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3413⟩,⟨⟨Z934,Z4680,Z934,Z934⟩,⟨(R u102 Z1756 102),(R Z5605 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2771,(R (R Z7127 u64 64) u92 92),Z2771,Z2771⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z4772,Z985,Z985⟩,⟨(R (R u100 Z1867 100) u104 104),Z5688,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u103 Z2816 103),(R Z7214 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u76 Z184 76),Z3882,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4894,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2232,Z6010,Z2232,Z2232⟩,⟨Z2998,Z7525,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z408 1),Z4257,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z5325,Z1353,Z1353⟩,⟨(R u49 Z2494 49),Z6410,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7730 u92 92),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,Z4492,Z724,Z724⟩,⟨(R u93 Z1499 93),Z5501,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2626,(R Z6753 u92 92),Z2626,Z2626⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1015 u24 24),Z4799,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z5736 u96 96),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u88 Z2873 88),Z7280,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u14 Z264 14),Z3998,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u88 Z1230 88),Z5217,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6096,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨Z3041,(R (R Z7545 u64 64) u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z488 76),Z4308,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1376,(R Z5371 u96 96),Z1376,Z1376⟩,⟨(R u113 Z2516 113),(R Z6498 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3323,Z7840,Z3323,Z3323⟩⟩,⟨⟨Z830,(R Z4533 u96 96),Z830,Z830⟩,⟨(R u93 Z1590 93),Z5528,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u100 Z2666 100),(R Z6873 u64 64),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1065,Z4822,Z1065,Z1065⟩,⟨(R u109 Z2121 109),Z5844,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z7345 u92 92) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4033,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1255 29),Z5242,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2330 45),(R Z6204 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R Z7589 u104 104),Z3067,Z3067⟩⟩,⟨⟨(R Z537 u12 12),Z4369,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1412,Z5429,Z1412,Z1412⟩,⟨Z2548,(R Z6538 u104 104),Z2548,Z2548⟩,Z3372⟩,⟨⟨Z907,Z4656,Z907,Z907⟩,⟨Z1712,Z5575,Z1712,Z1712⟩,⟨Z2743,Z7085,Z2743,Z2743⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),Z4847,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2182,Z5960,Z2182,Z2182⟩,⟨Z2982,(R Z7493 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z353,Z4226,Z353,Z353⟩,⟨Z1315,Z5293,Z1315,Z1315⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6292 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3158,(R Z7699 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z557,Z4442,Z557,Z557⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5458 u96 96),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u49 Z2586 49),(R Z6610 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3424⟩,⟨⟨Z944,Z4686,Z944,Z944⟩,⟨(R Z1789 u36 36),Z5634,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2775,(R Z7148 u104 104),Z2775,Z2775⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36628 ok36628)
