import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s24648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228676692) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 9298113871936450363438) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886871749) (lf 8781587017975575740452) (lf 130305886871749) (lf 130305886871749)) (lf 1657385143260479568)) (node (node (lf 40133852274697) (lf 7527055287578597376016) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 140751448268880) (lf 16040452263) (lf 16040452263)) (node (lf 8929188018558074372242) (lf 9076734941847163109446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17249001711)) (node (node (lf 44531361898505) (lf 963853888912998424) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 7231862344203410636812) (lf 35737953558581) (lf 35737953558581)) (lf 6510321741) (lf 3457327)) (node (node (lf 118209782145171) (lf 14362001480) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 8707745989688981749780) (lf 12819226783) (lf 12819226783)) (lf 16443613413) (lf 3195235))) (node (node (node (lf 1335443) (lf 1135014320024813612) (lf 1335443) (lf 1335443)) (node (lf 1368229) (lf 963870381587365942) (lf 1368229) (lf 1368229)) (node (lf 8707854109071898083468) (lf 9002947947960004640806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852433461)) (node (node (lf 2885804043) (lf 86871619387416) (lf 2885804043) (lf 2885804043)) (node (lf 105564794618000) (lf 6789068426640514777096) (lf 105564794618000) (lf 105564794618000)) (node (lf 134704470204565) (lf 1153055658985029712) (lf 134704470204565) (lf 134704470204565)) (lf 3219847)) (node (node (lf 1204243) (lf 95669054717996) (lf 1204243) (lf 1204243)) (node (lf 106115288703129) (lf 7674521152677973508110) (lf 106115288703129) (lf 106115288703129)) (lf 6375989279) (lf 3506497)) (node (node (lf 1677893641) (lf 138552827412566) (lf 1677893641) (lf 1677893641)) (node (lf 1728707) (lf 6125057705276382412822) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 3473785))) (node (node (node (lf 13221568645) (lf 1135019269370642508) (lf 13221568645) (lf 13221568645)) (node (lf 1908873) (lf 698136016963354636) (lf 1908873) (lf 1908873)) (node (lf 44535523156041) (lf 8781587028970692018232) (lf 44535523156041) (lf 44535523156041)) (lf 7986798647)) (node (node (lf 918813498284261508) (lf 7526983234382605828120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 1153022668803866632) (lf 134702322573477) (lf 134702322573477)) (lf 16577650839) (lf 3244301)) (node (node (lf 10182981059645284720644) (lf 11677581358) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564851) (lf 7674737325460087685134) (lf 1564851) (lf 1564851)) (lf 1153045214564942032) (lf 3391821)) (node (node (lf 1269907) (lf 963857187447881758) (lf 1269907) (lf 1269907)) (node (lf 98531217821732469624815622) (lf 8707754997987748134934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726059) (lf 783715955024183312))) (node (node (node (lf 2617434119) (lf 9664266256) (lf 2617434119) (lf 2617434119)) (node (lf 11611234445) (lf 1062940781927301158) (lf 11611234445) (lf 11611234445)) (node (lf 6510223433) (lf 8707800059272789360708) (lf 6510223433) (lf 6510223433)) (lf 206716105719864)) (node (node (lf 87420906365067) (lf 810731500642664472) (lf 87420906365067) (lf 87420906365067)) (node (lf 93694038668630720082395158) (lf 8781587002582412951560) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 778323) (lf 3195173)) (node (node (lf 47832447000599) (lf 112162400469046) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 8559964871516177481748) (lf 12685058221) (lf 12685058221)) (lf 1990851) (lf 3490135)) (node (node (lf 6509813777) (lf 864786790799114286) (lf 6509813777) (lf 6509813777)) (node (lf 57729796874249) (lf 8560036937906308562980) (lf 57729796874249) (lf 57729796874249)) (lf 1135037413930598604) (lf 12080144436)))) (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 8264961099116549947444) (lf 12148056197) (lf 12148056197)) (node (lf 114912724033677) (lf 8707908128071660404772) (lf 114912724033677) (lf 114912724033677)) (lf 1990771)) (node (node (lf 9740205143286557491204) (lf 7084369458605781860368) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384938639) (lf 1071986464089030764) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 9076861042636729712710) (lf 64327135043605) (lf 64327135043605)) (lf 140753999085790)) (node (node (lf 5435957261) (lf 94568603549726) (lf 5435957261) (lf 5435957261)) (node (lf 3825655833) (lf 7674674273965792755724) (lf 3825655833) (lf 3825655833)) (lf 8389369933) (lf 3424567)) (node (node (lf 7895918115861830975622) (lf 116561923440716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441187619047702584) (lf 8707754996888236507156) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547813) (lf 3408241))) (node (node (node (lf 1409359877) (lf 1135007169977540662) (lf 1409359877) (lf 1409359877)) (node (lf 1368201) (lf 9298113881832055013440) (lf 1368201) (lf 1368201)) (node (lf 61028197556295) (lf 1153049059096592422) (lf 61028197556295) (lf 61028197556295)) (lf 134706483601589)) (node (node (lf 13624270987) (lf 100065759117336) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 7674521149379438624776) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 1153051262549065832) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3416479)) (node (node (lf 10134659219) (lf 11543314476) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 7305649321597894688782) (lf 516157) (lf 516157)) (lf 1827031) (lf 3195205)) (node (node (lf 84122774184073) (lf 9297933719155262193694) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 7674584207470803320854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911047) (lf 3219847))) (node (node (node (lf 11074183301) (lf 6715299469142098378768) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 140747891376140) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 1153049060304551992) (lf 53331750412361) (lf 53331750412361)) (lf 16577880279)) (node (node (lf 918828891648401540) (lf 9297933715856727310360) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6936804533563976614036) (lf 8707745983091911983112) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14430150809) (lf 3244303)) (node (node (lf 99516071190661) (lf 138550143057966) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466523) (lf 8707800029585975410702) (lf 1466523) (lf 1466523)) (lf 1892581) (lf 3359055)) (node (node (lf 4228112399) (lf 7527082324569524437036) (lf 4228112399) (lf 4228112399)) (node (lf 126457193447558) (lf 9076734915458884042774) (lf 126457193447558) (lf 126457193447558)) (lf 1941613) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (node (lf 12684992653) (lf 891820488761327684) (lf 12684992653) (lf 12684992653)) (node (lf 123709085556881) (lf 8707908145663846449220) (lf 123709085556881) (lf 123709085556881)) (lf 14020088513050675347548)) (node (node (lf 96217938911367) (lf 9297969744653746339864) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 8707908112678497615880) (lf 135802102669463) (lf 135802102669463)) (lf 1827037) (lf 3162407)) (node (node (lf 84023517438318590189256710) (lf 123157516910646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592311) (lf 7231862348601457147924) (lf 4362592311) (lf 4362592311)) (lf 7315726437) (lf 3440987)) (node (node (lf 6510092313) (lf 7896071250339426730030) (lf 6510092313) (lf 6510092313)) (node (lf 5302231115) (lf 8781478931584518651940) (lf 5302231115) (lf 5302231115)) (lf 1135037413527748780) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 16912449603) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109418018) (lf 8265006135112823734324) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121509793800333) (lf 7674674288259443916838) (lf 121509793800333) (lf 121509793800333)) (lf 16443662515)) (node (node (lf 9731907719) (lf 8265006115321614434320) (lf 9731907719) (lf 9731907719)) (node (lf 11745468561) (lf 1108015258960576620) (lf 11745468561) (lf 11745468561)) (node (lf 16443416787) (lf 8707908152260916215888) (lf 16443416787) (lf 16443416787)) (lf 135255903944894)) (node (node (lf 114908697059469) (lf 105563719991326) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362543129) (lf 1153035863212032012) (lf 4362543129) (lf 4362543129)) (lf 14832804045) (lf 3391803)) (node (node (lf 7896026205551422750854) (lf 14227767374) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231151800) (lf 9002947938064399990804) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274567) (lf 3506545))) (node (node (node (lf 2483134469) (lf 1008913531800387648) (lf 2483134469) (lf 2483134469)) (node (lf 1515685) (lf 138546787237960) (lf 1515685) (lf 1515685)) (node (lf 61028197523471) (lf 8560172056890246201400) (lf 61028197523471) (lf 61028197523471)) (lf 134705544077493)) (node (node (lf 42334217707533) (lf 10201186328) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579237) (lf 1153011673687425032) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248573974) (lf 9076897092324469669996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3383707)) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 8781388847497343172622) (lf 516123) (lf 516123)) (lf 6510338129) (lf 3211591)) (node (node (lf 12416393367) (lf 810734799580200990) (lf 12416393367) (lf 12416393367)) (node (lf 125907840311429) (lf 1153022669743390742) (lf 125907840311429) (lf 125907840311429)) (lf 15503777959) (lf 3441021))) (node (node (node (lf 1105927) (lf 684626313432203280) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 140747891441684) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412305) (lf 1153055657374416952) (lf 53331750412305) (lf 53331750412305)) (lf 16577650871)) (node (node (lf 43433863553039) (lf 7527055291976643887128) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857884217955877012) (lf 7674737322161552801800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123159665344664) (lf 3162391)) (node (node (lf 810731505810817156) (lf 112162266251316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362575917) (lf 8707908115977032499214) (lf 4362575917) (lf 4362575917)) (lf 1876131) (lf 3539279)) (node (node (lf 855771350710796430) (lf 7822284272944942678060) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259987013) (lf 9076861016248450646038) (lf 57729259987013) (lf 57729259987013)) (lf 8389501005) (lf 10940039198))) (node (node (node (lf 11208351879) (lf 6715326490739862650896) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 140750642700356) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329734800) (lf 9076861041537218084932) (lf 123159329734800) (lf 123159329734800)) (lf 141304224719085)) (node (node (lf 783713206245908618) (lf 864774696171208728) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968320663) (lf 9003074032256896827400) (lf 135801968320663) (lf 135801968320663)) (lf 1827027) (lf 3309863)) (node (node (lf 100615582834835) (lf 12885540928) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309023) (lf 8560036929110215540756) (lf 4228309023) (lf 4228309023)) (lf 7315693605) (lf 3318163)) (node (node (lf 1297089473536000016) (lf 1135002771931070510) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1679437) (lf 1153029267752779812) (lf 1679437) (lf 1679437)) (lf 16040943791) (lf 1597512)))) (node (node (node (node (lf 1597575) (lf 1134993975838007326) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 1008905279020580916) (lf 12282355879) (lf 12282355879)) (node (lf 8117504253868195217548) (lf 7674737338654227218470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1108019665060905138)) (node (node (lf 10268844169) (lf 9298077826646756917264) (lf 10268844169) (lf 10268844169)) (node (lf 1581229) (lf 8707493781512778776584) (lf 1581229) (lf 1581229)) (node (lf 14832803989) (lf 9003074071839315427408) (lf 14832803989) (lf 14832803989)) (lf 141304224555201)) (node (node (lf 9731940489) (lf 116558836432926) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 1153051256375050252) (lf 12953526455) (lf 12953526455)) (lf 6510338127) (lf 3375425)) (node (node (lf 31337759301653) (lf 117661971955796) (lf 31337759301653) (lf 31337759301653)) (node (lf 680003) (lf 1153049057888632852) (lf 680003) (lf 680003)) (lf 7986798663) (lf 3375481))) (node (node (node (lf 4630814725) (lf 5235081283) (lf 4630814725) (lf 4630814725)) (node (lf 15637880997) (lf 129752774959212) (lf 15637880997) (lf 15637880997)) (node (lf 100949364644900102929465358) (lf 8781541992974418231352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1103514964915290292)) (node (node (lf 112709673787525) (lf 138548666662936) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 7231952413996934955016) (lf 31339638464533) (lf 31339638464533)) (lf 14967038151) (lf 3293449)) (node (node (lf 46732801122323) (lf 100067235512366) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564861) (lf 7305739393590442262542) (lf 1564861) (lf 1564861)) (lf 17248821471) (lf 3375433)) (node (node (lf 828746454143238280) (lf 86866653675550) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026937276495052932) (lf 8707745990788493377558) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1925227) (lf 3383707))) (node (node (node (lf 4764803079) (lf 95667175669776) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 936838887815544859) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388905489) (lf 9002902928456405270596) (lf 44535388905489) (lf 44535388905489)) (lf 7986815033)) (node (node (lf 43433863667727) (lf 8264925054926368129048) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 9076689871766028861448) (lf 31339772698647) (lf 31339772698647)) (lf 778333) (lf 3490079)) (node (node (lf 954862087049461892) (lf 123157382692916) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107757) (lf 1153051256509267982) (lf 8389107757) (lf 8389107757)) (lf 1892515) (lf 3359063)) (node (node (lf 2080579601) (lf 819750794525327406) (lf 2080579601) (lf 2080579601)) (node (lf 57729259986953) (lf 1153056754604359702) (lf 57729259986953) (lf 57729259986953)) (lf 139104127639757) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 8264852992934283558928) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 140750777180230) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309199059) (lf 8560226107782356140102) (lf 16309199059) (lf 16309199059)) (lf 1153060609204256956)) (node (node (lf 9346855575561) (lf 83568118792216) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 1153055654153191432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1663131) (lf 3457325)) (node (node (lf 100615582834823) (lf 138551351017536) (lf 100615582834823) (lf 100615582834823)) (node (lf 1581247) (lf 1153022669609173012) (lf 1581247) (lf 1581247)) (lf 15906709733) (lf 3473761)) (node (node (lf 1368227) (lf 954858784151945262) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 9002902910864219226148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449944145) (lf 639043))))) (node (node (node (node (node (lf 155653) (lf 14362632278) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 8265105211006091182126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 9002947946860493013028) (lf 112713566560397) (lf 112713566560397)) (lf 202317522370640)) (node (node (lf 9739988966106397196292) (lf 810727102998806544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226767) (lf 1062977065811017832) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 1153035867104346182) (lf 1744981) (lf 1744981)) (lf 17249001695)) (node (node (lf 5435957263) (lf 1008889885857792024) (lf 5435957263) (lf 5435957263)) (node (lf 3825655861) (lf 7305649320498383061004) (lf 3825655861) (lf 3825655861)) (lf 8389402717) (lf 3506479)) (node (node (lf 100615985488007) (lf 15033172040) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564847) (lf 1153029266679037972) (lf 1564847) (lf 1564847)) (lf 15906676933) (lf 3342691))) (node (node (node (lf 7158066364012550996100) (lf 864786796906020910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 1135007169977581622) (lf 12416508069) (lf 12416508069)) (node (lf 61028331806791) (lf 9076734924254977064998) (lf 61028331806791) (lf 61028331806791)) (lf 68727329169461)) (node (node (lf 9597722763) (lf 94568200896536) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8707529810309797806088) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1153056758496673872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (node (lf 12416622745) (lf 6125057700878335901710) (lf 12416622745) (lf 12416622745)) (lf 15101321431) (lf 3522881)) (node (node (lf 3825410069) (lf 138553498501216) (lf 3825410069) (lf 3825410069)) (node (lf 1613893) (lf 6789140491931134230550) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3506553))) (node (node (node (lf 10000375941) (lf 83572547584016) (lf 10000375941) (lf 10000375941)) (node (lf 15637880969) (lf 738675560435449868) (lf 15637880969) (lf 15637880969)) (node (lf 53331750412365) (lf 9002947957855609290808) (lf 53331750412365) (lf 53331750412365)) (lf 7986667575)) (node (node (lf 7527046280383705464964) (lf 711652309242986520) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973625493) (lf 7305793433487435923464) (lf 101716973625493) (lf 101716973625493)) (lf 135804116164759) (lf 3260685)) (node (node (lf 99516071190675) (lf 116559910174766) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564843) (lf 9002902898769591320590) (lf 1564843) (lf 1564843)) (lf 843877) (lf 3440973)) (node (node (lf 1269899) (lf 9298113863140357341214) (lf 1269899) (lf 1269899)) (node (lf 98531217821735768159698950) (lf 1153030366324899862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040943819) (lf 89619861930000))) (node (node (node (lf 4764917767) (lf 112159850332176) (lf 4764917767) (lf 4764917767)) (node (lf 15906218155) (lf 140748629696550) (lf 15906218155) (lf 15906218155)) (node (lf 53331750363153) (lf 9002947964452679057476) (lf 53331750363153) (lf 53331750363153)) (lf 206715971502136)) (node (node (lf 87420906365063) (lf 7527082313574408159256) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407855638) (lf 9002947931467330224136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778315) (lf 3260709)) (node (node (lf 30238650327059) (lf 12214452278) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091061) (lf 8707538824106122330132) (lf 16980091061) (lf 16980091061)) (lf 1990819) (lf 3539287)) (node (node (lf 6510092319) (lf 7527136368864564609070) (lf 6510092319) (lf 6510092319)) (node (lf 12101532530700077023300) (lf 7305739405685070168100) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1135037413930598572) (lf 12215148598)))) (node (node (node (node (lf 1138821) (lf 15033172035) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 9297978767246163886132) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301325) (lf 9003056033251550101540) (lf 121510062301325) (lf 121510062301325)) (lf 7986913395)) (node (node (lf 9740205143287027277830) (lf 819734301850910736) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8781505959233624260750) (lf 1099008061853302892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879364) (lf 1153051260267364422) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 140753999085758)) (node (node (lf 5435957257) (lf 95668115193886) (lf 5435957257) (lf 5435957257)) (node (lf 35737953542169) (lf 1153030365653811212) (lf 35737953542169) (lf 35737953542169)) (lf 15101305045) (lf 3506487)) (node (node (lf 7896026205551489900690) (lf 117661435084876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17248559295) (lf 1153030366190682132) (lf 17248559295) (lf 17248559295)) (lf 15369543845) (lf 3441009))) (node (node (node (lf 2483101701) (lf 105564055601216) (lf 2483101701) (lf 2483101701)) (node (lf 1908903) (lf 112155421147208) (lf 1908903) (lf 1908903)) (node (lf 43435743043599) (lf 9076861025044543668262) (lf 43435743043599) (lf 43435743043599)) (lf 139104664461525)) (node (node (lf 7453250302387237781643) (lf 105563317338136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 8707538817509052563464) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 1153052362060709992) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3449251)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 7674584203072756809742) (lf 499763) (lf 499763)) (lf 14967038111) (lf 3293509)) (node (node (lf 101715094462613) (lf 7895990176750040891422) (lf 101715094462613) (lf 101715094462613)) (node (lf 97926681115941660810297348) (lf 8560027923010472411158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911015) (lf 3375485))) (node (node (node (lf 13221666949) (lf 7084234350616960499728) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 1062934733740933134) (lf 11745468587) (lf 11745468587)) (node (lf 5436465225) (lf 9076861034940148318264) (lf 5436465225) (lf 5436465225)) (lf 16577880247)) (node (node (lf 1171471) (lf 6715398552731947221016) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 9002893888271801679880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101255833) (lf 3260687)) (node (node (lf 117108257235077) (lf 100067638165556) (lf 117108257235077) (lf 117108257235077)) (node (lf 1400987) (lf 8781587005880947834894) (lf 1400987) (lf 1400987)) (lf 1925349) (lf 3440975)) (node (node (lf 86441664369572064459407374) (lf 9297969755648862617644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035945575395639430) (lf 1153035863883120662) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315742797) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 936856485035114564) (lf 15906218125) (lf 15906218125)) (node (lf 14027423888) (lf 9076843027138708570180) (lf 14027423888) (lf 14027423888)) (lf 14020088513050675347516)) (node (node (lf 6420178585566483398790) (lf 7084369463003828371480) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968418983) (lf 9076842994153359736840) (lf 135801968418983) (lf 135801968418983)) (lf 1810643) (lf 3211559)) (node (node (lf 84023517546404981246148614) (lf 138550679928886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592303) (lf 7305649324896429572116) (lf 4362592303) (lf 4362592303)) (lf 7852597349) (lf 3473755)) (node (node (lf 6510092305) (lf 954858784151896110) (lf 6510092305) (lf 6510092305)) (node (lf 15772262603) (lf 7305793448880598712356) (lf 15772262603) (lf 15772262603)) (lf 1957999) (lf 13087801408)))) (node (node (node (node (lf 1138823) (lf 16913031292) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 9298023803242437673012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886822541) (lf 1153022670817132582) (lf 130305886822541) (lf 130305886822541)) (lf 16577880275)) (node (node (lf 10268778631) (lf 918813493921644560) (lf 10268778631) (lf 10268778631)) (node (lf 1581231) (lf 140753327317100) (lf 1581231) (lf 1581231)) (node (lf 14295916693) (lf 9076843033735778336848) (lf 14295916693) (lf 14295916693)) (lf 17249050849)) (node (node (lf 9731956873) (lf 10603790366) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719541) (lf 8707908114877520871436) (lf 106115288719541) (lf 106115288719541)) (lf 16980353237) (lf 3473723)) (node (node (lf 1253401) (lf 14362001486) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 1153035863748902932) (lf 565315) (lf 565315)) (lf 7047274535) (lf 3539313))) (node (node (node (lf 4630618117) (lf 1135012670153392192) (lf 4630618117) (lf 4630618117)) (node (lf 1351817) (lf 1135019264605536332) (lf 1351817) (lf 1351817)) (node (lf 100949364644900102929465414) (lf 1153029269094957112) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135041812513980628)) (node (node (lf 9887652990688889487364) (lf 116558433779736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864371) (lf 7674593206973476683784) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134471) (lf 1153055660864077932) (lf 14430134471) (lf 14430134471)) (lf 3178761)) (node (node (lf 14161436819) (lf 123156845821996) (lf 14161436819) (lf 14161436819)) (node (lf 417835) (lf 9002749776382260445198) (lf 417835) (lf 417835)) (lf 6510321745) (lf 3260743)) (node (node (lf 10268876937) (lf 7822230222052832739358) (lf 10268876937) (lf 10268876937)) (node (lf 1026937276964839618) (lf 7305793441184017317910) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1908841) (lf 3473789))) (node (node (node (lf 1006706695) (lf 9297843639466133225488) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 1062934734277804054) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465169) (lf 7674737355146901635140) (lf 5436465169) (lf 5436465169)) (lf 1112522164304265398)) (node (node (lf 25840603750411) (lf 783709903281045528) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424645268) (lf 8560181037701221892104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14363033752) (lf 3277079)) (node (node (lf 954846693886673028) (lf 12080234548) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389140541) (lf 1153049057485979662) (lf 8389140541) (lf 8389140541)) (lf 1925351) (lf 3391829)) (node (node (lf 999886538786652302) (lf 1135001672419442732) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 40136939708425) (lf 1153051257046138902) (lf 40136939708425) (lf 40136939708425)) (lf 8389500973) (lf 10603749406))) (node (node (node (lf 13355835527) (lf 711647910793822224) (lf 13355835527) (lf 13355835527)) (node (lf 34637770711055) (lf 936857584546742342) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1153051260133146692) (lf 1728595) (lf 1728595)) (lf 141304224653533)) (node (node (lf 783713206245908614) (lf 7527136356769936703512) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7010591510958326464662) (lf 9076861008551869251592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827019) (lf 3326247)) (node (node (lf 87421443301511) (lf 116561118134336) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228243487) (lf 7674674278363839266836) (lf 4228243487) (lf 4228243487)) (lf 7852564549) (lf 3375457)) (node (node (lf 303139) (lf 918829986730311726) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 7674737337554715590692) (lf 44535388921925) (lf 44535388921925)) (lf 16040911023) (lf 13690830915)))) (node (node (node (node (lf 1204363) (lf 864785697394393132) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 7896161325630509187124) (lf 12282290311) (lf 12282290311)) (node (lf 8707800064226900869260) (lf 1153030367398641702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007157)) (node (node (lf 684626317392527492) (lf 954842291477528592) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417361) (lf 8559928836122088685576) (lf 1417361) (lf 1417361)) (node (lf 16443416773) (lf 9076861048134287851600) (lf 16443416773) (lf 16443416773)) (lf 141304157438144)) (node (node (lf 14026940557) (lf 117658348077086) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719513) (lf 6051198666989325418510) (lf 106115288719513) (lf 106115288719513)) (lf 6510338079) (lf 3408193)) (node (node (lf 1677910025) (lf 123159530176596) (lf 1677910025) (lf 1677910025)) (node (lf 1614019) (lf 9076861015148939018260) (lf 1614019) (lf 1614019)) (lf 7986798631) (lf 3408249))) (node (node (node (lf 9463472261) (lf 13086867528) (lf 9463472261) (lf 9463472261)) (node (lf 15637717129) (lf 1044920334828765192) (lf 15637717129) (lf 15637717129)) (node (lf 100949364644900102929432590) (lf 1153030368606601272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135041811574325428)) (node (node (lf 112711552868493) (lf 6420178589958019465240) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 7305739390291907379208) (lf 64325255864357) (lf 64325255864357)) (lf 14967038103) (lf 3326217)) (node (node (lf 46732801155093) (lf 105564793733166) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548467) (lf 7674674275065304383502) (lf 1548467) (lf 1548467)) (lf 15101305041) (lf 3408201)) (node (node (lf 1269787) (lf 963857187447832606) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1153029266813255702) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 10939924496))) (node (node (node (lf 1543626759) (lf 98965710602256) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 936838892849070116) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 9076689904751377694788) (lf 6510223437) (lf 6510223437)) (lf 7852597305)) (node (node (lf 81604190059559036492267526) (lf 9297942723055982067736) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424767508519) (lf 1153030365385375752) (lf 65424767508519) (lf 65424767508519)) (lf 761939) (lf 3244321)) (node (node (lf 954862087250813060) (lf 138550545711156) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953559221) (lf 1153055654555844622) (lf 12953559221) (lf 12953559221)) (lf 1990891) (lf 3408215)) (node (node (lf 4362330137) (lf 819750794927980590) (lf 4362330137) (lf 4362330137)) (node (lf 57729796874309) (lf 6789149506826970382372) (lf 57729796874309) (lf 57729796874309)) (lf 139104127639725) (lf 13087637548))) (node (node (node (lf 7305658333200028598407) (lf 9297870661063897497616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 140750776918086) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916691) (lf 8707800060372300988486) (lf 14295916691) (lf 14295916691)) (lf 1153060609204125884)) (node (node (lf 1140973581) (lf 1008889885857742872) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 1153056753664835592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 999920077649821850) (lf 3359023)) (node (node (lf 118209782161559) (lf 13690830920) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 7305793440084505690132) (lf 12819292335) (lf 12819292335)) (lf 16443580645) (lf 3490145)) (node (node (lf 1400995) (lf 963865983540903982) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947084) (lf 1153030367264423972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315726417) (lf 1597518))))) (node (node (node (node (node (lf 155659) (lf 14362001475) (lf 155659) (lf 155659)) (node (lf 10773348927598900822020) (lf 9298122879135705120814) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121510062301381) (lf 9076734923155465437220) (lf 121510062301381) (lf 121510062301381)) (lf 202317522337872)) (node (node (lf 79791760533807327459983364) (lf 7822230214356251344912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452239) (lf 140753058881640) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 8707908146763358076998) (lf 46734814781461) (lf 46734814781461)) (lf 17248936159)) (node (node (lf 1140957193) (lf 1134990677303214104) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558553) (lf 7674584201973245181964) (lf 35737953558553) (lf 35737953558553)) (lf 6241820749) (lf 3522863)) (node (node (lf 118209782210711) (lf 16912449608) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564831) (lf 7674737328758622568468) (lf 1564831) (lf 1564831)) (lf 15906676901) (lf 3285391))) (node (node (node (lf 1089541) (lf 107214061240366) (lf 1089541) (lf 1089541)) (node (lf 15637733541) (lf 1008906378532208694) (lf 15637733541) (lf 15637733541)) (node (lf 44535523106831) (lf 1153035864956862502) (lf 44535523106831) (lf 44535523106831)) (lf 139104664576213)) (node (node (lf 11476770955) (lf 95667712540696) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 1153002877594271752) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9003074085033454960744) (lf 1761367) (lf 1761367)) (lf 3285391)) (node (node (lf 3422724115) (lf 100067101294636) (lf 3422724115) (lf 3422724115)) (node (lf 12953526425) (lf 6789140487533087719438) (lf 12953526425) (lf 12953526425)) (lf 1843423) (lf 3547567)) (node (node (lf 31337759285257) (lf 7084324430306089467934) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412161093) (lf 7231862349700968775702) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 3539321))) (node (node (node (lf 11074117765) (lf 5829855753602429288464) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279761125512) (lf 882790748511567884) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465229) (lf 9076734934150581715000) (lf 5436465229) (lf 5436465229)) (lf 65428660084791)) (node (node (lf 918828891648401546) (lf 7084324427007554584600) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025301) (lf 7674728314962298044424) (lf 134702591025301) (lf 134702591025301)) (lf 135804116066455) (lf 3162383)) (node (node (lf 117108257235091) (lf 117659421818926) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564827) (lf 1153030365788028942) (lf 1564827) (lf 1564827)) (lf 843843) (lf 3457357)) (node (node (lf 1302559) (lf 7084333445201925619756) (lf 1302559) (lf 1302559)) (node (lf 126458200121538) (lf 8560226081394077073430) (lf 126458200121538) (lf 126458200121538)) (lf 16040943787) (lf 107212047974416))) (node (node (node (lf 4765048839) (lf 9664315408) (lf 4765048839) (lf 4765048839)) (node (lf 11611185293) (lf 1062950677531951160) (lf 11611185293) (lf 11611185293)) (node (lf 5436416017) (lf 9076734940747651481668) (lf 5436416017) (lf 5436416017)) (lf 1024123)) (node (node (lf 96217938927759) (lf 810731501045317656) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107957911) (lf 9076734907762302648328) (lf 101717107957911) (lf 101717107957911)) (lf 680011) (lf 3309861)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1153003977911222292) (lf 16980091053) (lf 16980091053)) (lf 8929278100447367282850) (lf 3359067)) (node (node (lf 4362280977) (lf 864786791201767470) (lf 4362280977) (lf 4362280977)) (node (lf 12101424440460528091144) (lf 7674674287159932289060) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1067481769849749676) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 864790089736650804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323533) (lf 1153049058962374692) (lf 130306155323533) (lf 130306155323533)) (lf 16577896691)) (node (node (lf 9740205143287027277828) (lf 864770298527350800) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433773) (lf 1108015258624950299) (lf 1433773) (lf 1433773)) (node (lf 12544308438262509879316) (lf 1153055658313941062) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140753998954686)) (node (node (lf 79724190736521) (lf 98966650126366) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543157) (lf 8707800028486463782924) (lf 4362543157) (lf 4362543157)) (lf 15101305037) (lf 3522871)) (node (node (lf 7896026202252887867526) (lf 123158993305676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17248559293) (lf 8560226080294565445652) (lf 17248559293) (lf 17248559293)) (lf 1892455) (lf 3457393))) (node (node (node (lf 4630585349) (lf 105564055650368) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 116553870327880) (lf 15637880999) (lf 15637880999)) (node (lf 61029271330887) (lf 7305793459875714990136) (lf 61029271330887) (lf 61029271330887)) (lf 139104664461493)) (node (node (lf 1155085) (lf 10201137176) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 1153003977105915912) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 1153056760107286632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3482023)) (node (node (lf 14161191059) (lf 11543363628) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 8560027918612425900046) (lf 499755) (lf 499755)) (lf 1826975) (lf 3342661)) (node (node (lf 10268893333) (lf 8264925058224903012382) (lf 10268893333) (lf 10268893333)) (node (lf 125908377247941) (lf 9002749780780306956310) (lf 125908377247941) (lf 125908377247941)) (lf 16577781959) (lf 3391869))) (node (node (node (lf 13221798021) (lf 684626313029550096) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 140747891392526) (lf 11611234443) (lf 11611234443)) (node (lf 44535523123217) (lf 1153051259327840312) (lf 44535523123217) (lf 44535523123217)) (lf 16577781975)) (node (node (lf 25840603766799) (lf 7084333434206809341976) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 9076680864566774104072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101239449) (lf 3195157)) (node (node (lf 117110136316053) (lf 105565196386356) (lf 117110136316053) (lf 117110136316053)) (node (lf 855787295240175770) (lf 9002947934765865107470) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990885) (lf 3457359)) (node (node (lf 105014031999119) (lf 7527136367765052981292) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575395639430) (lf 8707908120375079010326) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315742765) (lf 783709901133471768))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 1044942876092203076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734800) (lf 1153049061109858372) (lf 123159329734800) (lf 123159329734800)) (lf 14020088513050675216444)) (node (node (lf 711647915559436422) (lf 819738699897421848) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135801968418967) (lf 1153049057083326472) (lf 135801968418967) (lf 135801968418967)) (lf 1810635) (lf 3227943)) (node (node (lf 84023517546408279848181766) (lf 12885491776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362592287) (lf 7674584206371291693076) (lf 4362592287) (lf 4362592287)) (lf 7047258181) (lf 3490139)) (node (node (lf 1297071879068254224) (lf 963865983540854830) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 13758980235) (lf 7674728330355460833316) (lf 13758980235) (lf 13758980235)) (lf 7449731119) (lf 1335368)))) (node (node (node (node (lf 1204359) (lf 774708756708950046) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 98961281581108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306960629901) (lf 7674728331454972461094) (lf 130306960629901) (lf 130306960629901)) (lf 16577880243)) (node (node (lf 84122371432581) (lf 79170072281104) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433745) (lf 140753998405750) (lf 1433745) (lf 1433745)) (node (lf 14832804037) (lf 1153049061915164752) (lf 14832804037) (lf 14832804037)) (lf 17249050817)) (node (node (lf 114908697059465) (lf 112160789856286) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639157) (lf 1153049057351761932) (lf 12416639157) (lf 12416639157)) (lf 16980353229) (lf 3522875)) (node (node (lf 1677910037) (lf 15033172046) (lf 1677910037) (lf 1677910037)) (node (lf 581699) (lf 8707908119275567382548) (lf 581699) (lf 581699)) (lf 7449927751) (lf 3252619))) (node (node (node (lf 2483200005) (lf 112163272884296) (lf 2483200005) (lf 2483200005)) (node (lf 1908901) (lf 1008923970718318670) (lf 1908901) (lf 1908901)) (node (lf 100948774286038799349235726) (lf 7674737348549831868472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135041812513980596)) (node (node (lf 9887797105876965343236) (lf 117657945423896) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 8707610875103090622472) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650899) (lf 1153056760375722092) (lf 16577650899) (lf 16577650899)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 138550008840236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417819) (lf 9076536752677232869390) (lf 417819) (lf 417819)) (lf 1585320401457348688) (lf 3293511)) (node (node (lf 12416393365) (lf 9297969747952281223198) (lf 12416393365) (lf 12416393365)) (node (lf 954875284410613892) (lf 7674728322658879438870) (lf 954875284410613892) (lf 954875284410613892)) (lf 860233) (lf 3506557))) (node (node (node (lf 1543577607) (lf 86871082516496) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 140747891458070) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 8560181070686570725444) (lf 53331750395977) (lf 53331750395977)) (lf 7986913385)) (node (node (lf 43432789794827) (lf 7822203197156533583896) (lf 43432789794827) (lf 43432789794827)) (node (lf 1499191) (lf 8707754990291166740488) (lf 1499191) (lf 1499191)) (lf 15034138776) (lf 3359007)) (node (node (lf 954862087250813074) (lf 116560312827956) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094074925) (lf 8781713106670514438158) (lf 4094074925) (lf 4094074925)) (lf 1990887) (lf 3424597)) (node (node (lf 999903581552459926) (lf 7084360467899201519662) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874311) (lf 1153052356557783062) (lf 57729796874311) (lf 57729796874311)) (lf 7315497005) (lf 13087522846))) (node (node (node (lf 11208417415) (lf 7526983229984559317008) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 1044943975603830854) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 1153055658179723332) (lf 5839167571) (lf 5839167571)) (lf 141304224653501)) (node (node (lf 783713206178758790) (lf 864774696573861912) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 1153051256106614792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1826971) (lf 3375405)) (node (node (lf 100615985504407) (lf 117660629778496) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953575607) (lf 8560117993903508357140) (lf 12953575607) (lf 12953575607)) (lf 7852564517) (lf 3408225)) (node (node (lf 319523) (lf 7822338317239982850094) (lf 319523) (lf 319523)) (node (lf 51132727140421) (lf 8560181053094384680996) (lf 51132727140421) (lf 51132727140421)) (lf 131407344877742) (lf 13691805772)))) (node (node (node (node (lf 1335435) (lf 107213927022636) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 8265006136212335362102) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 8560226090190170095654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566549)) (node (node (lf 1138699) (lf 1134986279256702992) (lf 1138699) (lf 1138699)) (node (lf 12953428113) (lf 8707502788712033533960) (lf 12953428113) (lf 12953428113)) (node (lf 14295802005) (lf 9076870055333542608976) (lf 14295802005) (lf 14295802005)) (lf 3162371)) (node (node (lf 14026940553) (lf 123155906297886) (lf 14026940553) (lf 14026940553)) (node (lf 12416639129) (lf 8559955861018387841038) (lf 12416639129) (lf 12416639129)) (lf 6376054863) (lf 3440961)) (node (node (lf 3825410071) (lf 138552693194836) (lf 3825410071) (lf 3825410071)) (node (lf 1630403) (lf 1153051256911921172) (lf 1630403) (lf 1630403)) (lf 6912794663) (lf 3424633))) (node (node (node (lf 10000343173) (lf 138551552344136) (lf 10000343173) (lf 10000343173)) (node (lf 1515657) (lf 1062934733338279944) (lf 1515657) (lf 1515657)) (node (lf 100949364644899552838074382) (lf 8560226100085774745656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023543)) (node (node (lf 112711552835717) (lf 6715326495137909162008) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 7674674271766769500168) (lf 64325255864341) (lf 64325255864341)) (lf 16577650887) (lf 3178765)) (node (node (lf 10182836929063844724740) (lf 11677532206) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548459) (lf 9002893891570336563214) (lf 1548459) (lf 1548459)) (lf 17248821469) (lf 3424585)) (node (node (lf 253979) (lf 918821190637289502) (lf 253979) (lf 253979)) (node (lf 47834058006599) (lf 7674737329858134196246) (lf 47834058006599) (lf 47834058006599)) (lf 16040960235) (lf 9664225296))) (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 936838890701586468) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53331750395921) (lf 1153030369411907652) (lf 53331750395921) (lf 53331750395921)) (lf 206716105818216)) (node (node (lf 81605370651179753903570950) (lf 6715425574329711493144) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 65424767508503) (lf 8560226073697495678984) (lf 65424767508503) (lf 65424767508503)) (lf 761931) (lf 3277089)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 6051207677487115059220) (lf 12953559213) (lf 12953559213)) (lf 1925315) (lf 3424599)) (node (node (lf 6509813785) (lf 7896026214343152943150) (lf 6509813785) (lf 6509813785)) (node (lf 44535120437257) (lf 7305658340891777351716) (lf 44535120437257) (lf 44535120437257)) (lf 139104127590605) (lf 11678277678))) (node (node (node (lf 1122313) (lf 7527046280379342618640) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 1044949473161969744) (lf 11745452175) (lf 11745452175)) (node (lf 16309215443) (lf 8781587036667273412678) (lf 16309215443) (lf 16309215443)) (lf 1153060608667254972)) (node (node (lf 44531361898509) (lf 918817892102406168) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 6051171644292049518604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810525) (lf 3408175)) (node (node (lf 100615985488019) (lf 639048) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 7674728321559367811092) (lf 12819292319) (lf 12819292319)) (lf 15638241477) (lf 3514795)) (node (node (lf 1466531) (lf 1135002771931119662) (lf 1466531) (lf 1466531)) (node (lf 114912724082885) (lf 8560226089090658467876) (lf 114912724082885) (lf 114912724082885)) (lf 1657385143260479568) (lf 14228414548))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033172003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 7084369478396991160372) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323589) (lf 1153035864822644772) (lf 130306155323589) (lf 130306155323589)) (lf 202317388120144)) (node (node (lf 9740205138888510980100) (lf 9297969740255699828752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 140753058619496) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 1153049061244076102) (lf 51132995510293) (lf 51132995510293)) (lf 17248936127)) (node (node (lf 44531361882121) (lf 8265105198911463276568) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543159) (lf 8560027917512914272268) (lf 4362543159) (lf 4362543159)) (lf 8389369941) (lf 3359031)) (node (node (lf 6715326495144419672198) (lf 13690847308) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 8560181044298291658772) (lf 1581121) (lf 1581121)) (lf 16443547845) (lf 3375473))) (node (node (node (lf 872488965) (lf 98966985883700) (lf 872488965) (lf 872488965)) (node (lf 1515687) (lf 918839882334961728) (lf 1515687) (lf 1515687)) (node (lf 61028331806735) (lf 8707908129171172032550) (lf 61028331806735) (lf 61028331806735)) (lf 139104664576181)) (node (node (lf 11476787339) (lf 98966247473176) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 6789077433839769534472) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 9076861061328427384936) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 864792845495992472) (lf 7231862345302922264590) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101321375) (lf 3178821)) (node (node (lf 3825410057) (lf 7527046288075924013086) (lf 3825410057) (lf 3825410057)) (node (lf 46734143692805) (lf 7305649325995941199894) (lf 46734143692805) (lf 46734143692805)) (lf 16577847527) (lf 3187075))) (node (node (node (lf 13221601413) (lf 6420151563962208682000) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1062934733606715404) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 1153035866164822072) (lf 44535523155985) (lf 44535523155985)) (lf 13798700558169410289718)) (node (node (lf 918828891447050372) (lf 7527046284777389129752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 8560172030501967134728) (lf 134702322458773) (lf 134702322458773)) (lf 15101255893) (lf 3211535)) (node (node (lf 117110136283283) (lf 123156980039726) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 8560226076996030562318) (lf 1466539) (lf 1466539)) (lf 106994141370981130044981282) (lf 3490125)) (node (node (lf 2080563215) (lf 7084360466799689891884) (lf 2080563215) (lf 2080563215)) (node (lf 117661100425350) (lf 8707800033984021921814) (lf 117661100425350) (lf 117661100425350)) (lf 1071986469458493610) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 140749837393976) (lf 15906218149) (lf 15906218149)) (node (lf 6510223377) (lf 1153035866970128452) (lf 6510223377) (lf 6510223377)) (lf 2072701)) (node (node (lf 96217938911371) (lf 8264952076524132401176) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669491) (lf 1153035862943596552) (lf 135802102669491) (lf 135802102669491)) (lf 104576584825608356753915930) (lf 3326245)) (node (node (lf 84022336846697872777953286) (lf 117659958689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1135012671898681516) (lf 6789140490831622602772) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1876069) (lf 3391835)) (node (node (lf 6509764625) (lf 7822284274044454305838) (lf 6509764625) (lf 6509764625)) (node (lf 1663051) (lf 8560118002699601379364) (lf 1663051) (lf 1663051)) (lf 1135037413930401964) (lf 12886237248)))) (node (node (node (node (lf 1335429) (lf 16912769148) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 7822284277342989189172) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306960629957) (lf 9076861023945032040484) (lf 130306960629957) (lf 130306960629957)) (lf 16443662547)) (node (node (lf 84122371432583) (lf 7822284257551779889168) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953444525) (lf 1108015261108060268) (lf 12953444525) (lf 12953444525)) (node (lf 14295916741) (lf 1153056757825585222) (lf 14295916741) (lf 14295916741)) (lf 140753462083774)) (node (node (lf 9731956877) (lf 100066161770526) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 8781587004781436207116) (lf 3825639449) (lf 3825639449)) (lf 16980386013) (lf 3359035)) (node (node (lf 7896026205551489900678) (lf 138552156323916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 17248559289) (lf 8707800032884510294036) (lf 17248559289) (lf 17248559289)) (lf 7449944167) (lf 3482023))) (node (node (node (lf 1409392645) (lf 1008911880586788928) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 117653516173384) (lf 15637733513) (lf 15637733513)) (node (lf 52232104501263) (lf 7674728341350577111096) (lf 52232104501263) (lf 52232104501263)) (lf 139104664330421)) (node (node (lf 42332338626571) (lf 112160387203096) (lf 42332338626571) (lf 42332338626571)) (node (lf 1482805) (lf 7674584199774221926408) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 9076870070726705397868) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3547567)) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 8707601871202370748430) (lf 516139) (lf 516139)) (lf 1843297) (lf 3162439)) (node (node (lf 10268893321) (lf 7084360459103108497438) (lf 10268893321) (lf 10268893321)) (node (lf 117111747289221) (lf 7674674279463350894614) (lf 117111747289221) (lf 117111747289221)) (lf 16577781927) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 7526956208386795044880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 1062934734143586324) (lf 15772000427) (lf 15772000427)) (node (lf 6510223439) (lf 9076897063737167347768) (lf 6510223439) (lf 6510223439)) (lf 16577781943)) (node (node (lf 43432789811215) (lf 783709902878392344) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002839869819446395028) (lf 1153029265873731592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15034138836) (lf 3277077)) (node (node (lf 117110136283269) (lf 12080185396) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 1153035863346249742) (lf 4362575925) (lf 4362575925)) (lf 1876163) (lf 3490127)) (node (node (lf 122606218043535) (lf 864785691690139692) (lf 122606218043535) (lf 122606218043535)) (node (lf 44535120453701) (lf 1153049058022850582) (lf 44535120453701) (lf 44535120453701)) (lf 7315693613) (lf 1134990677303123992))) (node (node (node (lf 10134610055) (lf 6641539514444890226704) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1062957274601717828) (lf 1433647) (lf 1433647)) (node (lf 15034097808) (lf 9003074065242245660740) (lf 15034097808) (lf 15034097808)) (lf 14020088513050138345532)) (node (node (lf 783705509597364358) (lf 8264961083723387158552) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802505322663) (lf 8781713103371979554824) (lf 135802505322663) (lf 135802505322663)) (lf 1810587) (lf 3260711)) (node (node (lf 87421443301523) (lf 112163071557696) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309039) (lf 8560027921910960783380) (lf 4228309039) (lf 4228309039)) (lf 7047258149) (lf 3539291)) (node (node (lf 1297089471254298640) (lf 1008901980485648430) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1053954476615417994) (lf 8560172045895129923620) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 61030076637231) (lf 589891)))) (node (node (node (node (lf 1335431) (lf 864780749256523806) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 9298077846437966217268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 1153029267886997542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16309182643)) (node (node (lf 10268778629) (lf 918813494055895056) (lf 10268778629) (lf 10268778629)) (node (lf 12953444497) (lf 6789032397843495747592) (lf 12953444497) (lf 12953444497)) (node (lf 16443482325) (lf 8781713142954398154832) (lf 16443482325) (lf 16443482325)) (lf 17248821441)) (node (node (lf 14026940559) (lf 10603839518) (lf 14026940559) (lf 14026940559)) (node (lf 101717107974297) (lf 9076861010750892507148) (lf 101717107974297) (lf 101717107974297)) (lf 6510338135) (lf 3350935)) (node (node (lf 13745439023113) (lf 16912449614) (lf 13745439023113) (lf 13745439023113)) (node (lf 614467) (lf 9003056024455457079316) (lf 614467) (lf 614467)) (lf 7449927719) (lf 3277175))) (node (node (node (lf 4630683653) (lf 10939383880) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 1135030259721961550) (lf 12416491657) (lf 12416491657)) (node (lf 100949364581849158054887438) (lf 8560181064089500958776) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1135041812513849524)) (node (node (lf 112709673787531) (lf 123155503644696) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 1153012773199069192) (lf 64324987412517) (lf 64324987412517)) (lf 14430134423) (lf 3227913)) (node (node (lf 1220629) (lf 98967723868206) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 1153012773601722382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15101321425) (lf 3342663)) (node (node (lf 12416393353) (lf 7527136360068471586846) (lf 12416393353) (lf 12416393353)) (node (lf 1026932878448541828) (lf 8560172038198548529174) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15638249700) (lf 3539325))) (node (node (node (lf 2617319431) (lf 94567664025616) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 140747555692566) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448841) (lf 8707755023276515573828) (lf 5436448841) (lf 5436448841)) (lf 7986913337)) (node (node (lf 43433863536651) (lf 7895990173451506008088) (lf 43433863536651) (lf 43433863536651)) (node (lf 34638441930791) (lf 9002902895471056437256) (lf 34638441930791) (lf 34638441930791)) (lf 15034122392) (lf 3473695)) (node (node (lf 7822230218758660702340) (lf 117659824472116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107765) (lf 9076861011850404134926) (lf 8389107765) (lf 8389107765)) (lf 1892547) (lf 3473749)) (node (node (lf 999903581552459918) (lf 8264952088618760306734) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453641) (lf 1153055655092715542) (lf 44535120453641) (lf 44535120453641)) (lf 68726792233005) (lf 11544059948))) (node (node (node (lf 13355901063) (lf 711647911196475408) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842320922066958) (lf 1062958374113345606) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430150867) (lf 1153056757691367492) (lf 14430150867) (lf 14430150867)) (lf 1153060609204256988)) (node (node (lf 1187857) (lf 9298023787849274884120) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1153052355618258952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728715) (lf 3391789)) (node (node (lf 118208171548823) (lf 123158187999296) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953575583) (lf 9002839851673342902292) (lf 12953575583) (lf 12953575583)) (lf 6778560549) (lf 3440993)) (node (node (lf 1351843) (lf 7896125293534955274286) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 8781541981979301953572) (lf 44535388872717) (lf 44535388872717)) (lf 7449976937) (lf 1335374)))) (node (node (node (node (lf 1597579) (lf 918841537910636588) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 100060793208886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 8707800042780114944038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566517)) (node (node (lf 1006739467) (lf 9298113855443775946768) (lf 1006739467) (lf 1006739467)) (node (lf 1581201) (lf 1152999579059339272) (lf 1581201) (lf 1581201)) (node (lf 16443416725) (lf 1153052360450097232) (lf 16443416725) (lf 16443416725)) (lf 3195139)) (node (node (lf 936828446616682632) (lf 138549069316126) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526453) (lf 6051207674188580175886) (lf 12953526453) (lf 12953526453)) (lf 6376054815) (lf 3473729)) (node (node (lf 31337759301641) (lf 123159664394326) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663171) (lf 1153055654958497812) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 3449251))) (node (node (node (lf 11074084997) (lf 112163272900684) (lf 11074084997) (lf 11074084997)) (node (lf 1908921) (lf 140747891343368) (lf 1908921) (lf 1908921)) (node (lf 1712209) (lf 8707800052675719594040) (lf 1712209) (lf 1712209)) (lf 7986896951)) (node (node (lf 774698310208405636) (lf 711652308840333336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987297813) (lf 8781478916191355863048) (lf 64324987297813) (lf 64324987297813)) (lf 14430036119) (lf 3195149)) (node (node (lf 83418980840614172431630340) (lf 112161863598126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548443) (lf 1153029266276384782) (lf 1548443) (lf 1548443)) (lf 17248821457) (lf 3457353)) (node (node (lf 1302683) (lf 9298077834343338311710) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 8560181045397803286550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726091) (lf 13087408144))) (node (node (node (lf 4764852231) (lf 105562780467216) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 1062939682415673380) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436448785) (lf 8560226106682844512324) (lf 5436448785) (lf 5436448785)) (lf 206716105818168)) (node (node (lf 81605370723237347941498886) (lf 7084360455804573614104) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424633159703) (lf 8707800026287440527368) (lf 65424633159703) (lf 65424633159703)) (lf 761883) (lf 3178789)) (node (node (lf 47830836387863) (lf 12214403126) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980123837) (lf 6789077440436839301140) (lf 16980123837) (lf 16980123837)) (lf 1925283) (lf 3473751)) (node (node (lf 4362330129) (lf 8264961095818015064110) (lf 4362330129) (lf 4362330129)) (node (lf 57729259970569) (lf 7674593222366639472676) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 12080930868))) (node (node (node (lf 40133315338245) (lf 9297933711458680799248) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745419407) (lf 1062963871671484496) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 9002947965552190685254) (lf 14430134419) (lf 14430134419)) (lf 1139544861982818492)) (node (node (lf 1140973577) (lf 9298077831044803428376) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 6789140486433576091660) (lf 1515577) (lf 1515577)) (lf 6510321749) (lf 3440943)) (node (node (lf 118208171532435) (lf 14227767368) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564855) (lf 8560172037099036901396) (lf 1564855) (lf 1564855)) (lf 15638241445) (lf 3539297)) (node (node (lf 1351717) (lf 7896161322331974303790) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 8707800041680603316260) (lf 130306155323595) (lf 130306155323595)) (lf 202317522370664) (lf 14227767363))))))
set_option maxRecDepth 524288 in
private def p24648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x385e24f82c502ad37960fa819d05b2059c6f282149c2b2fb40368bf300d62f7c0348ba917fe01447064e138ca6169c6a84e118ee21bc2707c4f3082d38361e883930bee30046038e0f0de61c5c39b8df91c19383e6ff8e0d8d0230122b4c26b01860fc42098bed005a0ea225dc009002615a45ff856d04d62fb420980c2896f12ec25b84fa850703dc0148b6d025200b45f6839b1bfa009452d80ff1656028c01181fd03f637441a681cd0506372a6e8c2691ba1382e33885e30ab618ca704c6750699381e03c8d169c0b161c24d8d8a999b0e6c6664e0380aa05ac00180889c03066c0444dff85be37b26fec02b004e2c126fdc395078205a46f187329bf3166425383c09bef1dc435c42fb8b5a01b41e542f985f20d0417d4df580b6071c0b44d6783e6359a6f6c1f51bd937ce37686c98f2a1b226f8c009031137be0fa82131b3e02226f6c59300c208526f5c39d078937a60fa812303320b6410a8de782d637963778de38f0a1b4a169c07307910b3e169833b059d378625e83c48c7715f42db463786a60d3c1a889ca831f0dfc346418b831e00540c54151825205422f4c63b0a9a18da2f3c5e90a96179a6efc3390d261a3a6eec6650a1202c46ad85d704be376e3d986f98f1e1be2514c61f0c4228a23d6c61f0cd61eb43d987af0f1e1e2437c86030212097a6ecc6e90e5e084c0688dac9baf092413c4dd58b1608326e9c4530d51374605180be9b9f183431a4b0d81622c3210fc37d0702087a6e6c12903111b860fa8dab0e621cd43d487710dc21bc410283030429372e05180ea9b9314b40eb4dc799ee0d3430a82ac9b8b183431c4ced837e33b427d4dc38b5e087a6e0c0ef049a028c1364d4d9a9a370238ac3370e4a1c52384c79f0e11370645b81d91239352e6a581eb03ce22aa6dfcdbf03ca077c4504dbf915607644884dbd814603026ddc1c3018136e623c86189b6f028c0764db583f609340114d9580b236526d9c2db042936c613785f49b5f005c2b24dad8b3a36ae1ca83be9b530e6c1db800b07dd369e08280869537040c54d4da58096054a352c6a50f2e191a6d1c1f503360b7c0418da1842a367e07986b2913f04c425b8480910f06844214885913e221c30e8884913f187c310889e9b3b021c6cdc6e11b331ea435a4d97891e13ea6c9cd851b26021a6cac395077e021c3978d938f4e1aca6c8c015003603b26c7c4251129363624587b10eab1e7c3aa4cc38cca330a6c5c39b00820ee26c4c5650c2613ea6c2c39503ea36126c3c52f0d353616374872f042a190c1e04d8380960ee26c0c36b071135fe3d8879d8cbe1aae355879c9afb0d4c3354d7b87260ea26bcc7a70e5d35de0d18d75915a112c458420383e6080a6b9c96d1226076c4564d71932e112c4c2466b8cca19aa66accd512d92d7e0d0819b034e2d7a6b7c26b0bc519a633286689adb19941ab866a9ad7167c2db4d69872615b41ed83a88c1f183c27d4d67857215bc01a82049acb18bc33d4d638252054a6b0c38503a9032629683850d1d0316062800b019133461be8cd09abf14a4328868c9abb18ac31285649ab70d642eb866e9ab31dec3be872083ab06fc0ea4d5786f2149434b868d0b4e0d7c287867d0b7a056a6a8c5251aa1355627f85349aa714242e88cc29aa31a5c6a7c3790d1d35360f381e11141352e45b81e512ed352628a867c82b719ec33e860d0b0215920aac155001a056a6a3c04b07691a8600386a10d3d131603b839d098a0f362d683cc9a8b0e0c3484d438afa0eca6a0c56f040534fe1ce8d229a7b12f41e54d3b85e234a269cc2bd180534de00d81889a6b09541504d3382520632693c39d1a4d34c61cd81f7009a008a23bc47709f534be3d486cc9a5b162c02683b68e571dc43954d2b8f521b82694c60d0ca5349e25f83c69a4b168c68d4d23897e0f2a373c4bd0ca51a9e35386e69a43008c055c1c30155347e05480ec9a3b0e741e34d1b873a0f2268bc39d1a2d1b5e35686d69a33087c2d585af0d21345e2d883c89a2b07e410f47498e921ee43b94145828a052c0114d138ab618d2688c39d0799343e1ce85b107991b063ca86c09a1b1ee43a446cf8f0a1b3a685c50f06c619f2684c7a90e511d663b9874d8f721d62356c6ad0e991bde3d786f68ec31df43b04d078d561d72682c7610efa1c2a681c1bf038603b2680c61f06ae19b267fc5bd0bc533f6355870905c533ee2d085b699f315ec31a85550b6d1e36356878c99ef07ec0fe834c99eb0d942ef867e99e701bc07646b18d621c1c1714cf186d2334a66dccdb071133be31e85eb0d2133b609881d499d70e7c1d084fa8f871f143e1802299d311d42564ce79982181a672c35306da174c66e4ce3854e337a670c3531309337e125836106993376332830d0c3e0e243358cdb997e1c6a354c66506b2174c30187870f121ac435487490f5a19bc26c8cbc99b3225406c887299af077c4304cd5915a07944304cd3854a0b8a668c1bf02ea0752667c57b0b6d33362c383b88e471b7c079c7a70dd103c6078801301e51abe35787228e0b1abc38247018f1e1c02665c2790f0e1bee3dc86fa999304a40114cc7837e075a662c2090489330e301866f19831e2465fc7af0f591b563dc86d48db31df436c4cbd89ba10e265dc55b0aa606fc0ea817702ea194a65cc5ed0c0932de2e3834b09f5) (q (ReplayFast.packedGroup 6 0x300a734c655180937260378dc89c6f18342c38e369cb719646024e5596da00a4729c1a10111348e2d88d229c4f06c40c681291c4d37a633885e09b3302141ec83950906127472a8bed005a0eac6cc80889a6f01dc69b4493892613ea5fec0611bd11b362d183c9873a0f22042c08517fa168c1ce86cd079301b41e446cd8d9a2f7c5578057010a2ff4729807700e62ea45958e5b0afa2fb40168e69180a166c07f8da29cd32ff404285a3073a378272dc08517fa168c2db4e53810a34945fe46cd97fa02142d1822d873a01e41e440859cb61b345f9808517fa0f4c5f68e1b180608b42d08c050cae394c5f246cd9ca61b32362c7a70d89394e11f8bfc9c6301640cb81231bcd37be0d88e529bcf0b7c2538de70c891b365fe86cd04822aba366cbf31bde2f7c0328be5010a2ff41e98e3117da15f469c8b6d0d9a069459585b70b42301404686e90f4e1acc731c0ff0105392624d84d29a7315f46c146cd97e637bc5ef8bfd010a0f4c5f6857d17ca38c40328b6d034a08b42ac85a1180a023437586e90f521e9c36686b3010639241cd804701460ee401184830936048469c813e845b2fcc1168bfc9c7714942a04def97fa37bc1178aae9bdf2ff42d2822d845a02126c1c49d1b051c3e3dc870f066d08b61e9863b17d902165fe822d010a08fc03b806d00f22abc028807316562f7c5f28ba9033e0b646f7859b180a38945f6802d01121ae43b886f11c76301a712c5a30c7537be07f8da0810b2ff4042822c9b9313046e4818a810b08fc1208bf3155e2f94028808500ea01bc5ef8b2b1c62069c2ce83951bde022413782750d761ae460087170ee2167c39b86f10782023432284a5180a0b542fa855b0ca502167188be500a22ea4712808517bd38960cf8e62810b2f945d4819f1c620e540288071165603fc04286bb0e2e1cdc6fc85951c4a30122cac595086236aa733c0d91b2939962ad85f49cc702246cf8e6185b2191272fc1b31cbb00f404d48e196da2f9460182cf057a2382116c22d1cb72abc1208bfc9cb306545b64e5787360ee2723c54b0be9372e04c88ac8b33372c59542c58f4e1b42116cbfd045a3494162457385b208522a1c39b1c8d0b162a181930b32159c0d38be5020a066c0d08b0517522db40948e550086360c0ab8bed058a15ca72ac49d093e15cc5f64e5389820ba40c54e4b858a127c31c4dd984fa0d322a1cbf30b32150c1158bdf1c62016407b80890d661e9c6ec8b2b1c96028c724408d83ea0232728c2c502a9393e30a834c9c9b048c0b54e49820a2c122ccc5991a4a2fca69bc5a31a7d17be2ab85590045166602c85ef180a08ac5ef8d9317520a0c2f78c0500b208ac5ef8d93175207d42cc80f714b603fc0828b2b160a028c72580890326069c0d08be516da010c6e881291a6e392439a4d37872a0f0469b84a5039a03bc0c6827d05ca0d32725c1f50d7239263b886f10426384613780ee9a6f0e541e084a51a6e03b26c9c39505be37e43228d3d9c221cd22f7cd3d047e2f941158bdf00ae17bc71880571b2517be35a86bb0d721ea438b87710f021cdc37885ef1b59391e0238413076d34f669e8bf28823104420184fa9c8b02240148b6c9b27069c0444d3d873a168469e422d97fa364c116426384fa098c05382528ae715cc6014d939a4a150c5f980591c8616942d08bdf180a38c46c94e438ace16da720c7a90f02151a71bc4a1058a18e2715c2c51c4f06845b64db38146043c077422d97fa34941164d3383ea015c046c59b1b65022e2de85e48003022c000808c8c1316f42fa41ab835634ca2f7c59d03ea084c13783950bdd08b65fe86090459360e1cd8d828c1338dc5f945ef8b4238ac2ad86090a8e17bc7134e3780b20e5471880870d6a1aec35c86b30f521c5c3b887a70f021cdc3788e3717be07d42ce8dad0426361460285a11c5618242a385ef1c4938fe2bc85b69c6f15e471b4e3d8c1a19c4319422d97fa34941164e3b83ea08542cb8e2c9c7309441a64d999b321ca271ac1f50b360b7c10a422d97fe2fcc5fe80591c62021c35c87710de208b416a864504562f7a713c5f5180119160fa859d042908b602c8e31010e1aec38b8737072a08b45d48df91c4e3012116c6b50f521e0435987a71c6a2f9471386450459389e1158e2717bd38d671a8c050b32361432b8bdf180615ec71bc5a50b6d38d61ca85a1045613045ef865303ea167430485470b76389206ac167000e071404e80d501ea2caa718c025005a00a47184645980a16740fa83950d6a1aec35c87a90e2e1dc43c087370de20f0410a82130c8a09bc2a385b90b7630042cf85f49c670e14296868c9c632db45f6849d1c5f0e6c2be83b89b4307d40cf82d91b42022a116c22d17bd389e2d08e269c5b1a046004e2b872a07d42ce821507820b5425286529c4f16740fa83950d6a1aec35c87a90e2e1dc43c087370de20f0410984a504de389a714c7351c22084a713c6530ab618242fa85470b763002712cc011ac31a04603426984d235845578e051806196c711c23d17c935865ff80f701fe2cac03785f71802301c14286851ac203c2710c1f50dd2084c13780f11c3f0e1470ec52d03a937660fa8dd89c37002400c8e198b0e126c1dc4e15893a054a134cbff00a22fb470a8aaf01fe2cac038807300de2f7c5f98e0d1751098613482610699) (ReplayFast.packedGroup 6 0x2145f98003013a0f445f68e051cd902765f28b6d010a2fcc2c8800314ba296404e8ba9035e09a45f6856d07722f7c0fa8659180a0ea410a82d503ad0ea601b83950dd61bcc3d487170e521cdc1d441d7980e130400181af00d2296c0c5818d001a0e1434181d70226026a1d4c3a907560f041df8487090a14741f484e70eba12b21e2c00b01dd0ee6114800284d3000c70288e0813b2f945b68bf3000609a45ef806b013a22b210fc1f9043e0742134c085072a000c6c982830cb630143758c030f5238143948bed0ada00dc70683ab17fe120c3688c0681ab1a84398409d96da048c5f2808517e616441ca8003013208a45ef81f50506196c6f286eb180607140e387a91c0a2cac34f8bed006e001c04e80ec80072abc042800307be0f645f68bf307360354028805700aa2f7c6918ba881ab2abc042800307be2fb41cd83d917e6035424e804b077215242c38c03078a12f473440d5955e021400183df17da0f645f980d5097e0e6c73740d5955e2db401483cb010a000c1ec8bf31752048c0cb8269094a12f460280d502d61b4c3c286ef1bda381c5ef4269810a2abc00183d917e60f7c5f68573180a1664039807916562f7c1348dfe8b330214557800307b22fcc1ef8bed07360f1a2b9c39b0a8716b46f042698dd21e9c359808304d203e42c1854316090f2e5f28aaf000602141ef8bed07b20f2c5f943cd8f5e1d4a1e5c39b010a196c32c8c03180a386c25e83cc85bb01dc68741ab8c1e13ec098848081ab0b7c16e4003810a2abc06a84a5000612f460284bf175219645f2822717be37fc16f86e90dde1e9c3c286b30da6066c70140d5955e03540d5805705b909860fa8275042506ae0d583cb17520354557808504c2301432a8c031caa06c4175c49f1ca109860d5800307962ea403b80d5155e16b41748e2705d506ae00183cb175201dc06a81b1155e021435a86b904c21ea43b88bdf0f021ca437881f50b26085416a81ab031a2db40068029098a30141ce80850c7e19546038c030ae638645f64573810a0e4c2b683a90a8e0fc42dc85cb17fe16046f445698912104e1c983aa8797104c6028aaf01aa0f2c04286551806066c04482eb005215542a48e4b16d9104e55783cb000616b40cd82ea8797000c1ce80850d721dc4378826117be07d42c98dff042630142d68d61180209d459580730795098611380d5810a2f9472d8aaf01aa015c02a805317be2ea4595827f04c1035600185ad01aa2abc0d382eb80060e7455780850002022401680291bfa2fb45b6849d1a8e0f2c209826881ab2abc04280d500ae01540298bdf17522cac13f87cc81ab000c04286b90ee21bc406a8e5b0b5a02141758d6105aa0bc46008bdf0b1e0bbe0fa821481ab000c06a8ba8850707d42c9857281ab1ae43b886f1073a021432c8c050b5a0bac16a8ded17be01e41e54003955e2fcc02c80d5010a16441ca8283094a0f0439787a70d6615a439a87710de21cc43d48729000613043998c050caa300c603838f044e2f7c0fa821505aa38ac193400397522abc5f9805901aa02142c88395050612941e087350ee21bc41138bdf03ea084c0cd800284c71704131400384de02142c88395155e01641e0872f0f4e1acc39887a90e52000404480f7004a000c6fe8dfb05de071406685988ad3064c0da8e4485072fcc06a8569175206c41418c05155e016404285910caa300c1138bdf1b0a1e9c35987270e6606845b6849f09a515a61418c0517e6035455780591b260b761138bde85072fcc2b48d6101aa37bc174838503622abc02c80850b2230041138bdf05ba0a0c6e18b2b00de389a6e1c1f50b2a09d4714428394b6372414142dd81aa089c5ef81f5155e01640428591072a1aec35c87170ee21cdc37883bf05ba084a2b4cbf301aa089c5ef8ba9155e066c6e180d5155e01640428591072a000404480f7004a00b40148dfd17da2db471b8c030ad6301c07f8b2b1c42028c3d387270ad237e65ff85f71c59370e0fa8aaf00b202142c883950d761ae438b87710e6e1bc41df82131ac20b72399caaf00b20e541418001011200241778dfc8977169c30442dd8bda300206acbe5155e01640428591072a16cc12280d5094a0f0439787a70d660b745d480751bf10b760428591072a2abc02c83c10e661e14369872f0f4e1acc39887a90e5207e40cf80010112380c012802d005237f416a82dd17da2db41778c05093a370c14682810cb630046018c070bee161c7058bfe81ab02142d9824517ca2abc02c80d500ea12ec38b86bb1bf3069c1414d9981f2021a141c059050512ee042873709761f3672d826180ea07e41788dc281ab02142d9824517ca2abc02c8ba9033e03540008089005a00a46fe8bed16da366472d85af04c20baa25dc27f05022cac2ca8c0085df03dc5578085002612ec2b4826885d7021432d86530c1a300a130c0f714b6086417782eb04c2021432d8c03180e18342c386330d2a0a8206ac0850b6609145578059072a2ea435d87170e6e37e460285af17ca067c32d8c03180e1834329868105aa086c10c8c0101aa36642fb8bff0da3160471e40d5955e016435d87170e6e02142c88395077e1acc3d386d10d6a1ea434f8be51752067c5b68029024603542f681b90f990a0e0008283011139be03b83c69cdb196c601475d8eba1e7c3b44e6b8caa))) (q (ReplayFast.packedGroup 6 0x2f74035809910e6087c2d587a88d7b2cc45b382d90d791b0e0818d8e8d7b2f7c5b3859300ba0bbc37887350dd2071c5d340dd85b22972003c003000e2fa41208a58800f001c01d800301ba1b0c57e8b290afa395c26681b3036e381458d8b2516660b3c15e86c70f5e1af2363c57d1ad51b0e036878317c903760d98be9000e00ec06a8003036e381406e857d1cae133436146bd9432118c35e46c38d8602640e3810309e221e2361c2cf174e2d7408184250d7b026444140dd9c0a03540018be9036e0b3c5828ba1038e13c45d583d516d9001e0c980d50006001c0d987b901ba026443040dd8f7203745578be715fd03765f4883700b61af41e7842516022da404f802f038e037436386cb0d7e1b7405a845503dd1af602d8beb160600cc1fb809f038e02d435e86c30d8a1b7406e844903dd20de5d383cf17491e1627b841889e314b40e9413585b202644454007800e04d40d981b71c0a2c6c5928b33059e1e1209ac00700820e6c06a800317d206cc0db8e050f720b3c4708425112a20dc50a808f16ba04d40e389b8826b074c278813496bb2d745d182bd175923864708be297df149c0e947a98f5222525f6c4a119992fa60368d1c97cf01b43c1413583a2074c1a0834309e604d4690487990ee112443c4ba986fa0742003c24101aa000c5d4806d00d6001c57e4be5965a06dc7028b250cb62cca5d5cbf518162dbc21282bd13612e865d583d5174d001e0db8b050366064c5d0839507aa017c5d58b0717c22dbc16c8123038e027c01781f502ce378c0034bdf838e2eaa5d4c00301322ea41dd83d515fa06cc0db8e05084a1ee45b78b05059e302c15e88829753000c11e8d1d17432fd45828e0516db196c5fc4b67838e2e82598c1c7174516661fb8d7a81ab01a406a800d035e06240c6837d0b32331a57fcb29079e2c9a52cca5917ea0f6c5f5479780ba037436486ed05de19142c98bf481ab0904001879715fe01a468e823d04522c945f18bdb084a297416a8b3101360634090812901a92cc604c810311292bfe0348d1d0f2e000c11e8b048d3f164c10940d5847a08a408c8b2517ce2d9c5ed8aff03ea017404f802f0bf22fa45958be3072a035434f4b2b8b523442582cbe707aa2f8a57ecb2d07aa2ca2557cb2d07b62c9a52ec69f1a7a191252dc3f71ad129661ea83cf17dd1e3e3c7869e91c30bfc1678b6b0f0a2fe244fc37d0f4f149c66341f1813e00bc05a81f10dba1b0a3cbc06900061e9c3e680990f2e25f4212844f1306149444f8d7716351e5e68e800309aa14943cb889f825237340c6837d198d1f3603481af01351ea63d787a88f73040c0848afc8f5f10942118b308f532ca45fb8103084e22523d3c24100d2347400181af0f3e0f541e78bef09a612746bb8b6e8f3f000c5fa83db17d6134c24e87979aee2daa3cac0df1be6084a3c7c7370796084a3c2c2bd129d1e0e2d18d1081a7034c35041ab99d606aa3c0c0551b451df62c98de48ef719946a9421f837e087a3b8c0651bcd1dbe1ac8ddc8edb07e468c409d873602723b5c10f1ba11da60328d928ecf0194730476583e635023aec6651ab51d4e6ab8d50840307cc100420583e608123a7c30119e1072e0de81ca842f07d410b420f83ea083a1e0c3950781084e0fa8212842307d410847258cca3402336c6650cd90f0e1ca83c28cdf1994337470d8e4a1c32389c77d0e251d1e3be877a8e8b1df43a747178efa1d1a35dc7170d751cd63b887348e831e3c3a2473f8f1e1cfa39ec79f0e791c463d787108d471ebc35147338f5e1d02393c7b90e4d1c1e3dc87068e631e143cb46dd8f0a1b7236dc7950db51afe3d486be8d3b1e9c34e45478f06151a273c76f09cd1cbe3b484e68e531dac27347278eca139a389c76d09cd1c463b384e6866f1c4c19b46a38e220cda003c6a3000d1a7634e80068de7156c2f146e98b3a01942128daa8da716a46f5459580be1652322c0650c890bee1ce82fa85a70e7416946d183ee375235cc3a1113d1a7e0328dac8c1f14946ef45cb8736351a2dcc0771a4d12061cd8d4287df01dc69f4135838204d2129c1fb04a50f1e1cf83ee841b07dc10643b587360ed2156c1fd05590ee61d0848083a706fc0e941d1837e07421dbc39b076d0ece1cd83b284c707ec13143a986fe357a175c39b1a5905ae28a8cf4813b10241db400380062fcc04e806507722f7a042c16f0045000e001808500d2349a042c003010a01ac5d483a900c6345c5f9408597522f7c2dc800300c202740428269036e30140b58655180606541758b6c82d7000c030809d04d2301416f81b7010a37b437787850da60f1c0b5812102462db401e8e171cd50f1e001806d073a12941e345b997522f7c5f2808500c2027400182691cb515ce00d80be8753000c11e83a8890f01b41dfc5a91a350ea60428003013a09a4602865917c909a61ce84bd05f5027604285b5013a09a45f2409d890e057404e808517e616440018a5d14b2196c32c8309180615cc7028bed07722f7c1df864507522db2243c09d1752121c72c45998a4e13521bdc37b19c515ce00180850ad615b46018e0517d9027604e848780060efc71143cb8e2e1bca1dfc0850cb619646018c05180e127c3688df8813b09a404e40ed822603b21d5c0a701dd09a611e8002842b02a407741d78b4e16f42b2409d97ca) (q (ReplayFast.packedGroup 6 0x1cdc35d8873010e02240d3819b034207940f38c4b17a22e6c0378129196a14fc1c7882f1062008a439c03315e600ac0168c0f18e2162c37641b3995e037c0d9477d846221e462547298afa1bb6023809c8d93104c6bd850508ea0fec3a08728878b00b40148c711a722e6a0e6c2bb11c106de0198af3010e020c0cf81a517a22e6c69b8d3919120f4c63841079a6e322206fccaf00662bcc44581b7162e009c11a823f0456303c6258c2b0b2e041c0e68b57013e03e413a82130dda1bc43648df701be020c218819f0efa32220e6c1cd112a32220e6c03315e6009c44583d707a6326c63881170afa34e45cd82b9034a1ebc04186b50d6634ac07982050426135c2ba826f17a232c4037849b078a395a083ccaf045630ac11f8c4b00662bcc0db8b17004e222c0838c9b109a2d5c08b81050399073e2bb8d7a839b32bc2cb803315e6021c6d086b317a203cc109826f01e2073c0e68690909b165c01380f91099041e657822b1856165c0198af3036e2c5c0138873020e22f2470c575040916662bb8598820f009c08384231b29171e1f585c6917f0a9c17b48bd99122d5c44ac5a305a5222e0198af300ae04fe1158c2a815f02bc09f41b7847e312c43c8caf045630ac2cb803315e6015c11a8c0f047e312c0db821309ae09bc13a8bd111162d5a0dbc03315e600ac3788df70112020c0db8895191106de0198af3036e0f4c0238c70912b00cc57985a305a603fc5ab488b80de36ca100cd35040121e601981a715e51e3e137878e90e7165c02b8101109b09d404388379b3e084a3d7c033020a2bca3becd3717a115a62b48cb08e5700cc57983d30dc318ec63841b780662bcc1eb83d3036d1a9e019819b15e513b62dc8c88806f00dc15c820489af018416c82ee8507102464d41b7993631c42be809c806700cc43c41b38bf2329a09ac38f1969017e1028c0e806713b402f8b9b006604d40d18dca806708f4625813500662d5c02e805f173609041198ca7181e164c6b3856f006a1b7c37280f30e561ebc14182ef18e22f4418484131af606bc65a8483109a135c22f853f193504d60198b5700ba017c5cd823d189604d463880370466303c2bb82b9040a1b7c0798241194e164c14183d104262f44644827507de16a4657405f80662d5c01e81b300be32240368e5f023a04641208229047a08cc64d8b17194e30ac6258c0f00ba15bc01886a707b631c45f6849d19620aec6b18205036e2f42353c05f191201b411e8c4b0482329c72f811d193617e46578b2b097e2f440ce86a680bf21e42ce803316ae1df408e8c9b084a046458b805f048208f41198ca71896303c1ea856f00621b823bec1b3007a08a46158e5f047a01a4120823318960be45e88ca7181e1d9c2b786eb1a561df41ea83d1193631c45f6849d19620ed415d8409040a00c458b477d85b2067447646e38456329a367c5f9195d1a9e0ae8229047a026461582f918960b6447640338226019c1208229047a329c6158c4b111604d4638803307a2322472f8b9b1a3a16e42528bfd17a100ce09a8c710466303c1208ca70efa2c5c018856f047a312c08980330d4e00f441b8c9a836f1c8c1414135847a312c12087af194d02be36786e2806700cc1208ca6806721cc1c9877d0ada2c5c01981b3036e06bc5cd8c4b17a2048c1148c2b05f207d403082830dd634243508d7b015e04d2445c59310f308a4615487382262126033809a906f2e6c6b386e50e561ee66bd83f108e21ea629f8cb48efb1ea43be8c9a8f5f381432d8cb08f5304743cfccb50f2f14fc2374783850a03ba3bec0670bf232bc3b4c2851b651a9e01f803d0076303c5cd8b17000e1cb43538d6709db08f462544218bf2326a20dc41b09da108206ac0f30932191400d80d48933167403280f31c22084a249c4990925059e091819902cd1b762d78d3a8d97154c2f040a58b8a029412946c386fe0d322fdc50f0ced0b96172818c843f0e14081c52d198d0376286841681ab0b540c6400584520012003c03314b500161208103165a0354002800700062c7c591821f165208f4592819d047a2c943b48b3501ba1ebc2d385fb08a6213235ec49d1cad17ee14a86090bf62cba10fc2fb166a196411e8b2482072fa4002800701aa000c11e81030d7a1b0c07b8119043e10945f1844f033a23ec5f788be843f087c0e8837d11f228bc0b08a1e843f22fc4dd8161043e06745ed421f94ba1e5c04f8b0282072e9c212897c800b000c0028103164601ac687822f15f9040e06a8005163e000c003810317ce2bfc69c8b1b1c0a2ccc594859d04862c941678199057a2ff41de88e482072bf45968aaf05f6381459a865516650016114800480b701042be83b6800b09045f4800300b608f4002405b97ba0f545f0400580062fa458280d51742001c16c800502062c145d0819d038e21245d48844800b000c5f48b0501aa2e8416c805b000e03dc08c81c7043e1e5c002809f0efa2c1a10fc003084a1e7a031c1c71179001e10f8be901aa001c1148b1f1646000c59481b3163606dc592806304822cb2031c0630506196c06e86eb166634247028b27006e11146b4421f97d2001c06a821f013206dc001822f0d871b0c5d38be317ba040c0e382d910e62ea4445421f800606cc0db821f01321b0c001421f974e2fd45b58be300b6048c08181c70efa) (ReplayFast.packedGroup 6 0x1ee2100c58b009a08d465381b78cb610a465840a58d6a34ac0198af30052037c15c8d67040a329c2bb859f0dc100de35a8d2b1a1200cc5798029014a159c2bf803707be329a052c0450d6a037c547820d06b60a4c11a80a5194e06dc65a838b069906de6958d0900662bcc01483df0ada00dc209820d09120b046584107853202ce5cd80b300662bcc06b8c4b00522d5c1f78ca7036e1ad435982351a5603cc6078107057209bc10043ef8ace15b42b7856b18e2303c2108cb081672e6c0198af301ae312c0d2802916ae014c731816918560fbc6538b9b00662bcc06b8c4b00522d5c02986b50d661afc69580f31ace1a7c607826f054209541328b17013e03e4059440b8b62037a1f7cb9b00662bcc06b8c4b00522d5c0db86b50d6634ac07983ef04de041a0dbc03315e6014c07f81b6820f05a4615803315e62d5c0298213041e0b645e8859d020d0fbe150823504aa080c60740d781ae2e6a093c56916ad035e0198af316ae03fc11f8ca702d230ac2c9803315e60bfc01481f516ae014c2e280870d6603cc162869f05de09cc06b83ef191104962c5840a81af00a402980870d6635e435a83951b2a0f0421780d70d42048c09381250bf30b8c68284ac87df037c0198af30b520fbc6f58bd1094a048c0cb8df48b8b00cc579802900a6037c1ec8c890b520fbc6f58bd1094a048c0cb80830d660b146fa45b18b520fba2cacd6b01bd15a601980ff15e513b62ba82bf0106366c10244b98a56331a250c6110559127e2508158885b333c6584037885a00dc607442d8ace162c2c4856918e10e3e3ad84a88463011c1da422d8b8a094a0b4c6e301be16ac5ab803315e605a411883d9045a3222118c03315e6014c1108c0f00561aea0b4c16903670884607416981be0a040198af30b5615bc01586b51a5608141578227189607346588d6702232e6c06f85f5093e156c2a5863881bf10b461580df02222d5a06fc0df194e32bc2fc838f193504460d98bd10462044458b8caf00662bcc24a86b31af216540b44495804e014c6cc4431844230aa216ccaf01be329c2fc8c9b0462044458b803315e6015c426838f16ad05a60b48c88836708c40198af302222c5c013805503663802214c49b1cad06ce06f8ca703661b3c64d44218936102e0268e5683671acc6bc80f300662bcc02a823102222c5c657838f16ae16544268c89185606cc68b438f822e1e7a118c0df194e0e3c5e8840b181e15bc118440b80662bcc1c78bd100aa044458b80df194e0f8464d83d919120f7c63887af004e2a3c2c582eb009a0ff42028e57025612745cd81970106347435980f303650e3e06f8ca700662bcc1ec84ec8463044458b803315e61ebc013805504620b760cd8082846300cc57980df194e0f7c63883d919120f8464d8111162e009c54786b50d6634ac0798205036608c416e812b07fa346c2a485531b510b7620284950766172c2c38b9b057e32c20d9c0df194e32bc03c8073036508c60198af301be329c1ec8d1d191106ce615840b16ad04ae25c84b309f5044606f8ca700662bcc08883e107b20f7c64d8c8918e2011c20486ed05d60ed42b385490b0e303c241849d07de32c40158b9b17a20afc0cb8123015f02bc102411180662bcc088805316ae015c615805104fe36ca088c12b01be329c0888c0f0ade10a4657803315e6022435a86b31a1234ac0798765040a09542fc8c9b196a046c0d98c2b044e312c15c81cd173632c40218bed0a7e31c423883f11af506ce65780df194e163c34f82ef04de0c0c150838f189505a625f82dc825706cc644803315e6066c2dc8bd0822310a40198af302562e6c0888b5700a605a404481a5044708c46254169822210c45ab411182562e6c02281f7085206cc644839d01be329c0198af3014601cc0118121022236dc0e282230842022435980f3058a10b4252817f02d22f42210c03315e6015402b8bd1185605fc6874223806606845794111995e037c0888ca6825732bc06f8ca70d922d5c095811182221082095c03315e601140d98c89073a07dc3648b5700e6028c011812917a20154214812b010e1acc16280f30242037c6538db701de10b40e2826f094a05a434f819f1856088c625442d80e603bc688826f0b6210b2095c045073a07dc03980a3004604ac54780f71b6e03bc1c0876b1bb11b260198af300a610a421886bb81fe021a218c03315e6014c06f8ca7195e1acc07982211856102e13a869e836732bc06f8ca70b1e00cc57981b301ee10c42058d94886310c42118b570222326a0d9c1b3004a011c022804318e2303c5cd803315e6016435d8df71ca51aee06f8ca7196a15b437886e5006e1d946258255071e0a84113826f085b1a7c61541b380662bcc65780df194e163c0d98b57086210a407f8d94885332bc06f8ca7081721cc21041b380662bcc0d98c9b081600b435d440b995e00cc579805901be329c2c787371b5610b421483c10366326c0568a8d1522102c5cd81a101121ad468486c90d7731c42048dbc881732bc06f8ca70b1e00cc57980590e6e0f042528dab085a10a40d98c9b015a2a34548840b093e2fb463886c90e5a1aec04481930f521342364c56d0d91102e0d9840b193520c624e85ca8817037c6538cb10cb632d4625876b0a7e0e3c236869b081619fa39bc1b31936028c0198af300b2)))) (q (q (ReplayFast.packedGroup 6 0xf062d3815a87170c744af433787121abc3d242dd92da078c4c142d78a4203640e542c3899635441bc85250d1a169c69442c199ce19a215ec98303c22182144c6210cbd0a0e1f4843884e7053416642718f6a09963a3853484b3141c39242238a4e33420a0c381028108062d68dea83db154c2db41b7997e1c920dac5070c3a19b20d9ce130b4e39920cfc3790721061e3aa848a82db124427d416982c20b8a0a0c0e50f4d04fe3828750827b1aac3d841358e2e1ed2093c7b102431aac3314111878e13ea06fc0771a3902261ba831b07210096428884701b22112003c57b0afa31ba000c0df000e000401b8c89004a167409f4025804a2f44019c0df000e00dc6448001045608fc0448c2b18961acc0798766804b049c088803301be001c01b8c89004a000406585eb151a2a4403780890d6a1acc69580f3040608141aa822b047e1da46158c4b162e191410982b104ae0b5c0314089824200cc000823f0112312a093c0df0002167c721412181be001c01b8c890002167c3954111981e037c000857f1ad500ce0008033078a2bca06ac06f199102ce2ce8212811300940198af310f20222012c88b0003037c0198af30002014402a805700b22f446158c890b5634fa000c00701be000401b8c88800300cc57980b3004a00b4014802718e22e6c58b80d5036a000460780d5093a0b0c0aa40d58002303c2c58ca71896196c65882c704ca0832059c001181e10c4653803315e60f640008c0f01661acc06a80f30ece088a06acca70b2200cc57983d90002303c05986b31af20f042528bd102221ad469786b70db6035411180f31856191416a800700de00cc5798ca70002303c06f865b19621da42c48b17024206440e28105060e07b2090c00700de006c0068121025212645cd829b041a0abc09e4111800206ca06ac0010efa303a059c03315e61df40444001994e001c06580df0bd600cc5798a8d152200ac09a8c8900b20f640008071185602cc06a8088816715bc01586b50d6634ac0798765040a1a7c1aa824901650356003806f0d4e2f42000c03315e6329c09a8c8907b2164402c802b000e050458b81111856049c36f86e501e635e46fb86450782000404384a50326058407b80d517a104460198af307b2001c06f85ab0512089c6258111034e0002088c03315e615bc01586b51a5608140e68d67055e04446584141800e1da406f413581be00dc0034001820a0002093cca700662bcc015876504ae09642b7820501be001c06585eb151a2a4402b80b30de237dc6d340b38b26015c34f82ef054a0dbc031c2790e020cda02fc5250d1900de03983be800f018c00381b500c602cc0198af316ae014c01b8c71005a049c04386b301e605a4615814105de0b540b68ca70ada017c09a832680bf018c059803315e62d5c029803718e200b409380870d6a34ac00382af0586017a0b6c23f00c5059e15782048283018c0b48c2b0b2608fc6534063816600cc5798b5700a600dc638802d024e021c35980f302d230ac03182d505f20bbc322816680c7061c031816d0282331c296814082db001c0d68063989602cc0198af316ae014c01b8c71005a049c04386b3058a03cc0b48c2b17a21d9c16c8da1191216340b68c4b02d230ac5e882d900662bcc0cf818716ae0744031416d8326071c0b684a51bd5061e06f8687196905060038129016600cc5798b5700a600dc638802d024e021c3598d7902d230ac0c3818b00ee1294644859d078102ce5ab803315e603fc06f803315e600dc63883df194e167c1e98c891bd6129469b8bd102d230ac5ab805301661acc162819b038e05b416c823f189502ce01b8c7100662bcc1e98c8907be329c69b8bd1005a2d5c02982dc806f001c0b48c2b00662bcc5ab8053151a2a4401b8b171a72127465380b3181e00ac0838569010e0f8414185ca820f15bc015859300a61ad43598d2b01e61d94102869f05de0a941aa827104e6035e38786f504bd02ce003804b093a162c72b4037806e329c003804b17da32c42b581691856164c0198af316ae014c06f849d1cae15242a5858b181e02cc3758db1042502ce0198af3004e34ac0e6820518960abc0da8154814b155473240379a72001e0b48c2b00662bcc5ab8053173600a406b8c4b034a001c07b808301a62f441608b5700662bcc0298b9b0052035c62581a5000e03dc04186b51a5e00dc65380a518e2037c2cf803315e60694014842d09120af40a040a5806e329c2be8594806f035c625803315e62d5c0298b9b0052069400380f701061ad46958d67181e00dc0db8c70806f05a4615803315e6035c6258b9b00522d5c02981a5000e03dc04186b301e60bbc10980d317a21adc36d83df060e102c6448e6703d9001e5cd803315e6035c62581a502d200a45ab80530166041c0528c9b0202020c35a8d090716329c122820118e2001c01b8b16871700cc579802900a6069408080830d6a34ac06f859f046a303c15c8e4304090b062ce81678b26322469b8ca681a71acc16280f30d6a07d426b82d90246151410780d302cd08060198af3173600a406b8c4b16ae014c0d280a51936040404186b51a56359c60781b78b1601340db40a580662bcc5ab80ff173600cc57980d7189606940148b5700a6020c35a8d09014a303c1008c71058208d465342c180662bcc01483df0ada) (q (ReplayFast.packedGroup 6 0x34e454582d1149e0afc4d88827038e296c0348a52800f02840038a47008e00cc0368a588067001c52380a1008e0e6c1108a4b008a297c51c81bb147a00ac080805301da034c5308033010e041c7128a8281a707040e181f900f2008a050c04514be29bc2bb8039072610fc27784f9082e088452581f3000e291c51c81bb0386034c07b8119147a0f740298087044e1ad435b82551a1234ac36d80c7039e104c102804307ea0fcc1aa8a4f090a0ad409d81390d42028406b825f03921bd40f785310e4d034e21f84ef09f2105c53782211496011452f8007148e034c6dd8255007628f408083dd00a6089e2bb80391b3a080a110c221044d08e64dc8202844f001c523810f1a0601c45308007148e043c0df8227050a03c2113ca770b3a01940038a47021e340c0338a3d07ae06fc54484230f1e03c2110c007148e10fc08780d3038606fc039828d01d503b651e81bf14ee0f5c15e40d389f213bc0e180c5017e011c20b4045911603b4530804500a2088451e83d707c20f743ca8a77150629bc52980731a72292c5278101005208e402a80d314c90886022806d14ee0f5411d8a82808b001c523804503ee07040e18d31044e008a076c1c10386222c0768a3d00d608846988227873a29bc1e78a7681db222c0e081c307ae0f7453b8a6f00f234c2003c88b000e00ce0198a3c800f001c52581c3037e019c07642218382070c50a4007800e28f41108427084a2a242438a768443001c51e843f09f213bc056841d044201b453b822714de01b453b81bf057a016c1ea8a82844f0fdc1e78a2a8443001c51e843f09f213bc056841d044229bc1fb898684431fdc52d4007844e29940038027038200cc110822b092a297c54186b50ade342469582050b3207346b382af14de2a2c527804b093d089e1138007806612546cf800680670f5c1f083dd14ee2a0c7128a6e800f027c07e805314c2058c54486c514a607d401384950d6a3424695803305de37b42a28a830d42048c11f8a4f14ca001c11a8a5e800f10fc27c84ef015a10742cc81cd14de001c02583b680670b7c019868115251b1653080530f2a12543598d790dd229dc41b80f305de0b5436248378b361314547479587ae0f8453b8d3715051b163598d79038206fc3748a7700ee12fc0c8469d906e12520b1c2750b2e109c3ca40db83ea1b140798213041e036c2a281630d392a362658dea94d3002407a4589837e29a40df858894db0d1427a868e94d321540f1886a94cf070470a48918b3a2ff22c4c589112122f62c18041117929761ea83db14d1296e0e081c3073601040114a598bde346a522c3cf14d928560fb803f004523ee0e081c311f634c450a4a438b421a4250ac027005a29124ddcd130bc507b62bc81ed0bc926e6391821291f700ac0138a42841b012410648f98b3e38fa476c49b076523862a985e4917b101c1db45ef8382070c2f748959b36020a445c1bf0579015602a8197010521e602a81971c9921ce28983631ac915ae0f5856a909b1c2438e48478b8613ea163c1e910850836163820c8fe30e6c1cf84168fdb189c31685648f730df4295818503a91ebe2aa85490c711ea61be817503a11df621a876f8d5a1d7a3aec52b02ee0752308c37d030607422c4c85f0ad70784488438b98be2b741e98c7885bb0f3c1ee8aba857b0af46b982bd12260e2c16e44e786a21842106c589041910ae28082710eb90e2e1c582bd122615ac215417b8ca205ea144c30d051110ae3b7896d125210ac1b684cd12fe132c4c084750a3e143c1a881bd0a4a1a4c205846912fa25ec1f485050efa253c186838914ce1abc273477d86c619f433d85810bca189c2a985bd0d1e1a241bf865288571dbc4b6898512520d443be89850cca25b41b687ab0f621ed436a874d0eaa0264266897f0a0e18740de84cb1302147c23a8713091a04dc0dc815d039612ac215897c8f3f0d441c4438b86460e2a3bec1b50b210e2e1c589128817143c29286930a810e2e17f894f08160e2a3b7ccd712d91c3e1bc86970ed11b8e28786e28d0f140c39242c384921dba15ec913053e0af414f86870ad624a41bc86971aa21da42f582c3130a1c3c2e98861129e187c6b687b30df21e3430181090526184449e42c38d2e0d7c287867b05860d7c34c80888ed70d7c33e476986b60c841c847658492036413c47378b261ec20bdc17b05ed1cb6227897c8e570de434a83908e1f0d644c2470581b204fe13c813f08711b8e34c867c8dc3142433746c98492035a34fc61307711a1e489869f0d0e15ac49487f10fda0de43a986971aa214944c285eb0d1a0d642e9863d0d9213f4286850b0cde179c4bf87b10c3a1aac659865f0bd20bfc367c35b07211b262b58929130a0d642a0843f08d21dec4bd46bb8d2e38ea353c70f0dea097234fc8ad03ba260a343c8ad03b22182334c6d90e051846124825e8bf314243ae43fb87d20fea2e2c5230a8116c62c086390ab617922cac5250d21164e3aa848c8ad7244c14c856b12d90f0628783650a4a1a4c1bf867d0d1a1a3c2ed83c08b2313344bf456b83be0a6c430456987461062205c2a5081512661f9848a8913160c72b44318e0e10be321874e885b336c336442984360bca210c61d0a0e197c09e866c88170dc426584cd130225fc28f81650c8611d42fc43ef8a1e19ea1e2c3e907f1) (ReplayFast.packedGroup 6 0x139e03484e68f2b07540378cc68f1f00ec04d478388ca1e062da86048efb0ee427d476d80d20632214c18308510bde0c282f680e314b41c280708e570d4c33646f98ca21a4237ac34d0a5a175a374c35112651b9e0a682ce8dc716d433146e199d6056a36ec209059d1b6e35e82788da30d0c13646c58bd618f424246c18362075235fc5b50c0d07ce1f483bd03e502160b980848d7b17b44ca41c183820aa466f461981d218622fcc69b1c65103e26084d0826b17e409a840e8d6f0c1c4b446b5998e028c2a246b38a5a33422ebccc7014e1512207c5090bae103a350c36b06da26b234ec3ed0a8901c63b6807102050d1e2a48e46842303cc108433d868e0cf4165461981ce008a2f7c1d519da06322efc2ab0c3116ae3c6871e8b330aa4011458f8706040a209c64f082516261f583ed04a515d61b5836913bd15be155834c8adb15342a486528a8b0754663854380de03ba298c01b031913b6391820489cf019c278449f814e094a24ace3300620322242c52d070a1a42213c5f30ac9104e3258564881f02c422383fa881b114c30143f78be2171a1fac37d06990fce37c84e6877f13dc20b42c78ba21b820f8c0fb03e109ae12f826a82c701740b141ef8a2e33a20e7c1d903dd041e2ba81ce808f041c023417b86fe05ea02ac1eb058d00a601480548697045c3c142e5825e0b92069c11b01a501ee297807a8167019405942c586be1caa15fc4c10db90ae61ce8542856b0ddc3d3428b86a63372140c35f0dc501e603c8d0e809b013436841d786f2353c0eb868c84d714b40648e3319a2169c329425f86ee1d720c7c525031d08e60ba837d05e5089e1a981b4844b155435c42218bbe3522101c401081e13ea0f9c51d08ea1df4255402f80e600ba0f7c1dd10d5073e15f82048393002468d41bb9c36346a08cc88b023216d451d4119823223e400341a580de064209cc06f01e90466003857909ea0d1452185b6810f021c3df410794ba29cc1e88a6a81f300646d740ed83c6228206dc85b0276210a069c26b081a031205ac04b14cd02be32882fc813b16ac1408608812703fc0828a40808f011c53e40918fd6078c4064087837e1f540ef87ea80f706fc2b58588808f291453a40339b7e210a018c5a70be900be08b8d02800f001c53f8031001200cc537888b005e292c039806700de29dc51e8a5307b22a0c394857d1a72386c5238e57149e2a2c11a80270906048c0cb8a5f008b15d415f80ae805f021c530888b006629bc0188051000e29fc0178a5300d201dc51e8a7707b22a0c394857d1a72291c01380f9046a08fc022402f806629bc0188009000e29fc03d802f147a00ac0138a5f148e162c04e402f80620244018807b006629bc004800714fe011c5238093005e034a03dc03314de001c53f80b5037e01ec0e3885480f7001c53f811b00f5034e5338a4e80f700c40288091147a066c04186b3058a021c0ae80cb00f629840198a6f0012291c04f829501b609d454485a91bd617d4252854b1bea048c35e8a4e816b03dc02380fb148d021e445803314de00c4028800714fe01c403c806b00ea292c53b8a3d14a60f6454187291a72386c5238a4f1516009c07c8197044a13b452f4033837e0af4018800900320d141a48033147a0f7c1e98a8314ee168c0698077047e333c53282f31516195c2db8a8f0a9a1b9a01fc59b0f0100ce018806d14ee0f441208a8280630cfc1a480331506021c52380ed006229bc05a8d031496222c1ef8a3d007a00fc11e8a4f14be299416480fb0572216a05ac0ed1a0600c45378033150607040e1888b07a229dc1ce83bf0046292c0fc8a6106960d14544828b04ea1f72018c031147a08f453280331506381432d8a8a806303b40188d03149500c60e181c1073600c401181f914c203b40438a4700662a0c1a58345019603e43e183d914ee0efc544828b04ea1f02018c087148e070c0e08d3114be00c40768041009628f4527810707e2340c525809f01f2014c0d08083016a1b0435b41078096293c0208a3d010e0cfc0e181c11a62297c0768a470692340c52580f9020e161c54582d1057e216a083c1c3038234c452f8041147a012c5278087148e03b419f834911da2a2c16882bf020a216a076c087148e00cc541800714fe07040e181bf01ee047408b8a3d149623ec15e809f00a60f641ef8a7714de34c452f856f14b2012c52781a101061ad435f8d2b016a08141f882bf1516161c4764087800e29fc08d80331506001c53f81bf008e29bc043803b147a0f7c15e408780662a0c0038a7f010e29dc1df8a890b1e0e740238a6f0ada07040e185ef017e034c01182d304aa29840fb8a4b14be017413a80390471035e3918202810f00cc54181bf01ae0af2023c047010d035e0038a7f07b20f4451e8a6f0076021e2048dba8067001c53f81bf1a4a090453b8a3d0066090451e8d2514ee01640df8a47045629842ce80d71a06292c04380f919b21a7206bc22b14c2001c53f8d2514ee06fc08b80870579028602180be810f292c04382411479021e0328a470382070c47d83d301f229bc69c823f1a6215f4022ca5f149e0cfc1a48a650592069404186b50d6634ac07981cd011a2a2c547860d093618e2019c72914de0f4c15e4007837e0af41108a4b000e29dc21280330142011452f833f069206fc1ea8a831c0a))) (q (q (ReplayFast.packedGroup 6 0x339e1bc834c82ef15742ab852d070a087c66881d501ca17d40bb4ce38bda330a539c2ad14e50fee22283fa99bf1a544394a5994b2089a66ec5f50909336e2ab85610ca633661c2875c99af144c2514cc98c3a10b2615c3850a8910b61a9842c8ff70d5c66d82588fb71fd43e5880d1026079c3df8cc90fb630ac3fd842b888610aa664c29d0f9620340f487ea996b15742a7839f0736105c6b78418996303bc10f4caf8fd6076c3e54ca788be1efa64dc50f17fd322658c80fb16b1207e2e885d3103d12e61bb84b898e31efc0ef87d49897165c26b4c2b8a321fea0bbc5570ac205dc47c4c0f8702331a605c44f0ff51fc628687f0980f1c8c0e64c058aae153c2db47c387be1f0a601cc630a7e31d2600c53d0a7233aa5ffc52519d523b627b88ec91c3152447042738c5e09ca5fec3590ba6140c3374a2b88b6113c515472b8a4a11ba2a3c50f0e550f2e6a681cf10d5085e6a58b2310d507d60fa860b05be151c1e5821697f32c6c367886a97ef03b445b8bf5923a076c4bb472b86be1caa5f9c53b025505660a9876902b12fb62ea85d311311e16288878509452f96293837703a92f7e0a085f4912711842338892974f000c65082bb188d299600a8a6497470d6c1a083908cf30d7c33c472b8d3219ea139c2a7062e09ca312cd7f0e550b9e1c0852d043e07540b7861883af075c5ef885e83af2f7427f88670f761efc5d38ba309b6136427e84dd06be1cdc34a83790ed60884439867b05ce176442b885b0c36189442a81d70a5221944348bed0d1618f4209885d02ca0c0c5f24bed8f761efc2f5842710b2092406c8373027d2fae180838897cb197c2568be38ec21e8a5f0c5a31bd52f7e1c384db09b22c6c591852d070a33440ea875d10ba057443483070c860da425687630d5e1c34171832b07112f7622788648b8f17642e347378bba18ac33f462384b2188c39b46dd86461b721fbc25107ed041e01a810697b700ac0014bd18faa07743e5466d86b219b2599cb330fcd024604887d49003200430e8812975b004c00480be97570d8c33f434186820ce41654ba9825a054a5d3c50310d92e962818984839f14bc0e74ba38a02218a1fac1bf07e92e8617583b30b96161c1674b9b8a0213fc4c441cf9a9a073c2978d4d10a9073e0e7884296db0d8c3f6867e8557145420b42a985520aac3be4b6b83ee07e41224b698412013a05cc0b900452d9e153837f05e52d762818501131d125e2818501113105b624b816c96af25b40f58860966b12141c284c503a92cce0f187d09663140c27f899c81db03b4598891101db07a40764b3183ba22aa2c1c58307652cbe0a4804e965b0d441a98934964b02c448a46c3854e1b0a591c52f00aa352c42f4b1f8aaa0ee258dc56b10be078c42a459999ee16641a64b178aaa15243194b098a2e12a2298c0130a612c1e2b085570ca52c1622b86be85cf0e141734a5394a61c92581c5131aba19ea580c379065d2bfe2f9865286330c6418f82ac81f32a2407c8564952f01bc0c441a5825e0d32075c0eb03490bb61748326825f0bb4097422d845a1b3c6a583850a5a38cc0648a5b0b01042657f810902162a5a57fcb09020a2af2116c299045928f60058a3c81d7006c00a80ea95fb33ac6c440f981f2007c075422d81ee08b43678a3b94b60a82173c1bf147508b6173822d1a9a0a1e19282c4845b0de4173835f037e38cc064852d058a087c0ea822d13760d34197812f825e1eb2116c28704590b9e1738afd14b61b3a57ec0f705411eb630a82ac85cf1eb41bc876912b2268c4998293128e092435e82e68f5b352c6a689a312660de419789590f5a296c4a347ad819217ac12482e78ba60d643d6428785ce0ba41a6828709e108b617382e9069a08b427841d181de0742579c1bd12391b3e4bb81df12390cbe18f86ce84af0d5412b82bb05620cba549c5d315252aee2e9828a955f0d4c337469d88ea0e9424544f389e61a72549c61f0cd51a8e1ba831907210ade37b86a3056e0972110c36504412a461b2834c8433086418e8238951f0fac0184a8b8a2211bc20e4a89803a005c0754a838c86197a413c385037e33dc413867c943b006c00a80ee904f176c4134a118a2213ec20184a2941328745048a10943b0c341818a1c94ff325432d8ca094fb0d5c1634a3b99ee28ea37cc37f0df128261838a0894ef0a141504a73869a26ee143822c8f3b1ec4187879c8e2b03247198581997600c2197c7150f6e19aa13dc581137509de13d832f04ed29be0b782ac8183007400780c094d70c841624a6786a20972213c5f1084d2996004815280930b3402482ca94c3007c00880be94bf0d8c31785130cfd296e52d821e94bb144420f84f70945296e14280c894b318740934a5389b612b2527c57f0af60b3a525c55b0aa6194a523c70d0f49082e10582ce948b376c3354a438a521a422c2c5850bc529062da89828307060c0be802288ef144423b4a3d801203ba116c0a7045928ee28a8d490bb2209a51cc4e7013505a63218168942b1eac0da442986fa10a21fac2a707e926e61ac81b4935b16241a646dd82921b72272c51d1a1a1d3421c84e509590bde15382f691f717b435448f98ca61212476c511082d1b6e37d86da911714b467548378b3e290a413ce33019214b42d386e08fef0ddc1c847c387a22b423e0c2a705e5) (ReplayFast.packedGroup 6 0xda426382fc8c4b04dc2c9c5930f8d008609b87c70042164e0ed87d0804307e409b8385094a1f1c2af85590aa2005c01081e50f762f7c10f8e1d090a044c0c685b705d22daa0fcc137070e20ea09bc1370fc60c1c407836903f20bf63fe82c98a0e33220fcc4c9026e1f8c18381f90ab2158c32988030c86164c0fb81fd1486053417e82c88b2715442b186350fbe210462742fd86c221fc3eb800083f3203c09b87e3060e07e4401864304721ff426688090a061f2c19187de8473141c30e862483f3132c40481e319b21f4209bc31d026e20744014137901e07e40fe81370fa208e4111817506fa0c5c40482fd0fbe140c6814137863a04dc0f18808826f0db440781370fbe164c26687fc8b270c343fd4137901e15442b181f7099a1ff4319850708ea089c30e82cf0f6204dc2c94a438fc6200c3fe880f0ab215442b186330ca60c1c321861d189d20ee41d87c6945706fc51540af86fa07e40fe8185015d28ae1c28cf6911715642a885b690ff157c2a885e29083187c407483f86ee0d7c67b483d9666202241dc80903d21f9a077c527002e00745f781d5070203ba41ac7c703ca1f9a410c55f0ab21a344108688903f03dc40f87d08faf203c2e987d6904b345c2fa80c88c9b17b43264821870617d2060c00f003a02fc11080c0903f1f9c0ef87ba903b07f40bd42f386720bca141c4450505204e5f6887d0ba221fa406c44f08b623f2385c7470e1520061bb85270f2a2f9415a81bf06be0a0434c839104c605da1b8c1650606190c1b88cd28fe3004c00487f08f4f149c3a945c787021e9a128c2510b8d1fde2968c2a8feb0e0400847f18a4e021407181d28fdb1f14346464d81b22d522abc64d0c92155a3f5c5250d2e0de434640118a4e1e9c00881d48fb70d8c33d47d58a4a143c34687c50d1d1f2e30f830d0c49035e015805701ae0bba30ac5a10c2a155a029c05301fe069c04140438146010c00847c58b4e19f42de815a8f7f01cc68e47538a1a11a42a040d58d86194a008c01101a90b9e00882e68e8700445b6459980221662345c0111605060e0088182810b004404244278022109a30cc0110c31104e0088412828b00440a2462380221fb21e0c011078115960088db48ac300446ae455d80221d4a0adc01102b5155e00885648047004401145539a36154c1e3454f86d61c0438f8388873b127426941d180820ed20d4c03d00d206a404d40b986f2290a023c047126502de00880b7017104365af8aa1032a2a9a048c00d1be1021e2308a2a808f24240f18926802300442ab854f0b6e07440868087008e0af2008c1d100220242043c1d10996021c1ce4091821a024222ac7550e850e76292855c873714ac07242918a4a1a22023c39d073614fc29e804683a30744148880c83a311540e8455d8d1e1a241bf8b0683a300440e887d488ab300400881bf0fa9105e1bf868e8523004467887ea8023004414e8290882b1b043fb439f8a5a0b92148c417101a0a4420b880d021a3482172c6951a9d0a4668c87ca83a3021c064417785ca0d32086c087090a14b466d4011853e004420b846e81870de4345401f8a0600661388bfc80230064008888b0579004600c881d0022007c20b880d010e13a420a85151076298441e844f057a174c64b837702ee17b441240198186301400c8d08818700445308011003e105c406810d01322f4425c84d4803f0e7c1cd84191082106a00cc41708c22032008c417101a0a44602855d0a9e179400c839d073631ec6308c9107a20a7c41a881d0022007c0618b0d0f89006620b880d0032004400f8c0508aa342414f82930f9a34841bb81d088ab20742ea8834882f021c6a8440f87aa0f8456140bb817610621d0c50708ea04ec3114291852220fc22a883a8523110c224883481cb0394607417781ca331a023c04717fd021e043843f0aba155c0bb840b05221fc41d08bdf194e1fd21d0c43f08160a443f8854f0ac20e846008bff0a161fd440985d10c66200465943a18aae153c1ce839b0b6e011c15e42918aba153c2f0850d196905de4068c0b010f0a4466b808702ee0e8404885570a9e0e741cd8525081e16dc15e84170a1a14ec40f8c7b18c20f4464844178022007c4108541017e11a4063440f8a1e326c19f867c874305dc66b855d0aae0e845ef8c7087430e1429681d5111606fc20783a10a2233d43ed4177810e335c1488685082e14f440680910fd607ac67881770f7d105e4458ceb000e105c40f86930121105e445839f0736105c29f8090810f0a442ae854f0bc6210444585e519ae024464d840b08d2021a420c55d0a9e348c2f248218aba153c2f1839f073633ac20f8007103f207c41085d51081335e2ae8557195f0a4c2fa440f9c6614b467a840e86330c641a6429199ae15742ab82910be91f5665787d499af1efc2ae85570bea335c406828f18e314943df87eb010e31c40f28c0119ea1f2a66bc1eb051e1faa1d0c39f07360e84249816d19ad29862ae854f073e0e6c53084190836348e28a85e29a431efc0f087d49a33079c3df4d1781ca087a689c353058d224e22d88929a130e741cd8d0907160f44687c3d9158934261ce839b18a61f0c63c4d0589ca1dcc29a4d03861a187c31e86249a031d2429a4cf59c66336e6688cda99e307a43e5488b837e222a0dbc535036e1dd2189c3130721)) (q (ReplayFast.packedGroup 6 0x202c281881106be13f431e86430fca1a54061831b05f2027433e40e381c60384011473d810a387a219c4330f91184607186108e73387c3e944338866057c1f187d2886710cc0ee873903d21fa239cc3950732145c2558d070eee1ce429a844f0ff11cee28985928e731f4c28085030fe62044254c52d001d10ce1e6880a87c7057470f43cd879a20141f18d510bd612a43f5863d08661fe2388c249027d12a63f7843f07c61aec28687f308821fe2219c399072a0e5c28e84330ede12a21c7c399072a0e3a370cbe50d7f13043f543cd879a207c3f743e58a1a1aea1e6c4c7079a1ffc3f783e50d7e1d5c39f8393072a20221e6c3cd0eae1cfc1c9839510121fba1e6c3cd07c6131c29187f30ffe1afc3de86990ea51afe370881087cb14141f1839307320e5c14085470b92186c1fc43cd898e1ffc1f184cb0f921fbc38883e50e761cf41e6878b0dc2204414085c90d7d1b861c983990dc11c463f7844d0ff10f8e1f187e88d9f0e641ca87c487c70f8c3f887f287c71b3c1f186cf102e1fbc2da852507260e541c280370e2233443ae84cd03621f3c4148307185a206c61b47118fae204401087bc8d9f1c443f785b5070a00dc36780c90e72207e22587f8903320dc2db47398a4a0e4c1ca853f18a6206c63c46cf8fde087c06585eb0ff20e541cb844b103210dc6868738806f087c01b86ce903720dc31d48179c3e206c388c817099a1c4240dce1f07c70f8c40b84cb10221f3e3f785b507260e5420586930b0631745f08c6c87c71fbc2da8393072a13343e7840b0d2610fc1f1873d0f16181430385eb0b92183c6a44817902e1f4a40cc393072a16d422583e28c9b37ac68e854900120eda1c7c64d071d0f961c9839501020f923e7c7cf03b6206240bc1db0f912056020880f80da026a22ac5ab0c0d0fe61fc845509151fc63f883f1037a0e4c1cc8395072e1fbc22b880f0f92133426587ff100a141428f81870b6a20441f186930e721c9c543848114e1203e0ed87f0901316d41f147f18fe21f4c1f885bd8d26102c0648e330b4e11ac5ef85bd10111fc64088393072e17442848353058e1ecc3a087f107f11c5e38b8790901303242e1855b070a387c7198527037e143c423867719da130424883b88feb1f8c1da47f188ae111441c4345868a0cfc0fd47e7870607ea3eec353088a17b43bd47d783ca1f220bdc2a7062e05ea388c7110ffd1f16326875b09551f0e30e8d8c8e871c9c50a471187260e6430e85071b1a089a0c3c507030d1b8630e85070915061e1c98399072e199430e81870e5d035e16f80d68d171f0c486464d872e0e643884625860e0c2418188de8b0f149c0c181d48b07143c17e867d0cee0ce41b185871b8a017a17ec4070b05003e1bc835f0a2a003c17e4593801e164a311c00f0c49094600782508087003c0214619801e1fc22abc00f0aad17d600787c48ac7003c3fa4011801e00420fdc00f03f502de00780b685cf003c1734561801e1d0a2afc00f15f91576007868a8307003c0c14085801e0212213c00f084d156600786188827003c2094551801e1b820a2c00f0289112600786228783003c1e041f7801e15820adc00f0ab903be007815a8047003c011404580c238d201ac035008903062818519089206da010c4690815007628584d2802f0d8c31c400f801e0a7c007855f0ab2154400b801d004220b4060881701de20cc14d82951036178c2fa882301ea174c32640ef83ee003c2b180ee83ef20f4060c021105a003c2af855903ee28ac10f80c11a2e045c08785f5104617b43eb882f089e000c587829b1036096c34d8675192d1f5e010800f01821a4c4198d17105a208c2f6821f01960a6c40d86a9089620aa3ddc5d30fad00863dd87dd0042158e292800f0ab2158c349840b1042047444584cb0ca60c745b547dd8f7620f4007855f0ab2158c70f8d1719b205d42fa88f88faf113c2818cc28f77003c41d802101df1a4c06080ee83f3140c138825881270d84361400f801e024c40741198d7213ea07cc38303f1003e007809300421f9a007c017003a003c658800f02320e3452d400f812604641ae838d0f760a4c2a8855f0bc6003c00e80bf0ab2158c07c87d71911046608c80930abe15443ee80070532178a3eec1bf0fba174c14c88148fbb0a4c0e287bb0abe15642a8856301f21f7406681e110121a5c5268118903b0c34216480387022a423fec5150cfd1fb62a483b6808b048c02247e3801234723efc5030c3e35fc3924127861e187c09387c68fab15ec2bc86768fa30edc72b8405880a0ff46cb47cb801a00240c647c3923e096448c461587b61f0a0fec1fd0c2909ce1b182728e6f145439b42b786aa0ada12bc25b04ad17be3ca85ee85530d2415447c786aa2a4a0b4c30902d11b3e2968b348ad715ac367463586ca209a128c5291a8a09442ab46258a52164e1af837905fb1a543f682e483f71a4c3ea411983f607f467340ef8b261f9a060c55f0ab22092049c7bb012603bc40481eb0fcd024e14983790d2a0d7c67b84ef01ee0bf454480c10ed60e4404985c9047a04620fcc5250d1d03be2af85590a4a03bc65782e481df207c20582fd01ee03bc29f8e33098207e441a42fd837e20fa0fcc5590ac6088c3298e32826f17b409f40af8a4e0752010c1f9101e04dc3e383110042200c31280af0fc6) (ReplayFast.packedGroup 6 0x1b3a18cc8af03ba2452161c28310760b0a09bc45b0a320fa409b42c38fa614bc1e5817f05860b9641a88a4858714bc1e587d30dfe228c16188b882ff0de429481d502fe12e40df835f0d2a0b14172868d1376192418c42c38586210a37fc4b901960de429481d502ba1ee40df87d303ce217442b836f061220fc1af869505ca1a342f589bb0c7a375c1a686ff054633f241fc7d3030f215c436818710c920f622d836f0a320fa4388c5ed0e2120ee14f82828fe71fcc0f081e7118120e6124837307d21c162f68704906b079c42c449789fa188c24b420b8c62053c10548338ba21754464481f8ba217544d4409d888a207a030c061013920be2338bdc8b0f0df42c342578cca095a04ec59b0139209e3e9887c85070a0c41381e9115d20b647e8451109d0a0e22d828290570d8c224867a9053113c4b8482785062096227845b144d208e2e88aae90431304278481f8bda1754301475186a23602141c81f03d214bc5fb88b1115e22943dc88a9060e0dac1f48519043e032c2f68283027e1d4419686af1b01207e4b780ed0a0224ec4b8821f0a32032c3ebc5350bda1f5a189c37506251fa63d687e881af166c06b481d95ce2f2c0cb8b92878716741e1481b8caa328240bc6730bb60442408c621138513a62748e0e8df314a437c46cb82762292275c5490d95033606680d111850efe27583be8fff1ffc719480b8a2a1582404c42704a120162818978900713fc4b942ab89ee0aaa400c7af199d092e12588028fff130470f40db81b6219a2e1c5c301520f1a312c8010c4a1ffa400c62506220c3446e47ff91d60c3c50347f99452284c30e8a0e891b1874246438b871618546878c528acb30cc56083d31875019e04d87cd00ce074a1a1c3430f2a15923e9c7d30a5e0a645fc40b98bd618f405c47f3909e077443a47f183ba21ba3f7c5b50cb91fa62b2834c8f7b117428c87bd0e9235523e9c29919b22c8a3ddc5bd0d2a117a0abc0150012055a2dec8690fa61eec22f85bd0fcb1a4c51d47e194ee087a2dec7bb08be16f43ecc69304411f5e3a482828f9f17b46eb41318c2604c41dc47bd8a3203443afc5ed0505117e22f89a08de71754582445f8f9e0a4c22f45818a9a1bca23ec53f0835117e3e7847d0b02117c43486970e1e03c43af84cd0f7a1f5a2c0c7cf08fa160422f47d78bd22d6a2c0c3770a4e35442c087ea8f9f11f422f88690f9e1f4e3e989748f9f25d41a9822312ce0da43e747d383be246a3e7c30707121c6c65f82270f9313344cc47c5860e36023dec61f0c3a286a23ec7bb070e0a4c23e47bb933e25d40f588688e7f0dac39f447d92ea21a414c847d13251dee2ad82ac8ebf1d7c4d580d1138111f623e89448ab715542ad8cdc88bf268422f88b488fb137c49841f588fa395a04ec09d03e91d9604e8e4088bf117c0f2886888bf22d422f89748ae715cc0c446ad8b6a198222fc6ad10d2117c3b286ad056a2f9403780cb06ee14346a886970fd61aec2f5843f13261aa4498835d07220d2c174853088bf21a44c5845f0ecb076448d445f856a032c6a885eb08be25141478993026a24c222fc5d108be1dec301832d0652332a3afc0cd019e27ea3adc5791031137e2f680d11ba50ade65f8665155e35f426f82b68e7f0da44ee473988261212397c51913251ab6356899e8e4f146448046cf86b21eea356c8b503ce21a22b7c30f0fbd03562b780d484d70e140df835f073e1a5413589bb1c9e38ca2fac61d05810b2618382c88bbf187c40e455186ca07ea23ec00d077107fe1b185c90ce207fa21ec4610f011056293837706be1a6420a880083ff0b440ff8a66886716d42258cb88857102c23485bc879b16b468884c5073301cc278439786fe192c348439588fa177a1c9c68f14da0ce42a884fb0b7e19f21c7c5ed06e61d9219ac69b04590bde34085f4830f146421540c3870a194417b409d813a20141e6880b07260e641ca83970a52030c3e981bd0a360cd43f48379071e061c40886950e761a343ff81dd0f9210cc397875509161da431087e0886712f453d4187813a20141e6880b01861f4c28d81bd030e1ffc0ee84c90f910e3e1e6880b09fa140c2c98810866b030c39f87d28187027440280c30fd20f3440581e919b21f22061c09d100a0f3440584b91c3e0cd434a88110ff2140c28c80c2866b130471940c3813a201406184c101710cc622785348187032c1e6880b0bd61fe41ca8397087a113c680409d879a0e641ca84331016145c06187e9013a1f4c2968e1f19a205743f284ab0d5a1d6c3b18331066a32fc386864305c60e3c17f82c510210e3e1e6880b05322ff43ec409d81861fa41bc81bd013a0f34405851708660e641cb86ad02ba05943f2831b058a2044332838f0e4e18f43d588bf0e4a1f82356c0c30fd202741e6880b0a2e10cc367866510221a5416281b114ad030e1e6880b03c61f4c1e6880b0a2e0e641ca83971c3e087c3fc815d019612ac3af86ad089e10d204ec3cd1016145c1cc8395013a1fa4061815d09561d7c35681e30fa60f344058395072e087c3fc80cb0a6610d2061c0c30e711cfe1e681e31015030e1e6880b013a078c3f4409d879a202c28b843307320e540618b090956057404e40c3879a202c281881106be10cc28087f30ec61c341bc869509521da404487d30fc20dc43f2409d879a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec6c040e3902601260a180491a2e2472024c38709221ba41a4821f019601242ba825319b2038a129c38709220e5470f821f01c2021404a83850a5a1e540b780b700e215d40ae80cb072e104c3cf871d04a61aac50189df0c861ab44f74413870a14b417f83f7998a082441b863b165d094e38c871d0df61aac12943978aea0e1c504879f0e321bec38383970f9e280c4ef842f13ad0e5e51a8a25085e28621cac575043e032c071c8d912061d0c4774049843e03840658e1f0a5a06fc28a87b90d66060c46c890306d61f3c380871f07120bfc4118363054e08241fa804901c616240d5434982862472151c62f0db9094e3e78a35144a0c1c541861b0db909462ec825283ff02941cb41cb8bda183a0a6c41b083a0ebc1f6802282870db40e2838709221ba40a18bf7039605344ac830d092e1c74355862b0aa1072e1c381c517ee0db44a38349039625640bd89690e8626520e5c34904920db40e5896906da1f1436d871883971be42f58499085905360a685d90bba20242ab86270729053628a8bab07ee202c31685f304a1050e1b681c5070e12445fb899f0a3e050c4b481650d6e190c3cf87190e361c1c3a686f706e20b8c674895906660a8c4cd8a5f029a07fc4394143852a267c28f8387038a2fdc1b689470aba25641b183170132104c4ca85ed1bae1c0c36c81cb02ba050c0dc455d928e0db4374842d0e321bec20986bd1bad104e4a3834981b2265217bc7370a2a17c42f982f7084e15740fb84791b721a143fe84a30692080a0a1c37f0a2a05340a183170f8222fc2d7864b05ee104c1dc867d0ac21a0c1f58cb690470c3447344138bb217742094813870e2fd23f2c2f70d191f7e0708099016206e23acc2950e291246248898c8e8709242f682790e021c7c3e2473b8bda1262248c49112ed1c5634d8636811f023c0114445888a0f1231bc52d070a1c52248c29b092118ae31084c91335177e06c875e8aa3290433144918116265414a8490892f0c343cf4491888a0fa4248852d19b2087c66880cb0aea267c49989470a3a1c42248c933128e1cec48e442d861a3602058c1430292008a045c8b7011610b4457815b0d2e22e42e882990161033606688d3019e22ea058c5e7018a02c458c448d8a1e1a642a0442d853e022a1fdc15b11710fce23a848c878311d43a1439b83be230a1a2c3f30f6502761b585de811722bc45588b7011602741c28551117222c43ee828d114907ee183842c813b0274455417f837a147c23a839a813b02744578353058e1ecc3c685d10921027604e88aa8243115c2da85fc813b22e445783c111520d9428786930cfa172415e867b0c3616d4582830702421e2a045c8b702fe027404581fb118a125c47941fb915e022c1a982c70f661d042e8850901620fec458409d916e05fc045809d11e623140a088cd043e1d6447a409d915e22dc0bf808b116e05041a288a48117022c3f288b8811705040fd809d011623da04ec1410116232446d836b120a17b404e87870df6183e10f80cb1bad022e0a0808a818f031c08f44978cce204a0bfc8af115605fc33388330a12208c3d9878d09232c1415e43458fba22c20bfc033116e05fc1a24337866e19821a2c295114905fe137817f03f723fc045c1fb0a4a143c34983450116125c1c9c68f0d1a02942d380310922194a0bfc17f1172022e292850f0d260d8c439867b0cfa134c31688e101160a4425a839282ff1f7c1378625064e183c2f3817f10663132307c5250a1e1a4c1a2860f092f0ce433d867d0b6205b431584968c1f0d14349850f0a4a1a3c34686370062124625a884682ff05fc47441fb86fe149428781fb0d260d14307818f075212423efc7df06fe22e43f9c36303f51f7e453837f0a4a09bc0bf818f07521a3c45c86378a4a143c1a28491806212ec2698847092219da0bfc69311ee232431b830d1b021c7c3c6809d120905de0bf81768eb3032c22288fa8e77111429088388e27345c5fb40b1908602c4451452b8e26051c2954713828e07a414f896e8d9f21343a744d18c861f7a18cc319028e07a44c384d112dd0c660a3831889a3051c141898b0a2e14b4268895116ba263c34387b50e8e0cc2268c2830a5e1cec26845e58a6a175e3ac8ce889331c6437d8dd685a30a740bb414783d2051a126c36107e9061e29683850bad024e2a2824d012614c20a3c1e70a020a0c297814705a2087c0658187104a085c4ba8d170a2e24ec3eb8970830f0a0c0bb829f030d0b4616880ec8737126438942d183ba0a7c42a42c382c2057c43841778a5a0e143ca8e1f043e06fc1af839f058a26ec0bb414785320a0c280852f042e03b44ba8d17043e145c4b8893b0196110c3eb40e3854e18bc168814f028e060c07184f085070a0c16188ae85070b0c1418319073614ae0f388628587179436782c30a560a0c1c08cc7104e22c43f981350a5e085c37f88b88fe70b0c36785e511620a0c4138b230a560e0466386ff0fe6214a413c7d31145204e47a884b026a23da3f9c13510851b3e2f282c3050614bc10f86cf042e1bfe142839e8d9f17943e981e7030d1796161852b01ca0a0a24bc5bf0bc90b0e0e780ed052e0a0e14182c310761f4c3f9817f092e234442788ff118e137c47e44978fa605fc0f38881104e125c44c83591026224c67188968c931d1c38144b98bda) (q (ReplayFast.packedGroup 6 0x7142ae81c5052a2c6a2aec2af058a0c840668297039d155e230872c8aa3140c49a44ed8c3a25ca24fc48f040507f60d78e1e81db0d8c2968381106e07f4076445b80ae13b410744519b222a5a224c8ed09450c665e58c4703322e4a189c45b10590b363e58e1e81db0e040df8e3908920b3203bc07702ed0336007831701d900960668024853b140c45c426b86b60c4a133c26b04ce0154007891b03c221a414e831907ef24c44d084b913250c6648d81dd14d622d2172c5ff19de1972135c26700aa09ac18c8321058a078414f87d308a109ae1338055001e0a7c3e9826b05c9025623085b5121224642e985f4811f025404742e585ca242218cc267001e0c5e14f81ce85cb247c25c891685a3140c48f427189fe2462133c055001e051c13381e31236099c0f180ed0992246407681e3122e14642278d550efe05ec357890f060e1d4414d890884cf25d448880ed12e203640bd829b072d051e0078b1a80ab003c0a3805484a3140c5fe846104e1051e14f890b03c2216202ac00f1216078c49d403189fe250a00fc44f1281003e00f8055001e051a00fc055001e00c449b893b05320ddc3b4825f0f760c84162851710b2248400f89488063003c02a8031028f0a7c49d403185ca003e02a8031028e003c4a686370d2a0a6410f80cb0d66254c1288a17141620f44e54251889e146428184b90fae27220a3c26700620c5c10f80cb001e0a0c12882d1028d094614185030632239418a88e3101a1f5a007c267062e0a7401883170a5a003c1284317806201544a64267862e099c0188055129a0d743598e1f02de0e142968795043e06fc0c38a3d069a1fa43bd431784ce00c402a894d02860942185c5171246256c00fc467003d0946128892284ef185c15642678062024a128c95b0972254a0ffca3d1091024e45381e710b500c6049810f006105de1e68b2b0909043e1918317070a087c0388e1f01c202142968095021e0fda068c21f0a5a0e1424f89bb19761212018c177053205dc02a809301a23364297803101ab0c8c133403186c21a6c01840d199b216f428b8361061600c40688889111a223c321844f1aaa1dcc3a683e303dd0346297869b0a2e25cc4b8846712ba03443de85ed1aaa190c196896f0ee6035438187a302d609dc30d82d9150505de0498cd9070a05dc3b487bb1c3e05740a186b3105e145c22885510c8607fc2f680d50ee61e1c29a86050b6a2e920ffc92d003e265a0bbc09300aa05dc1b1830b10be25c4068839681270154049829b053e22ac14f85570a56087c0708e1f0a5a0e140df81ff02ee0d8c2ae8a5f04a21b0a0ffc5570a56087c0708e1f0a5a0e140df817706c614542ae82a703fe05f44d6877c8abb14541b18795037e1f2c2f785890b31155e14f80c3043e032c1cbc971124e25742f6844f0a320dbc3e7832d0e0505de4bc89710972249a049cb230a5a0e140df81770fa6024a0bbc177072e11464368857097221921cbc1e7049f0e5c45c40d588a203442724031870a06fc0648e330062169c12780d48aa325ac4b184b912490cb63a38745197a14d2133c62f14be099c37342a390da2ff442b405580aa24dc02a836b05463364359821f1c3e032c0ae895312ae252c227851906590a8e02a82a284730c1c11c42a383d2229a0e5c3670349051e50b814711d1015602a81cb0aa20c5c49c89410a32336410f8e1f128a03840ae80850c86155c22782a31286175c6aa4557870e14bc38a455183d22292214c0a50b861df20e5c0550396336435984290536387c0ae821f01960b5c28b84f5125a24ac22785010fad13d628b826509ea116c4c344298396387c0b7852d070a1e5405b821f01c20214359807108510cb62f683070c86139438c87731b0214d4196813f89ba04fa27ac51706a209944b186430f8a1c64390874d0e8e12b426d853485af0dac4c9896705ae24c2214c09506460fda0e5c1cb03d222c418a82650536228a132c5ed089e0dac124821f01961f3c09f870309ba09920e5c36b01860a6c0f488a91162228c18387510e321bec0e543178f520c5c0ba86110fbd0eae45788b10a02110c29a4397914612e445843158a2e1c9a061c31501850c2e1538317061501560f5805510b10c2e1fa817508520eac27842398c8608e202ac1eb070e01540eb830b0fa616f428b88650d66387c10f885d02ba032c1cac44f0bda190c682430b80aa0dac359821f10ca215c42e80cb05af0d443a140938126387a0d2c1bf070a0324719821f034a387a15bc61f0cbe1e643cd874d197e294a159c37305ad095e14f8256856318242a48cfe84af25dc4ac804904ae268a12ec0d90f9d095e14d82571a2e095c12e830b06020e5c4b4425d92660d3c4a3836b1b02097438d425785360a5412b425d8ba6092415b42578d4219941a78af3008e0acc2e989470492097415882570d910ace350834f07121c6c2e98395056d097633286a7056609721e0c50707810976522825c83230034004819089df045c10f41a593760692026c04d048912460058a68883b0a6c2f3410f821e087a209c4ef09ea1f9453643978d6622da024c29b00910bce19d82f2872b09244a34349816e0532135c31f0589012614f804884a71d843c84049809225da0a1c26b043d038e19586b0809324cc0718d1701c60124374821f128e2654065836b0622) (ReplayFast.packedGroup 6 0x78c4864019810e14b405380190286097c04b838501d214bc23688930d66003c0a28b5d018a07f4360810906060992074c0191c3e05bc359805501d1051602a814881d3087c1c281bf14b60e34142827d1b8e121200cc0870032087c297869b14ee032200cc1450032021c053821f0a5a13240a580e70a2606fc074848f093613ec1e38a4b0b7e19fc19d821881d30064264821f01d205dc053808711261324359856d036d052e53b8484814f387c00c8511070a14b404381bf0a5e06b405384f30d6a13ec0b6848f08de1e12053c0a71c3e06b429683850032097c043821f0d66050c28880550a5e0b9c23783af029632ec2b68dcf0bc611220a5c2850909029e00c84c9014e119c0a540a7814e051604382a0814f0154053814b010e025c28b80190a5e087c07380e90bf205140eb81750ee5075e29a81eb1009052e043882f03ae052c02a80a706ce021c70f8385037e04bc37a41d780aa021c04b80a70296075c28b8019043e14d407380e90ee605140bac74d1c3e18f4288815d02ea0214256856d075e11cc6e784a28297029c0a541ef82ea29ba0a5cd871c65029e043882f1c3e021c0a583cd003201542978175025e292c2b681ef0a220e1429681bf09e615142af85a7014e03220f7c2e7075e06de29781fd16ae11bc67d838a8297006404380550a5e38cc24283850a5a387c359816f0296151405282ad014d052e71984850a220b9c2f985f102960ebc0fb82f7094619d423782aa8293075c28b885b036e21b209ac3030c861ab2053c3ed037e331c35a80a71c122a2a043c019010e087c26480cb0d6604d40a4814307ed052616b8974826b006404384c91a2e2512043cd171c3e0524007815d0d6604d40f7825302862d7404382658a2e06dc4b54253924a13d44ae41ef826a345c3598938826b345c10f8e1f0292003c0ae80cb0d6607bc09a814316ba05941298996826b04d41cb41ef9a2e087c70f800f02ba032c0f7814302ca25220f7c1351275052668b852f0292199c14f87148293052468b86b31272145c4b5892512c612a4132895c8293345c00781650d66345c10f80cb1c3e057400781350a2e05241cb8143132e26142ab83030c8617b4356832d0f4505264a484a9127504d61a78135124224b432187c50bda113c2728718826f10c438c413586d2190c3678496812f16f40a1845e803f18841384019803e025c49780191312219c4c88209026a050c4ce40979c3e057466c86b3003e00645cd80970286117c04382a2812f336404b86b3029216f470f815d0c86021c2f240318a6a1c2c171401f803e345c3598019131224bc4a189650062264200fcd1719b21acc00c8b9b003e25144b3898b1262264c018c36f0492087c0658136803f025c70f815d043e032c00786b3003e07bc018897112c6050c0b2899683df1acc4b78961028605944c7401f9c3e057410f80cb003e00c449684f5128100c622183e90a6a1dcc686874d08721b140f7401f801e0e1c495801f0e421d1c0438534803f0d5449f896f12c20c046c04019803213fc2998b31125e007c0eb81430411007e27f8b3109b213f426e89911a2e14b410f85930062032c401836b0e21006600f8cd905a2219c4cc82090a2e050c4ce892f08ce0062168c01f1c3e057466c86b305a2117c41782a28617215c42c885d06de375a151c51700aa14d43b987750e9a32fc0f782a3061607e4321896a85a3387c0ae805509520afc2de85170292190c0f787631a0e1c343bb874f0a6a119c42f42bf90b607ac4a6427392f207ac436427186062a0a00fc01f04be099e29784ce84a7145c1ca4165860613420a3c485014a29ca00fcd17043e1acc66c80cb003e0e5c49d401f812e003c1a7801f06d60c342ab83891ab214d204bc5170e5d007e49089411272007c28c83690a6a356424b4055828e140402a8165012e094c133829d03ba0b42133c52f19be2fda129c4ff04e2077445941658a5622ba04bc055028e140c04b816503ae079c25488b882cb0abc02a8560812f0abc02a80cd1a2e2c8a02ac14709fe140c157805503ae078404b800f1636247c66f8918812f0a4c04b8055828e14cc28184d909ba0abc14a8055001e099c15f845502ca337c168855106e60924382899682cb051c29984db09b220144888a5f04e617244ae82bd0b6a0594321860704a612b222acb310aba200a15fc1470a6613fc281852f070e078c023891f12320d4452f82730b92243c15e85b508aa1f120a3c575028e0afc59145619a2e033215fc2af028e03342ba852f0e25051e15f8147055e345c00742bf8ac20abc15f82670a2e015415e84610a6a1de43c685b50c0a17b448b42bf852a051a104c1eb12e505264ae81eb10b9051e2ba82af028e15d404bc52f16361acc17383830eba1b7404b869b0bf20324076c60d15fd025e17380970646082436e81491c3e14b41c186270c5a109c2428cbb01da0afc1224575855e16641578589053e15844848575055e2ff43da87470526099c28b853508ce21522bac2af0aea1626149800e8aeb0c842b082c5123d15860e285750ac214bc2c480468b5f35fc336458983c625e45fe87b50e8e146c2c44599852603322bac29f0ac2078443688570a36071412882bc8ac30abc2b080550a5e07142ae804703c6146c2ba87730b1320a429a457586e61bec12e89708ac3))) (q (q (ReplayFast.packedGroup 6 0xa6c49a41338c420c343718984821302ec084800f1306003c30f830d0dc61e9435781f7052a251a084c0bb0212088c266829b025f24bc11c89248213133415e861f061a16d4331879b0f4a32fc357825903ee03be14a8942804b00943d840bb8182256c4ab800f12b2248c05d890d0446252c11c84cd12a902ee1a984cd12aa187428381b500f61ec41f38755017611a44a983e912a102ee23a848b074602ec4a883a5129d02ee28680ba81cb003c4ce84cd13450306060800f00921334007836500921f9c1b2850f0d2619f433d85db0f5e03bc30482908183248c007804900420302066c00f08560122053c621074a16d405340c1801e0124266800f0092102c34980b9087e24bc49486210b6a029c1d2892a814f300c4008c6c813b02744d9861d1369027630f8810812b17544db4093881208c2044c00f0459021e007833480f7147c0de8665078101561de8c8c806304dc0a140258d561b8a00cc5d30ba22732007c03100aa0064012828d001d006600c852f00f602545fb407b80322c6a018c025003200c40078d17057d00c60128019010d009600c802503d2064c2978bf7164614b4072893b12e217b44148519043e032c19687910125009601282af003214bc018809517ee14b405380e51c3e087c45a88a501960614312807b069e360445887210a32113c2f6832c80f700640188095115500c600c852f16462fe43598cd91c3e16f40ae803103d60c3442e82a506d2190c17187090e3a050a018c0190a5e2fe45918cd90b7a145c70f816f02ba00940448365043e0e1429686b3055e257415286430606027406085130c6a00c40b584a1027e061a018c95d164602241b2852f17f201ec01880e7027e1284099825c8063217c4b7893b08ba14041b7803081830824433409d8c8633a45f1801e812700644b880930bda025e14a893a812710f44b64025812e009400c852f0ade18f42fc80970d0e1ed43a380930049025e01281e9003225e2012c097004a140c00c852f16462fdc68b88a5013a23d406088f0804b006404a80250fa6025c2de8019012a14bc5fc86b3019a07ac0b2885c819b05944ae40979172006404a8272804b006429780891172009404b871301121a1c3db86af03ee229204bc025011200642978713011222e400c88c5119a12e447a402581122c8c00cc025052e0062049c503012e0522012c025051e0062012c08900aa024c00c828f003200940f080cd03ce094a066c089003200940f088b90d0e1ed43a3829d012e22c2012c019051e02240e740198032003c0128095019a077409c40258032003c084855d03c50066084869506f2052c1af82af025e00640c9831680330a7c08486950a5e0064128817508da03c40128b4e825f0e7c2548e33026a169c1628e1f043e0694174812f0fa634a454882630cf1006608486950a5e088400c83ca83bb0774486414983ba245a084c29f049e079c436850303de003c1278193019a087c06581090ade05243d5863d08be1bec24287d30f7217ac185414997ba05220f7c1ef049e064c06681e70fe107be12781ef03ce140c34387b50e8e077404b887683df07bc0f3824e83df093c0ee887a830f387c0b7852d0f2a087c0df8187147a0d343f4855b03dd093e14c8089049d09de2e184fa84e306b4527424f849e2292133c5df0dae0aca132c8ab129a04ec4b9425f8ede10ea053c095026a12a468b88a5043e032c28b88ab1162113c2f680a703ed04e606688a6826b0a7c04a852f17ee345c04a821f019604d44528135050622bc18a88b10ebe1d241d54085810a04e212ec8170cfd094614c8088849700ac22d414d8a22053210cc511069107e628383f282870d3c0a141f7869e10b20f0c6ff043d05d6189808a82970cfc209413f837e092a066c2af019904ce0998276826b064c29540b98d26160a053c32d0e41025614d80898032052c05c808900aa248c495892d126a04fc53e40898a0224aa00cc0b9003224d402a89231252030449640198172029c04a805512460064484851112520d7c31186951262022409a892482131c9442d40b980320af4084866702ea02e400c81e104310426053817500320c9416281f6817304240ba80a700320af419282c503ee174c5fe861f03f21ec43d9845f0d561e3405c41f98a2e0942084c01900aa243204ac095125e025412f814b04ba146c04a8935021207e212fc0551245097600c8909012b006404a891903c205d404a8866818b174c4df409580320af412e80c509fe00640f08095123d0976062817504a7218402a885b10da0304432421990aa21b428d8250818b031400c82bc818b05d405380190a5e08642318695099e188c28a8471018a2c440f08b248433029c27f81750032015413383790d2a188c29485150d1a224c31e88550a3614d43bb86ab10b618843f741f7923e078443641e3921a078442d41d7832206e205cc5b508c2197405c85fc836f18844ce417f8cca18740bf4175853e029a0a5c287014d0516310869c82870da45f5413f8f6a1d1c04b40e9852a242a053c019163603a40a1852f0032011c14a893b04920dcc28d882912e217b405380d9027d04d61b88a470269050e00c80e912210426227892c81d30a542978019008e015404382bd03c6245c4858351085a16ac21940a786e6025c324825c812f14641984087929a) (ReplayFast.packedGroup 6 0x1592090c14101c6251407185b50622387c03b853f0242112c1de8c35047e31e2097c0250282250a071c0250282131c4a14025821204bc0718385014e050429381bf0f7202ec09a88db1196233c18382270c3a009209ac7b901c6050409a893d127216d41828a58826b06fc2938141070a1ee405d8948825f05044a2412182822502084c4a50906029c26940e3828224ea05dc50f0d260e4a053c141014e02ec26689ea8177029c0a080cd13e2050431b86970176029c11189e10472276205dc0a719b205044f640a7819a336411181410176038c053850d08d21aec266812f021227a44ee8a0506d20b22084c3bd13ca276c11c89fc814f05040e280a7077a27da071c0bb1c3e057410f80cb19b205040e280e30f4e133406480a713ee27d42f5844b0a3a097c08440e38176050470f80cd19b201dc1118697099a038c22589e513b627ec4fe823913f1038e111814101c627a44fb89dd08d20c1c0d88c3481c7088c0a08949128624e411c893a817703340a080bb01c6133450040e38176115c1f88e1f0282033466c80770446149c2e8863701c60484266812f93fe0ef44fc41218a7e31ea071c38509d618242428cbb0ada178205dc14119b2087c0658e1f02ba115c06680bb0ba20e9411186370d2e038c4f489e50c3a11d41f481ee81c717442828d130f661d041e289db047227ea05dca0503e627f205cc42101c61e6202ac0551212061c05c8697070a02ec17f839106b6248c02a8909030e0c3c18188a30446249205dc0b90176048442b40bb9252061c05c87eb0c7a35442f585b50cc21e843c687828173249c05c88a30176079442b40bb80aa24240c3892d124e050449080b911460c4409780bb1b021c7c3c68433125104be02a8909070a061c49681411242149c6638927037e032471987a7026a169c05286091256170c2a587dd126a143c3f9867702da18e205cc05512120e140c385270f2a088c492875d060e04bc49a86930816133406486c103fa02e45958565125104be02a8909070a061c3ae89310446133409740bb830e1a5c3498b2d124d01564948055030e1a4c49a8697124e14940ac88a30b6a133449782270c3a141c3d587b10f661d343aa86ab0f1a1974331863d05fe0c341838923124a05ec1bf89310d2222fc28f84750bd605742458605079e12aa02ac05502b2228c265818680ab015449381591146061c498823110ae02ec29284cd0ea624bc49584750a0a07ac49a8227025e17443d887b30f6a105c3aa878d0bd605fc30141eb830e14943a9892b0a1e0d8c33e867b125a172430d81eb125108c602a81df124d01560ac88a3030e056c49a8667030e24b449487eb0e1e248c26684cb0572187c2f48055126105660c381db124e35442f589290b6a048442b846502b21e843c6878082b3061c0ad89350fd618f434b865d0c3e2c0449141219252061c0ad89351aa217ac34b85250ea624ac28485d102421e2465f8b010e4a248a08cc29302320392093c69501110466149811902b6252208cc2930532248434b829f05320a4c093811901e2174c3338d5105622d6442c890b019e250208cc667037e2f9429382b506ee1ad42a28a1d147a0cbc05481590462179c2c0850d023108c62e98b19173a250c42c8937020a1b2c0fe8af4824f1a5c1498b01099a229449b893d0b6a049a116cb99179e066462442099256174c4c740c5903e03144d342078d662fe20f8c11d035107be28283f883d70fa428283a508820fe20f4c4690431003e00782568093003c024408b801e022a0f3c00f03e1078e00789a283c3003c4cf41dd801e24720e7c00f120d069600788b6830f003c4994185801e25da0c1c00f130505d6007880682e7003c4354165801e28da0a5c00f132905260078902828f2c5c66740db910a036a073c0e70b0d036e06d8b9e827f051c430813f10c5051e0a3897b089a261a0a3c459088e25f20a2c18319e50076292801d0a8104fe22c844110c904e6255863d08e609dc24241378a42099a09ac1410929017e1c1805e8267003c4b440d5801e0a642b58e1f02e6087c0608361040e03dc116869b01aa19c41468dc081ab0354296821f06c2081c191816b0dba0b2c19e8dbd0e7a09b405486730551042628e8475077a12aa072c00f128d030666c856a814f27cc0a089bc813b003c04e899f013a02ec12a80c101ca102c349843f08d2133405c895713162604053899881cb255c4d08ce51235027600780bb013a01243ac80d1001e01244d18ce5123903460078958813b02ec12a809d0183088c0a08e1f01a205bc060842b06cd030610f8385037e0d343d68146813b02ec060830d099a0394234840b0212244c345809d004904261b68abb092e267438e86ab0265039605d80c1099a039448a89190a0a17544898145160a1e343ab40e581760304266830d06da125c38c871f0e3a1c1c3c686ab06e2039434981090c420a24371863d031e257a084c9890de625fa072c0bb01820db424b871d0d562aec0998abb01c9030629284cd12aa0304234840b129e256c2da85d30c3a26e411c87b10f66252c355878d06fe0b92060c4cd12aa254428285d5129e2c141d284570f121ccc1e28952815b02b42b440bb801e04244cf81090182268406080bb021204dc0a082230e7e04d209bc9a112360db409ac30d0ff61f22084c1090182)) (q (ReplayFast.packedGroup 6 0x69406f8be5058a015206fc183039e037c0a441838306022c10c824e8307037c4584151831614c41bb829f0a4e151206fc0df0d2e135206fc15d04e605640c1818b01be09cc1c3808b07e2320c26a846908a20b141358b4503ba054458581e71715060e14f8089056a032c6a887eb0bd618f4126876f03050b26292850d037e0e143d380c91c66169c54784fb0c2612d450e86090772123c35a841e858b0a6401942bf84da09cc42842bd8a7e2bb215bcacd030e2b62156cc651902096457242ab95ae061c57142a98ada33ea076c05f01da03e2151c159053b245c0ef8970852f148c23b428f8012395a0a9c153071d07760488bad0ae504c6296813081cb05641188c78810b0d1433740478092078c14d8295053e0394023808503ba052c2f680d904e61aa2023c085008d0a2e11182310c0d0a261ac805484ef1f0c11341319c3e0324719821f026209da143c7d519f50a0e4b9891903be219a140c28103be13b44bc428190ce18744364019803225e213ec1df03b9007e1ef801e80ff01fc00f4279874e007a139c44b003d09b6232801e84cf0f7400f426387b6007a130c3d9003d097e1eb801e84bb0f5400f425987a6007a12bc3d1003d061e1e7801e82f70f8400f416f82f605ba04ec3870139039e07385c680bb01740c34197832e20aa098c4c3026109562be8d8a811f023c0604025804a0212129c7f3018109460cb8baa82a302440a8424f8b7a056c22f424d8876138c21b41538cd20aca00dc4910036054a085c10b168e03fc56e410b82162a6a00bc67d002e19da123c7bb0b7a1dac22f42398116133424040818102007a103cdbf040e217a0c4c0690eda227c0c442318b6a007a093c40b009103d6093801e8037006c00a80f48447115c00f41c588f6128a060c0490181065e0cb850f018105661de801e824f056416e8ab907ae30b2087c10f003d03060b980c1024e352a060c2230182071407282e70dba18bc2674223844609bc0b980d50541088e0938172838b29ac5fc40c182e6030466c82c517f1030619080c083830e9400f41838962138425740a18142284209ec48f077d02ee10c808a814f1f1c30f879c80df12d4269401f857a060c00f89850a1e02ec053806f025f032431a87e080df060c00f86931309007e0e0812f12da060c0e2891317ca0ad4037801f129e04f40c986971aa200741358531069504f6097896d0306007c4a7870f1159007e097896d030607144898be502ba07044c087eb0c7a007c456830f12fa147415b401f83060d5c0e289130382260411184cd12be25fc0da813d003d07160e282bc81730c2430e80b90cbd070615e8183025e1b844b6412f870e04bc0e082bd19b233520e0c231130106362928361070a07bc70f817d0a6206340e0854484630e1c0978cd503060af42938cd112be08e42c842198a1a11a435d416986ee149c0df850d0d2e296c1c940a78a4e06fc2878be5082a0a0434c854102d20ffc053420783b621520fdc4c7076907d61c1859483e7081c10b41ef9c3e01bc10f4089811205ca0bec37d07ea07540be834283d703046a541b78c3e06da0d9c19b1545065e2878048830f165c130417f832a2de20bdc1a103362d920b7caa5032a2ab20b4c53b096d036e2f4815501b505666178c3507a62af2042c0850536056402a821f0296032c2f686a9089602ea0accd1701c905065e78aed032e2e6209cc1350bda242c0ed893a822b045448a4135922e076c4b8412f81760af2090c3390da1043e087838b0c2a103a08ac1db12dd04462aa81f4821f0e2c08783dd079e2b4a087cac707ae3152084c2b90da60a42066c09d0ff1029e293848d014e11aa05bc6970751023e28787da810b01240f1405986660cac2a78278809f0164041400f809e003c68b810e809f186411181410a4e0a6c1c2821f1c3e033403880e102de021404781090a1a11a405b84cd0d8206b4088841b0832013c1f58584822304941d888190489042610f80e119b2050429384cd021214f431b41099c3e05bc10f8385037e04242148484821306fc65d869f022102ee14f896d019a02ec4568183022a3384084802506d6087c0658cd9024217b40978a230536274c24c87c4825f0dac4bf8507025e18740fd8a20825f08e44af4121943e28c451782391459045605d8183099a22b2084c0bb0306088c45640bb92fa060c215818301760c4401285ed1c3e05f43dc819306d6087c0658527070a1e5467089851b021f7438c897b0df611a426982791bae086412380550b920934145894e8177257c1c281830282149c0df80bb19c2060c012821f01961f1438d8cbf0e321c1c37d836b130a25f40da85ed12fe09e419984c702d22602012c0250d2e0424012850b056a149c08b8540821305044a18109004a05045f286bf1289038e6a881b30fd5029e15a8527022e1232012c0e3004a0504293821f1c3e01dc0ae80a7022a279c4f289e90a1627842da844b077a048428e80cb037e278c1f484350e96341c09c84b08243149c70f821f070a06fc2348120814f038c70f8077043e0e1401280a70282149c0df808b11ae23544698469119e16d422583bd024331e441b863b199e16dc2bc841b077e010c5084115828224f4071812f0622149c2858e1f00ee087c1c28141037e04843478e33092a150405285a70ca6211c08a82e9091e) (ReplayFast.packedGroup 6 0x11c00984690042102c00784cd00b2246414d891f00aa245c28382310c3a174c13982c080b3011c0098469081608c4031827300b2021465c8076810b0a6c02a87870df60e3c03bc2951291016614d8055008e0084118807700c609cc26685d300b2181c3c48cbf137203ba03bc0470042018c13984cd002611a414f829b00aa25cc118840b12f213b42e985070581018e14a8941008e004c234840b132e0a6c02a829b00c60304023801308d20084266850d0996174c4c9899108ea141c03d8277010a0f9c0564063853e25c2010c29f11560a544528077004222e404e88b100b3174c332824906a20db40de80d9071e17b403186fd0df6016465f87871afa196c2ff40ab8d26017a010c0470042004a04ec00f1141023e047818704be2b3a047cadb04ce3172011c0cb18fe2b8c12c8c628027004c023808b01320c7404e84cd1742031c011810f045614945b3837f04e22062011c0c7063a011c2668ba101320a6c08d81170a7e14ec01180ab024e0512011c0470a7614fc29b811b018e0c742668ba10132132c0bc81ad02e2023c5b481c30045023e14d8047028a342c0478129032e16fc0d540ab863a2e840238099037204f410e821b0162051468581970b7e1704055413d85360914106808f0289031e02384cb063a01e42dc82b905f10276023808b09960274023808b002604f40c7864b0a4a105c266809909960a54063853b021212ec1a38017076600640a140c7808e022c009813d031e133418e80990816031c0a4823905d606e41788244827b011c045809909960a7c349841d027a0064266853f0bd21fe40638c9915e208e40bd8ca48293026402384cd0b96031a09ec09d011504de648826715d104ce131801f15bd025609b8094824f04a40a74013808e022c26684cb00260a54023829b08161a4c0a540138116004c02384cb099a08fc19182310265033636982010d21004e09e808b00260332063c5e90536179c14f80190ff2031a009c0130212011a009c04701320a6c29f8012819b04f40458099052a011c007829b099a049c066850f029204a40a5810f029f1f542db414b8a1e14dc0a58339067e0e4a0a5c50f025219f41f786090b62189c329829082931a4c02340cd801e022c023813d01321334093829b0292043c15481450a72044c04c810f028e0a7c11a829b0bce053c3488341019a052a0a7c099021e0a540a6c3471ad5052e0658c988293003c0458047027a026426681270a7e051614d85e70226050e57a8c8b04b231ca09ec08b0996011a09bc13713c627340a98a26826f17544e28137139d025604a89a48267027414f829b0bce03342f48019194904a62aa854911c2005a063cc6f15e2099c64c40138fc634743df8013018d049e1da85cb03ad039e0018bdb00722b12065c0cb18b2097c56540cb84ce0aaa012c021008d003e023829b004a039c1b584ef043e102c065800f0462030402a81270bd617b424288b10c7a0c4419b412786d6375c38086fb0e3e1e1c6c085ff0622174c45c4119957e310412f8c3881cf13bc14f829b00aa00940938979043e25c406580e6822701542ea820880330a7c14d801881ab03540d08195155503560d98b6281a307ec68840c186a20152043c91903b625ca026c2310cc100c60238173009a085c5fc8087009a03440f581e11c3e0574359813300620612043c173009a085c04380d500a9021e02680870266011c0f94087809a061404381e3018203440a1871f0f1a1c643838d0d06020a94024817306d205d4089826f07060464217874f05c2078431e86410c7e14a434885eb029609f42068453043e173c2e680cb0eca093437580b2823301340c2808703c601240b983e304f9044e043804d03c6012469a40878cce0134043804702e503861188662817b062c5d840af987a30bc12b8c3480ef0a6c02a404d82960a7c0b9804d0d2a078c08c829909be0152026c29f0111004603b839902ed0036026801101160694286852d070a00343ad8cf910320eb426380bb015e106c20f853f14b613ca057ce1f043e14b41c287950a1a06fc02180a314220714011813d017a14fc0e5400d834a022c10f800d0a7e032414282c8801b069426380bb009a14b404582bf006e087c70f80110a1a06fc006810f075e123c27d83ed028a1894193823118790036296808b043e0e143ca878f1472397c0ff800d075e05343c2828d04f5013600881a50a5a0e1404580af0b721e540948113043e038468b821908d2043c1d7858700e20c9c14d804c8227044c10f41298a1a1d6c41b8cf90c7607a409481c48023004410f80cb004a22e414d88b100aa039e13988fa802306fc296808b034a143400884fb08f611e4263838502da124c24787951c3e087c01b85ef01ce14fc71980c905920ba4213820b0ab1039e3c2814901b9004604581a50a1a0e1427b83ed029e039c1d686310022128a076cae704b2320a073c08b034a131c0a7818d07d6178c1f687f7070a14b440c82bf017e05a42de81bf006e039c2b180ed14ba101407288b081db126c23e80ec829f0fac1f684f7098e14341d7814f094618c431487f7084e1ce41664169811602ec3dc816882931d6c3c7810e81bf14fc3ff40cf806602ee4588183029202ec0d280df17ca35442f588431ba6033c450418387f6069205dc0bb034905260d2808b0432)))) (q (q (ReplayFast.packedGroup 6 0x1a04137804d009201440314049985e30d4120804880a3090402f82ad0dbe0b6c2cd8210809b00dc1a3826f00861a042bf8013004a000c11f857d0af615242b383c905a62f8468d8d3701ce1294028807f00a61bac37786f11a561cc46fb8205009a310c5d78c450b36182c16f864680a7083c109859b188a0b645e440378afe004c0128003047e15f42bd85490ace00dc1e482d31a6e039c029806100ba2cec5a58c4b164101866088c21057201ea02ec05d15c2310469982b91939014e3758d2b040a1bc46fb804d188630446208b3b175e16ec13a806105723112026c2bb15c6014c5a640378afe004c11f857d0af600dc3758d2b0482017a01bc23f002615f4120803700ca013201bc037156501960328ad118fa015c699859705de0ab426b82d5010a2ef2032c0650ece191404682d5055a15b42608aa904b22ed2042c4c10ad901fe6088c2100f7195c6114043801e004c012857d0112010c1178e0700ef03b46334043804a08fc009804280c700dc1208ab280bf000c0738023039a01366178c350093096455e40438afe000c2be857b0ace319c6128ba70072081436f80f30036010c1a3826f01660ae4641404381f2032464f80f100ba2d3a015c69700610096120822b001e11bc29f8549047e003c237846b0a1a01242bf857d0af215ec01282d300c601640158acf15b62b045588ab70072073436f80f30ece02cc03b8aac805701346198bf118ba00ac0e681a700861b92026c07f005a096402b8c3b17f607340d38894804b08fc2bf857d0af60134012805980be2be2012c02500f630cc5f88b3f0056016203dc02d04b22d1461d8bfb00b307346cd8052804b2b3c56d8ac115622a7c55b8039039a009402c404d801e11bc15c801a8093013403d8049048208ac55b80ff166d01ee07b846f0a7e090403d854905a60134115807f9836096455b407b809a15f4024822b182d013607b846f0a7e013203bc26f0a85018e05480a3083d017e63a8259191901665608af715f22b3c558805d0072301a026c2410099013e04887cc809b013c07b846f003611ac286872b057201342bc857b0afe15f42b38059048e15b416a8417068e09bc1428a5b00be0a8c56d405f80fe03fc02b820f0dd634ac02f8259167a0734593405f96522d0c15d824a80b303dc02c846e809f03dc237804d009e016626580df1b7d013e07b846f00361cac02782b9047e15b420b834704820a1456080ff04b22ce2027c23f0afa30ca026cd5105260d1a024c0f70f2d011e04584691089009636f80f30049010e6fb804e807701941e140218042318201bcc1504b23062012c0b304de0d1a010cc7b04b22b7a00dc29100be0d1a009c00f04e6088c136889704da05cc0098273087e15f42bc857b0a9213a41df841b01ba0f9c27c801b111a0d4c01082bf004a076c43b402583de087c01b8e1f0f1e010c0118a110c3a226a010c1730cce13342658a8d1136117c30e807b004607f443b401b84da10fc1f28172802709cc136801302e601240b2401384e6088c136843f0afa15e42bd85490026006c27483bf01ba106c27c83ed113a05ac12880bf175a0284441803b1a36226c3108022803715e42bd80191131004e1398223087e15f42bc857b003617ec009401b8d2635c200cc6930bf5004e51984e90ea5003e00780130042006414f897503b6246a00cc047098e0a54012801b047e006412080130326013425f810d14ca3492026c29f047e09040128013001e04e40a681188033004c007829b008e11a429f853b03da049c0268019189901360ed80c51899006e0238231098e004c00d84690a7e01340d0819b17322f3c2e584bf18da0964643401b808e148c14f82950462006c02c8025098e004c007829b0182076c043890b1b021c6c3498cbf044e247a02cc013001e0a7c0238753192a088c08a401b808e131c14a805900c601f411885230026064c03b80851b4a02d400d847f0822172a00dc0130326003c00d811e810b06840cd8b8d16c2097c25f8b8680ef01f408784bf03362f141338bb680c7011c234829f0462004c0078115008e11a421f8013001e0a7c14d819b010e04d409c809503821414300871708890166118804d053e08c40128013001e018c02c8c3c80c708f414f823115ba09cc009800f026901661398134809b011c08e82bc804b004c007829f05360c441878295004a26bc4e389d5141a06740a9402580260c44010829f12ea0094009830906220a7c4ae402586fe0a9c14a801306220bfc007829f0536194437c825305ea22fc4bc8229043608ac0ae8181004a26944e28289009a1eac36a82b3139d013614f829b12f2011c0da82c713a2273415881e8804b004c188829f12f20a6c1ac85d3004a1e2465f866b0cae196c0d38aea804b17ac2ff865905620002010c00f053e00944888025001e008448f829b00aa174c0608013062208c402687930d5e3604074404d801e181c1398916804b004c0ed829f012e0a7c14d80550026057c0a989708043011c2878013094a064c007829f0d2600840af802510e601340c78135021208c41438159190d0136312832701790086010800f053e2442012c4a5004900862528021004b004c0c984d28043011c007801306220a6c0ed869300aa21cc4868025122a1754145878b0f261aac357804d03ee18f4055890a8027) (q (ReplayFast.packedGroup 6 0x90402480df824209cc08c40d18132015c5f48e1f00ae01242de811d0462321c05fc003006e037a052c089010e024a024c0b30266003c14980a100ae021c01580b101ba02fc02485e9013e0cfc1ae8135011e044c54780e3014a13ec35c869f01a204b40dc41138bce044c65941358126022409f85e702263262099c2930636015c07140ef92e207944324015812a212404d81d3002a03ba093c0a303a104760ac81188053015c06380288223323c651825f15f50436428839b11e901ee03b819500f502d6567817b18d9004e05a801280c3018461d40ed82ae397a057cbcb04c62f3a03bc07701da02bc5d94105834601ea033c04100cd040613f858e81e704d45e140ed84c6061c5df40d184520bcc35140af824e01da04fc1b712aa18744ad407b829e0472032c5b9021d012e1188aec80532f84100807a804f00a40a2802704be2bb2014cc9519060984573402784ba0512003c0af000e061c1318c36800f30c412e8c2c8003001c000802715aa2b7c12e8ae8804f009c0bd825f1909009e648826118f5001e000800f004e00a4068846b000e023c007840900960194130811b1625012e02b8247009601961188c84809709840ac8b13020a2192009c08f015220c4025849d07fa1f4427d854d002604b402b83b8800f023c0548007032606840328831093a0ff400984fa80cb2e541308b88805300040a1857d000e02a404780290326015c05080f307fa009408884fa805334e401080270052003c5ce8105110d00a639480211631009e0108af48027012c5d440018002010c013802115ea007c009402780860004099813680030194118809f01da04347038c27000e031c2dc82b9179a000416f80450dd61bbc6958de30052129405684b3014621e42088125172a2c4c6048d83004e159c2a482051a360abc0ab4029857200047038c270b722f3402286f11bee001c06a8c91027a1efc24e8b51172a0404014410d9c4a03b6118804318d1019611880ed18d22f8469b8064820f003c23540ed8c9a03b40048d1b0a92028c1d9406580ae019404540fd8e46041a04fc23115922ba42be85a3013e07241db409f8b4615f40038be11a4a381c1698009156a2a7472b810d07fa100c56f8a9901fa1b1c04f816315dd04f668e813d1bd5031e02b80a1018e347409ec549051d04a604580a100ae1fd206ac08f01520ff40a084fb096634746f58015163d03460688c691592098462b40d1827a007c12b8ad480cb2ee40cd8ac880b7035409480a302b601940688b9517ce016c5c4818717010346131825d170203445c4415b80422e72094c0a301aa06540ae806502b62f345f3805b025105760108bd282b7098c12e8bb901a22f02032c065178d0346036804101a1054e1dd8241045208cc11e8b6f171a2dc45ba814f0b3a381402087cd059e2e5c4248b6105762c7426b84250de21cd401d84f11362057c472415184ae09745be8e05047a2e4432d8b72829f053c12e826316f5053e5c3818716fd05361ff8552829731dc647825915f5052615682b704ce097c62d4145990e05ec56d41438042050a0a0c09d0152365a09ecc8504b22ba209cc139190e317400f8ada827304e412b8261159d005e0ac801682732bb412c8c6c826b2eec0c38bca80fb01f440e817b028103463f680d082532f040c38bb8823b04745c6412784ba2eda090c0e5023101ce0df84f103aa01cc3df8381042a04aa08fc85903ca24ea08ecb8504ae2df2019c2070065046e082884282330a7443240438b460092018c28100860a0a00bc0170061006600c803081a303440184049809200c2023c0470061006e00d8030822f342c01841158bf600c2086c297006104260a8803081f30b2401840f78fb200c2079c239006103be0c4803081db07ec01840e9821200c2073c5c5006102de05b803081c7038c018401d803a00c206fc291006103763f5803081b32f9401840d38a8e00c2065cbf30061031e54680308183102c01840bf8e1e00c205ec6bb006102ce0ad80308163354401840ad8a4600c2055c539006102a629b80308147131c01840a1899a00c204ec50b0061025e3498030812b149c01840938a8200c2047c53b0061023628780308113143401840878a4a00c2042c1f50061020e01885250706014a03fc49f091101ee03d807f15ca098c575407f803e099c649407b98d62b340bd8c6480ef2ed45de8257178901960ca8b8e80c72ab40ce8ac080bf01cc68f4057899600c2001c00319f500b60478076802f2b6c00b8c83011e05ec643857d0c7633ec2cf8290802f133456d8537002e017c62e40178a7613340c9801f005a018c6438c3b000633ec2db8c8f0aaa169460d80571a661bac3788d2b1bee020c0828b0b046a034c5fd8017039a2c5c6464063803e08fc6434061834e068c0ce8adb171606a45e1405f8462321c04982fd024a2fec5858c8b04b6015409086c70d1d01760298003070633ec0a6868880a7000c40c4051870a094a026cc491866095c61d40498d2e067a021c61d10f500de2cf8025800616da010c53f0061004e018853f1951000e11580430afe004c0128003047e15f42bc857b0a9200dc61f8c611932307c01c81cd0dbe03cc01083c905a62b7c5a48d3300ba1a040004021802600942bc80370afa090401040378086009411f80130afe15f42bd8037068e) (ReplayFast.packedGroup 6 0x12dc2f7401f80562c0200ec0171c91004e05c83290841002e00b84d2800b003c43381e512e5000e00780490316017443482c30015000600e80bf001e000c000800b046231b46248099046608a46068c290aee00e40028007190e129405188910ece2e6437580ed1a56059a002c005000202fc00780130462026404580890152121c013401d847a0002009c001047a064c05f800f000600040058013007a203c0ce804c8027002c0ce817e800b000404c800501160224073801c800b003c00080990006002c0ca819d0026090c00f806d1cbe001200fc09900f6001c051802280272de46198c471cba061c0368060800b2e0c5c982631731000e007800101a2000411e80010082026c03588150006002c0128005094a028c12a8ccd003e004c0a98c2911223122009c001001609740a88c4711223092002c0250002010404d806b1092205400980030016001470284d3007e120c016831902c200bc5c5825d02a500be0cc8c3b18a200dc609402d857e2e4c01a8ca0804b20c4001808901ce0e7200fcc3b190e196c64640138002049411b849d0026000411d88150006381400f8a7f188d007e00582bf045a09745c581991875004e06880008007000445e80410016005c70280a9002604540338003024e022c1da803f002a016c0af82990189000e0008041002e026c03580131092205400584090006006c5248a51149a065407d884280370ff404780a9002e101403784fa800702a400b80130006006c3e8400394f229445318a95024606543b84001802e000401285490006004c376816f046202fc00b800f003e2bb2001c001011e02a400780170016000c01d85b3027201cc01687bf005e017c065403b8002005c012808f0152003c05f81390b52009e03980571955000e01285490aaa1634005816f004e011c02180030b4a052c0cd806315b62adc72584a705be011402c86ef0c161a92013c16f004a15242aa800b0b66066c09c80630b5a392c01d8afa804b0004054801700160094013813905a6074c016816f1bd6346c0518a64808f066c576402d84622bb45a980ff038e011a013c001004a003c00b801302de022c204804b003f08c408d8b14800300042d98027005a007c5738263159e16cc013801700d2134c25e8afb1a36386c01d401f803e05ec63382b9194619540dd8ca080d3028c6f5402d800216cc01385ad00d2007c0bd8c671502328c016881a80d316cc01385ad15ce28fc57d8263159e00b401dc65515f100b62a48555002e126c3d7863309a60ecc0468117080204aa000c00b00022b9c576802d00020094576402d8b4a167c2d185a1156e2bdc56d811105be108c253803a8003002c0008c95005a34e45c98e251906000c651863b0b4a38c46124001800201a4016c043005901a600b8d751a7205ba000c267002e02d4000808b106201f2000c267016a009c00580e9150a009c05680a3097a12cc2088125195a080c58a8c0d1c0e0004614857104b6035a02ec0490175002e0058bcf00ea2f2c054805c801701d45e58077001e295400b80a900162f0c12b826117762ab47028041080e1f44202806717ae0454019858b013e0c7c5d1400b802e01d45e5800f14aa01c4243806d101e2fa45ea800b01960534034407780ea041c5e5407580ea2eec03b80791786097c5568e0517ae090c0018bb10cae2f6203cc07700ea38945dd407780ea2eec5e7817b04ba2ab45e18e0504d22f5c32a8bd880eb01d41d1843f015e1b34079407584ce2ab2038caad14aa007c5dd807101aa05bc0944071802e004c00f8bba80d317dc5e94065808228e202bc5eb016200ca00ac00f002e00ca003c015000e005c05d8021001e04e411e804d00c2068c0ce805703e208c45e740579706095c5cc4015800e003c00b80330042003c10f8a5b01f211aa004c021011e005c007812f0065001e087806500d201dc004819d000d00260878065002e003c02b8009002a1eec05d82bf01ca0432032c00f002e043c72e80711c3e0192038c01709a6003c087878f00ae397404d809100e2022c20d87850ce20032038c10f020a001e11e800680cb003c00b807b019d015e00b801c807f16f4069845e8077191469e803a806f03f4322402982762282011ca651cb9005e0078023012e00dc011808d002e024c04a8028806f008c018c097017d008e01880a100ae01e4011803f006e000c7178485032100fe01880750042015c050803f036201e40078023024a0914032821f0051019613f807101d5008e0188075004200fc0d880a100ca000c0218147029203d432b802280cb00c403a8021007e019203cc075004202ac359837f00a6003c0144075814a003c00bc46b014a02a4047800f006200fc050807907fa031c03a8017037e1acc08084fb044a3452063c0a100f2049405f8031036200fc1224079817e01e401f8138814b029403c803f0142031c240802c818f01e401f802680f316e4018c079004a010c05080bf0106387c04b8021162e003c01f80a100ae01242de80f1023209cc0ac8c7f16822b4407f803080f301e4007803f1c3e005a03cc00f1c3e00a201fc1af013100a602480a10506015c2de82310232037c1398be900f21efc06385b900522f1456e8c1d0216317c13c803e802f008402480570b7a046407480168133026402b8be901a2008470f80490b7a))) (q (q (ReplayFast.packedGroup 4 0x25341d089788033064c01681bf0032023404b81308033025c00e801b1222006418780511299006600e801b044224440c9805104ca055400c401d803a009c00b88ab005f00ac06e802f00b9008e4108e32801f003c0114041801e019201fc00f009d00f60438052800709b4001403b8102000a01cc08702f900de007811e806b003c2794033801e28f2018c00f0b7900b66df8002804f0764001401d83be000a00dc1e50005002600782a08007000c004801b003e003c00480b30056012406d401b813a041c05e4009801e217c007800910da003c00188630ba2344c660828a80130e1c00480c0800f028c0034003801e009c0018387005a006c002801d006221b200dc00f000600b41c380ef004e0e1400d403180060d4c01683110c3a06d43d886ab01c100b600780171085007604b87ff0015006600780c91c662de453b82ed09e1004604380a3037e00440188007075e007403f8018804f003c00b8003070e00ca00dc0a3004e21a2001c00f0006006c42f4027810e08c402980cd02b209cc0038a75080a31e200dc08701ba193c05b802b06ea022405e8deb00a61a8c003833f0035000e013802b005a000c06e802b005f1304000402d81ba012404481bf01b202f426284c10212006c0418006804f003c42f40138612004a012c087037e) (ReplayFast.packedGroup 3 0xabc18780290c4217a45bb824304622e5a002c00301b2064c06e84c1000e002a001c013070a00140c9803b007a0064003823100062b740108aec800f0e1401e804109ce001c59582fb090900660518005800a004e0c9802c800b006c002801912e6004c1398970802701544bc89b90f661e342e986030d8a25e430e850700aa16bc184895d014e25344dc87b10eaa1eac3a680c3006207e40cc8ce90a3a25c2002c01b004e00c4009800506fa040c1b081bf06f600cc01c402792e600644bc861d0f72000c118895d0612198c3d0828d0f1a00dc30285ed12e1004e00c897312f2257432181610025001600c801b000a)) (q (ReplayFast.packedGroup 2 0x3dc006800b0f72387c01a8024800f000400b808b000e025c00880c900160a1401140078002005c006800b043e387c14284c10109001600a8003805e0006118803b0006000401580bf15d900060c980050006001c051803f00560002003c003016600740028003000e007c4864007803a064c00780051232) (ReplayFast.packedGroup 0 0x6000400b808b011200141c280070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24648 : (runProg 6 (evenMask 217) (s24648,get4 s24648 0) p24648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h64 h78 h80 h84 h88 h100 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4164 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z904 u20 20),Z5570,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1956,Z7542,Z1956,Z1956⟩,(R u56 (R Z2863 u24 24) 56)⟩,⟨⟨Z159,Z4817,Z159,Z159⟩,⟨(R u88 Z1181 88),(R Z6626 u64 64),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2133,Z7774,Z2133,Z2133⟩,(R u127 Z3242 127)⟩,⟨⟨Z360,(R Z5030 u103 103),Z360,Z360⟩,⟨Z1414,Z6949,Z1414,Z1414⟩,(R u45 Z2331 45),Z3540⟩,⟨⟨Z554,(R (R (R Z5151 u14 14) u78 78) u100 100),Z554,Z554⟩,⟨(R u93 Z1593 93),Z7252,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2553 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4364,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z5666 u100 100),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1976,Z7609,Z1976,Z1976⟩,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z206 1),(R (R Z4904 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u88 Z1251 88) u120 120),Z6753,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2182,(R Z7816 u64 64),Z2182,Z2182⟩,Z3320⟩,⟨⟨Z406,(R (R Z5088 u14 14) u78 78),Z406,Z406⟩,⟨Z1451,Z7060,Z1451,Z1451⟩,(R u45 Z2397 45),Z3618⟩,⟨⟨(R u16 Z576 16),(R (R Z5181 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7307,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z6030,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2031,Z7708,Z2031,Z2031⟩,(R u60 Z3008 60)⟩,⟨⟨(R Z295 u78 78),Z4928,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,(R Z6838 u64 64),Z1342,Z1342⟩,(R u108 Z2225 108),Z3375⟩,⟨⟨(R Z485 u14 14),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u93 Z1489 93),Z7137,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2485 u80 80),Z3672⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5286 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1789,Z7365,Z1789,Z1789⟩,(R u113 Z2714 113),Z3994⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1124 88),Z6430,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u56 Z2047 56),Z7743,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z328,(R Z4981 u100 100),Z328,Z328⟩,⟨Z1381,Z6859,Z1381,Z1381⟩,(R u45 Z2302 45),Z3489⟩,⟨⟨Z522,(R (R Z5129 u14 14) u78 78),Z522,Z522⟩,⟨(R u93 Z1531 93),Z7182,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2518 113),Z3722⟩,⟨⟨(R u16 Z786 16),(R Z5532 u100 100),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1837,Z7495,Z1837,Z1837⟩,(R Z2781 u120 120),(R (R Z4139 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4170 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z923 84),Z5593,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1963,Z7552,Z1963,Z1963⟩,Z2893⟩,⟨⟨(R Z165 u20 20),Z4838,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1193,Z6674,Z1193,Z1193⟩,⟨Z2156,Z7789,Z2156,Z2156⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u16 Z368 16),(R (R Z5058 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u60 Z1423 60),Z6984,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2337 45),Z3575⟩,⟨⟨Z560,(R (R Z5158 u14 14) u78 78),Z560,Z560⟩,⟨(R (R Z1628 u24 24) u64 64),Z7260,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2557 113),Z3827⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4507,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z5736,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1989,(R Z7622 u64 64),Z1989,Z1989⟩,Z2982⟩,⟨⟨(R u65 Z233 65),(R (R Z4909 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z6771,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),(R Z7836 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3331⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z7086,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3633⟩,⟨⟨Z593,Z5220,Z593,Z593⟩,⟨Z1735,Z7312,Z1735,Z1735⟩,(R u113 Z2613 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4739,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R Z6098 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2035,(R Z7722 u64 64),Z2035,Z2035⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z299 u78 78),Z4964,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1354,Z6843,Z1354,Z1354⟩,(R u108 Z2272 108),Z3385⟩,⟨⟨Z499,(R (R Z5113 u14 14) u78 78),Z499,Z499⟩,⟨(R u93 Z1494 93),Z7147,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2506 113),Z3680⟩,⟨⟨(R u16 Z732 16),Z5434,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7375,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2734,(R (R Z4051 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4762 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1135 88),Z6534,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2071,Z7754,Z2071,Z2071⟩,(R Z3179 u64 64)⟩,⟨⟨Z343,Z4989,Z343,Z343⟩,⟨Z1396,Z6869,Z1396,Z1396⟩,(R u109 Z2313 109),Z3498⟩,⟨⟨Z534,(R (R Z5133 u14 14) u78 78),Z534,Z534⟩,⟨(R u29 Z1554 29),Z7205,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2523 49),Z3737⟩,⟨⟨(R u16 Z796 16),Z5536,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u45 Z1873 45),Z7518,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2786 u120 120),(R (R Z4147 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4183 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z958 u20 20),Z5603,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1968,Z7580,Z1968,Z1968⟩,(R u113 Z2928 113)⟩,⟨⟨(R u84 Z173 84),Z4854,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 Z1230 88),Z6683,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u108 Z2165 108),Z7803,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z383,(R (R Z5062 u14 14) u78 78),Z383,Z383⟩,⟨(R u60 Z1432 60),(R Z7015 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2360 109),Z3591⟩,⟨⟨Z564,(R (R (R Z5165 u14 14) u78 78) u103 103),Z564,Z564⟩,⟨(R Z1655 u80 80),Z7269,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2578 49),Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5766 u100 100) u103 103),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1996,Z7691,Z1996,Z1996⟩,Z2992⟩,⟨⟨Z263,(R (R (R Z4913 u14 14) u78 78) u103 103),Z263,Z263⟩,⟨Z1309,(R Z6805 u64 64),Z1309,Z1309⟩,⟨(R Z2214 u44 44),Z7846,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3341⟩,⟨⟨(R u65 Z447 65),(R (R Z5096 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),Z7091,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u16 Z2444 16),Z3644⟩,⟨⟨(R u108 Z601 108),(R Z5239 u103 103),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1757,(R Z7352 u64 64),Z1757,Z1757⟩,(R u113 Z2617 113),Z3876⟩⟩,⟨⟨⟨Z88,(R Z4743 u103 103),Z88,Z88⟩,⟨(R u93 Z1083 93),(R Z6230 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2039,(R Z7731 u64 64),Z2039,Z2039⟩,(R u127 Z3044 127)⟩,⟨⟨Z310,Z4970,Z310,Z310⟩,⟨Z1358,Z6848,Z1358,Z1358⟩,(R (R u108 Z2291 108) u124 124),Z3422⟩,⟨⟨(R Z506 u78 78),(R (R Z5118 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1502 29),Z7158,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2510 113),Z3688⟩,⟨⟨(R Z771 u80 80),Z5457,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1821,Z7390,Z1821,Z1821⟩,(R u56 Z2748 56),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4772,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R Z6567 u64 64),Z1160,Z1160⟩,⟨(R (R Z2082 u100 100) u120 120),Z7761,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3195⟩,⟨⟨(R Z350 u103 103),(R Z5002 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1406,Z6875,Z1406,Z1406⟩,(R u109 Z2318 109),Z3505⟩,⟨⟨Z541,(R (R (R Z5140 u14 14) u78 78) u103 103),Z541,Z541⟩,⟨(R u29 Z1565 29),Z7221,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2529 49),Z3756⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R Z5549 u100 100),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1924,(R Z7530 u64 64),Z1924,Z1924⟩,(R u127 Z2828 127),(R (R (R Z4152 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z967 84),(R Z5627 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1972,Z7597,Z1972,Z1972⟩,(R Z2942 u125 125)⟩,⟨⟨(R u84 Z184 84),Z4874,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6726,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u108 Z2175 108),Z7809,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3306⟩,⟨⟨(R u88 Z391 88),(R (R Z5066 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u84 Z1444 84),(R Z7030 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2384 45),Z3614⟩,⟨⟨Z568,(R (R Z5172 u14 14) u78 78),Z568,Z568⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7282 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2589 49),Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4559 u100 100) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),Z5935,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2001,Z7701,Z2001,Z2001⟩,(R Z2996 u124 124)⟩,⟨⟨Z286,(R (R Z4919 u14 14) u78 78),Z286,Z286⟩,⟨Z1321,Z6829,Z1321,Z1321⟩,(R u108 Z2220 108),Z3357⟩,⟨⟨Z469,(R (R Z5103 u14 14) u78 78),Z469,Z469⟩,⟨(R u93 Z1484 93),Z7119,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u108 Z2467 108),Z3652⟩,⟨⟨(R Z612 u80 80),(R (R Z5269 u100 100) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1762 u100 100),Z7357,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2681,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4754 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,Z6369,Z1112,Z1112⟩,⟨Z2043,Z7738,Z2043,Z2043⟩,(R u60 Z3061 60)⟩,⟨⟨Z320,Z4974,Z320,Z320⟩,⟨Z1368,Z6854,Z1368,Z1368⟩,(R u45 Z2297 45),Z3465⟩,⟨⟨(R Z510 u78 78),(R (R Z5122 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1509 29),(R Z7166 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2514 113),Z3716⟩,⟨⟨(R u16 Z782 16),(R Z5522 u100 100),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1828,(R Z7397 u64 64),Z1828,Z1828⟩,Z2768,(R (R Z4131 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4779,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),(R Z6598 u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2115 109),Z7770,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3206 u125 125)⟩,⟨⟨Z354,(R (R Z5013 u100 100) u103 103),Z354,Z354⟩,⟨Z1410,(R Z6882 u64 64),Z1410,Z1410⟩,(R u109 Z2326 109),Z3531⟩,⟨⟨Z546,(R (R Z5146 u14 14) u78 78),Z546,Z546⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z7247 u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2549 113),Z3761⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5559 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1945,Z7536,Z1945,Z1945⟩,(R u56 Z2846 56),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4166 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z906 u20 20),Z5572,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1957,Z7543,Z1957,Z1957⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R Z162 u20 20),(R Z4830 u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1182 88),Z6654,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2136,(R Z7775 u64 64),Z2136,Z2136⟩,(R u127 Z3243 127)⟩,⟨⟨(R u16 Z362 16),(R Z5031 u103 103),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u60 Z1417 60),Z6950,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2332 45),Z3542⟩,⟨⟨Z555,(R (R (R Z5152 u14 14) u78 78) u100 100),Z555,Z555⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7256 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2554 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4378,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R Z5670 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1983,Z7610,Z1983,Z1983⟩,Z2965⟩,⟨⟨(R u65 Z221 65),(R (R Z4906 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z6759,Z1254,Z1254⟩,⟨Z2187,(R Z7817 u64 64),Z2187,Z2187⟩,Z3323⟩,⟨⟨(R u1 Z408 1),(R (R Z5089 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1453 84),Z7082,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2409 109),Z3619⟩,⟨⟨(R u16 Z577 16),(R (R Z5185 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1712,Z7309,Z1712,Z1712⟩,(R u113 Z2604 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4733 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),Z6046,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2032,Z7709,Z2032,Z2032⟩,(R u60 Z3009 60)⟩,⟨⟨Z296,(R Z4929 u103 103),Z296,Z296⟩,⟨Z1347,Z6839,Z1347,Z1347⟩,Z2231,Z3376⟩,⟨⟨Z488,(R (R Z5108 u14 14) u78 78),Z488,Z488⟩,⟨(R u93 Z1490 93),Z7142,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2490 49),Z3674⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5296,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1791,(R Z7369 u64 64),Z1791,Z1791⟩,(R u113 Z2719 113),(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4759 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1125 88),(R Z6446 u64 64),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2048,Z7745,Z2048,Z2048⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z331,Z4982,Z331,Z331⟩,⟨Z1383,Z6860,Z1383,Z1383⟩,(R u45 Z2303 45),Z3493⟩,⟨⟨Z524,(R (R (R Z5130 u14 14) u78 78) u103 103),Z524,Z524⟩,⟨(R u93 Z1533 93),Z7183,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2519 113),Z3724⟩,⟨⟨(R u16 Z787 16),Z5533,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1839 u44 44),Z7513,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R Z2782 u120 120),(R (R Z4142 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4171 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,Z5596,Z929,Z929⟩,⟨Z1965,Z7554,Z1965,Z1965⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z166 u20 20),(R Z4839 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1200,Z6678,Z1200,Z1200⟩,⟨(R Z2157 u44 44),(R Z7790 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u16 Z371 16),(R (R Z5059 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1425,(R Z7008 u64 64),Z1425,Z1425⟩,(R u109 Z2356 109),Z3578⟩,⟨⟨Z561,(R (R Z5159 u14 14) u78 78),Z561,Z561⟩,⟨(R u88 Z1641 88),(R Z7264 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2558 113),Z3828⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4514 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5753 u100 100) u103 103),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1990,Z7625,Z1990,Z1990⟩,Z2989⟩,⟨⟨Z244,(R (R Z4910 u14 14) u78 78),Z244,Z244⟩,⟨(R u93 Z1287 93),Z6774,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),(R Z7839 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3333⟩,⟨⟨(R u65 Z440 65),(R (R Z5093 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z7087,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2421 109),Z3639⟩,⟨⟨Z594,Z5229,Z594,Z594⟩,⟨Z1736,Z7314,Z1736,Z1736⟩,(R u113 Z2614 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4740,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z6150,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u56 Z2036 56),Z7725,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u127 Z3038 127)⟩,⟨⟨Z300,Z4967,Z300,Z300⟩,⟨Z1355,Z6845,Z1355,Z1355⟩,(R u108 Z2275 108),Z3386⟩,⟨⟨Z500,(R (R Z5115 u14 14) u78 78),Z500,Z500⟩,⟨(R u93 Z1496 93),Z7148,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2507 113),Z3683⟩,⟨⟨Z750,Z5441,Z750,Z750⟩,⟨(R Z1815 u100 100),(R Z7376 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u56 Z2737 56),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4763 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1137 88),Z6538,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z7757,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,(R Z3180 u64 64)⟩,⟨⟨Z347,Z4991,Z347,Z347⟩,⟨Z1401,Z6872,Z1401,Z1401⟩,(R u109 Z2314 109),Z3500⟩,⟨⟨Z536,(R (R Z5136 u14 14) u78 78),Z536,Z536⟩,⟨(R u29 Z1555 29),Z7206,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2524 49),Z3738⟩,⟨⟨(R u16 Z797 16),(R Z5544 u100 100),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u109 Z1905 109),Z7522,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2787,(R (R Z4148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4184 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z959 u20 20),Z5606,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1969,(R Z7587 u64 64),Z1969,Z1969⟩,(R u113 Z2933 113)⟩,⟨⟨(R u84 Z175 84),(R Z4859 u100 100),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z6686 u64 64),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u108 Z2166 108),Z7806,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u88 Z385 88),(R (R (R Z5063 u14 14) u78 78) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1440,Z7022,Z1440,Z1440⟩,(R u109 Z2361 109),Z3594⟩,⟨⟨Z565,(R (R (R Z5166 u14 14) u78 78) u103 103),Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7271 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2579 49),Z3832⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z5794 u103 103),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1998,(R Z7696 u64 64),Z1998,Z1998⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z268 u14 14),(R (R Z4914 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1311,Z6810,Z1311,Z1311⟩,⟨(R u108 Z2217 108),(R Z7847 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3351⟩,⟨⟨(R u65 Z452 65),(R (R Z5097 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1477 29),Z7092,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u16 Z2450 16),Z3647⟩,⟨⟨(R u108 Z606 108),Z5240,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1759 u100 100),Z7353,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2628,Z3877⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4749,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z6274,Z1091,Z1091⟩,⟨(R u56 Z2040 56),Z7733,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z314,(R Z4971 u103 103),Z314,Z314⟩,⟨Z1359,Z6850,Z1359,Z1359⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3427⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1504 29),(R Z7162 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2511 113),Z3708⟩,⟨⟨(R Z772 u80 80),(R Z5471 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1822,(R Z7391 u64 64),Z1822,Z1822⟩,(R u56 Z2749 56),(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4774 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1165,Z6570,Z1165,Z1165⟩,⟨Z2083,(R Z7762 u64 64),Z2083,Z2083⟩,Z3198⟩,⟨⟨(R Z351 u103 103),Z5003,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1407,Z6876,Z1407,Z1407⟩,(R u109 Z2319 109),Z3506⟩,⟨⟨Z543,(R (R Z5141 u14 14) u78 78),Z543,Z543⟩,⟨(R u29 Z1567 29),Z7240,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2530 49),Z3758⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1925,Z7531,Z1925,Z1925⟩,(R u127 Z2831 127),(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z970 84),Z5632,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1973,(R Z7604 u64 64),Z1973,Z1973⟩,Z2946⟩,⟨⟨(R Z189 u100 100),(R Z4876 u103 103),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z6742,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u108 Z2176 108),Z7810,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u88 Z395 88),(R (R Z5067 u14 14) u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1445,Z7039,Z1445,Z1445⟩,(R u45 Z2386 45),Z3615⟩,⟨⟨(R u16 Z570 16),(R (R Z5173 u14 14) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7285,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2590 49),Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4560 u100 100) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),Z6006,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2002,(R Z7704 u64 64),Z2002,Z2002⟩,(R Z2998 u124 124)⟩,⟨⟨Z289,Z4923,Z289,Z289⟩,⟨Z1322,Z6830,Z1322,Z1322⟩,(R u108 Z2222 108),Z3359⟩,⟨⟨Z475,(R (R Z5104 u14 14) u78 78),Z475,Z475⟩,⟨(R u93 Z1485 93),Z7120,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u108 Z2472 108),Z3653⟩,⟨⟨Z618,(R Z5271 u100 100),Z618,Z618⟩,⟨Z1765,(R Z7361 u64 64),Z1765,Z1765⟩,(R u49 Z2682 49),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4755 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z6370,Z1114,Z1114⟩,⟨(R u56 Z2044 56),Z7739,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z3067 60)⟩,⟨⟨Z321,Z4977,Z321,Z321⟩,⟨Z1369,(R Z6855 u64 64),Z1369,Z1369⟩,(R u45 Z2298 45),Z3471⟩,⟨⟨(R Z511 u78 78),(R (R Z5125 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1527 93),(R Z7171 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2515 113),Z3718⟩,⟨⟨(R u16 Z783 16),(R Z5524 u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1830,Z7490,Z1830,Z1830⟩,Z2769,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z4782,Z139,Z139⟩,⟨(R Z1173 u24 24),(R Z6599 u64 64),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2116 109),Z7771,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3207 u125 125)⟩,⟨⟨(R u16 Z355 16),(R Z5016 u100 100),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1411,(R Z6883 u64 64),Z1411,Z1411⟩,(R (R u109 Z2328 109) u125 125),Z3536⟩,⟨⟨Z548,(R (R (R Z5148 u14 14) u78 78) u100 100),Z548,Z548⟩,⟨(R u93 Z1590 93),Z7248,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2550 113),Z3762⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1948,(R Z7538 u64 64),Z1948,Z1948⟩,(R u56 Z2852 56),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4167 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z907 u20 20),Z5575,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1961,Z7544,Z1961,Z1961⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z163,Z4831,Z163,Z163⟩,⟨(R u88 Z1184 88),(R Z6670 u64 64),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2145,Z7782,Z2145,Z2145⟩,(R u127 Z3245 127)⟩,⟨⟨(R u16 Z364 16),(R Z5034 u103 103),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1419,Z6951,Z1419,Z1419⟩,(R u45 Z2334 45),Z3543⟩,⟨⟨Z557,(R (R (R Z5155 u14 14) u78 78) u100 100),Z557,Z557⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7257,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2555 113),Z3823⟩⟩,⟨⟨⟨Z35,(R Z4384 u100 100),Z35,Z35⟩,⟨(R u84 Z1019 84),(R Z5682 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1984,(R Z7611 u64 64),Z1984,Z1984⟩,Z2978⟩,⟨⟨(R u65 Z226 65),(R (R Z4907 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R Z6763 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z7834,Z2189,Z2189⟩,Z3324⟩,⟨⟨(R u1 Z414 1),(R (R Z5090 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1456 84),Z7084,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u127 (R u109 Z2411 109) 127),Z3620⟩,⟨⟨Z579,Z5211,Z579,Z579⟩,⟨Z1723,Z7310,Z1723,Z1723⟩,(R u113 Z2605 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4734,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1039 84),Z6062,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u56 Z2033 56),Z7710,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3015⟩,⟨⟨(R Z297 u78 78),Z4955,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1349,Z6840,Z1349,Z1349⟩,Z2235,Z3382⟩,⟨⟨Z489,(R (R Z5109 u14 14) u78 78),Z489,Z489⟩,⟨(R u93 Z1491 93),(R Z7144 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2497 49),Z3675⟩,⟨⟨Z724,Z5420,Z724,Z724⟩,⟨(R (R Z1812 u100 100) u103 103),Z7371,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u113 Z2720 113),(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1133 88),Z6514,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u56 Z2049 56),Z7746,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z334,(R Z4983 u103 103),Z334,Z334⟩,⟨Z1389,Z6861,Z1389,Z1389⟩,(R u45 Z2306 45),Z3495⟩,⟨⟨Z531,(R (R Z5131 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1535 93),(R Z7187 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2521 113),Z3733⟩,⟨⟨(R u16 Z794 16),(R Z5534 u103 103),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1840 u44 44),Z7514,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R Z2783 u120 120),(R (R Z4143 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4172 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R Z5600 u103 103),Z934,Z934⟩,⟨Z1966,(R Z7556 u64 64),Z1966,Z1966⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z167 u20 20),(R Z4851 u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z6681,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R Z2159 u44 44),(R Z7795 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z380,(R (R Z5060 u14 14) u78 78),Z380,Z380⟩,⟨(R u60 Z1426 60),Z7011,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2357 109),Z3579⟩,⟨⟨Z562,(R (R Z5160 u14 14) u78 78),Z562,Z562⟩,⟨(R u88 Z1647 88),Z7266,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2575,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4522 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1024 84),(R (R Z5761 u100 100) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1994,Z7688,Z1994,Z1994⟩,Z2990⟩,⟨⟨Z247,(R (R (R Z4911 u14 14) u78 78) u100 100),Z247,Z247⟩,⟨Z1304,(R Z6778 u64 64),Z1304,Z1304⟩,⟨(R Z2212 u44 44),(R Z7842 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3335⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z7089,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3641⟩,⟨⟨(R u108 Z595 108),Z5230,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1755,Z7317,Z1755,Z1755⟩,(R u113 Z2615 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4741 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R Z6166 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2037,(R Z7726 u64 64),Z2037,Z2037⟩,(R u127 Z3042 127)⟩,⟨⟨Z308,Z4968,Z308,Z308⟩,⟨Z1356,Z6846,Z1356,Z1356⟩,(R u108 Z2281 108),Z3413⟩,⟨⟨Z501,(R (R Z5116 u14 14) u78 78),Z501,Z501⟩,⟨(R (R u93 Z1499 93) u125 125),Z7149,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2508 113),Z3684⟩,⟨⟨Z767,Z5455,Z767,Z767⟩,⟨(R Z1817 u103 103),Z7383,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2738 56),Z4065⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4766 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z6546,Z1146,Z1146⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7758 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z348 u103 103),(R Z4992 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1402,(R Z6873 u64 64),Z1402,Z1402⟩,(R u109 Z2315 109),Z3501⟩,⟨⟨Z537,(R (R (R Z5138 u14 14) u78 78) u100 100),Z537,Z537⟩,⟨(R u29 Z1556 29),Z7207,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2525 49),Z3739⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z5545 u100 100),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u109 Z1906 109),Z7523,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2797 56),(R (R (R Z4150 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z960 u20 20),(R (R Z5609 u100 100) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1970,Z7589,Z1970,Z1970⟩,(R u113 Z2934 113)⟩,⟨⟨Z178,(R (R Z4860 u100 100) u103 103),Z178,Z178⟩,⟨(R u88 (R u84 Z1233 84) 88),(R Z6710 u64 64),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R u108 Z2173 108),(R Z7807 u64 64),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3294 127)⟩,⟨⟨Z386,(R (R Z5064 u14 14) u78 78),Z386,Z386⟩,⟨(R u84 Z1441 84),(R Z7026 u64 64),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2363 109),Z3596⟩,⟨⟨(R u16 Z566 16),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2587 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4556 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z5823 u103 103),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1999,Z7697,Z1999,Z1999⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z269 u14 14),(R (R Z4915 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1315,Z6813,Z1315,Z1315⟩,⟨(R u108 Z2218 108),(R Z7848 u64 64),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3352⟩,⟨⟨Z455,(R (R Z5100 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1478 29),Z7093,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R (R Z2456 u44 44) u64 64),Z3649⟩,⟨⟨(R u108 Z607 108),Z5245,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1760 u100 100),Z7354,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u60 (R u56 Z2645 56) 60),Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4751 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R Z6290 u64 64),Z1095,Z1095⟩,⟨Z2041,Z7735,Z2041,Z2041⟩,(R u60 Z3054 60)⟩,⟨⟨Z315,Z4972,Z315,Z315⟩,⟨Z1360,Z6851,Z1360,Z1360⟩,(R (R u108 (R Z2293 u100 100) 108) u124 124),Z3460⟩,⟨⟨(R Z508 u78 78),(R (R Z5120 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1505 29),Z7163,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2512 113),Z3710⟩,⟨⟨(R Z773 u80 80),Z5510,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1824,(R Z7394 u64 64),Z1824,Z1824⟩,(R u56 Z2750 56),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4775,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z6578,Z1167,Z1167⟩,⟨(R u45 Z2084 45),(R Z7767 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3199⟩,⟨⟨(R Z352 u103 103),(R Z5004 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,(R Z6877 u64 64),Z1408,Z1408⟩,(R u109 Z2321 109),Z3527⟩,⟨⟨Z544,(R (R Z5142 u14 14) u78 78),Z544,Z544⟩,⟨(R u93 Z1580 93),Z7242,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2531 49),Z3759⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5552,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1935,Z7533,Z1935,Z1935⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4332 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z971 84),Z5658,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1974,Z7606,Z1974,Z1974⟩,(R u60 Z2958 60)⟩,⟨⟨Z194,(R Z4881 u103 103),Z194,Z194⟩,⟨(R u88 Z1241 88),Z6743,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u108 Z2177 108),Z7813,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3317⟩,⟨⟨(R u88 Z398 88),(R (R Z5068 u14 14) u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u84 Z1447 84),Z7047,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2393 45),Z3616⟩,⟨⟨(R u16 Z571 16),(R (R Z5176 u14 14) u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7286 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2591 49),Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4584 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z6010,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z2003,Z7706,Z2003,Z2003⟩,Z2999⟩,⟨⟨Z292,Z4925,Z292,Z292⟩,⟨Z1323,Z6831,Z1323,Z1323⟩,(R u108 Z2223 108),Z3372⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5105 u14 14) u78 78) u100 100),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u93 Z1486 93),Z7134,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u108 Z2473 108),Z3654⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5277 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1770,Z7362,Z1770,Z1770⟩,(R u113 Z2708 113),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4756 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),Z6371,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2045,(R Z7740 u64 64),Z2045,Z2045⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z322,Z4979,Z322,Z322⟩,⟨Z1370,Z6857,Z1370,Z1370⟩,(R u45 Z2299 45),Z3472⟩,⟨⟨Z512,(R (R Z5127 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1528 93),Z7174,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2516 113),Z3719⟩,⟨⟨(R u16 Z784 16),Z5526,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1831,Z7492,Z1831,Z1831⟩,Z2777,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4804,Z141,Z141⟩,⟨(R u88 Z1177 88),Z6606,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z2121 109),Z7772,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3208 u125 125)⟩,⟨⟨Z357,(R Z5021 u103 103),Z357,Z357⟩,⟨Z1412,Z6887,Z1412,Z1412⟩,Z2329,Z3538⟩,⟨⟨Z550,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z550,Z550⟩,⟨(R u93 Z1591 93),Z7249,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2551 113),Z3763⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1951,Z7540,Z1951,Z1951⟩,(R (R u56 Z2861 56) u64 64),(R (R Z4162 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4169 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z920 84),Z5587,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1962,(R Z7545 u64 64),Z1962,Z1962⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R Z164 u20 20),Z4836,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1190,(R Z6671 u64 64),Z1190,Z1190⟩,⟨Z2154,(R Z7786 u64 64),Z2154,Z2154⟩,(R u127 Z3246 127)⟩,⟨⟨Z366,Z5042,Z366,Z366⟩,⟨(R u60 Z1420 60),Z6953,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2335 45),Z3572⟩,⟨⟨Z559,(R (R (R Z5157 u14 14) u78 78) u103 103),Z559,Z559⟩,⟨Z1606,Z7259,Z1606,Z1606⟩,(R u113 Z2556 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4438 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z5717 u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1987,Z7618,Z1987,Z1987⟩,Z2979⟩,⟨⟨(R u65 Z232 65),(R (R Z4908 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z6768,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z7835,Z2209,Z2209⟩,Z3328⟩,⟨⟨(R u1 Z415 1),(R (R Z5091 u14 14) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1462 u124 124),Z7085,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2412 109),Z3632⟩,⟨⟨(R u16 Z582 16),Z5213,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1727,Z7311,Z1727,Z1727⟩,(R u113 Z2612 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z6082,Z1042,Z1042⟩,⟨Z2034,(R Z7711 u64 64),Z2034,Z2034⟩,(R Z3025 u63 63)⟩,⟨⟨(R Z298 u78 78),Z4957,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1353,Z6842,Z1353,Z1353⟩,(R u108 Z2269 108),Z3384⟩,⟨⟨Z495,(R (R Z5110 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1493 93),Z7146,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2505 49),Z3677⟩,⟨⟨(R u16 Z729 16),Z5432,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7372,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R Z2731 u125 125),(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4761 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),(R Z6531 u64 64),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u56 Z2050 56),(R Z7747 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3158⟩,⟨⟨Z340,Z4986,Z340,Z340⟩,⟨Z1390,(R Z6862 u64 64),Z1390,Z1390⟩,(R u45 Z2312 45),Z3496⟩,⟨⟨Z533,(R (R Z5132 u14 14) u78 78),Z533,Z533⟩,⟨(R Z1552 u78 78),Z7204,(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2522,Z3735⟩,⟨⟨(R u16 Z795 16),Z5535,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1871,Z7516,Z1871,Z1871⟩,(R Z2784 u120 120),(R (R Z4146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4182 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z957 u20 20),Z5601,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1967,Z7559,Z1967,Z1967⟩,(R u113 Z2927 113)⟩,⟨⟨Z172,Z4852,Z172,Z172⟩,⟨(R u88 Z1229 88),Z6682,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2164 108),(R Z7796 u64 64),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z5061 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u60 Z1429 60),Z7012,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2358 109),Z3589⟩,⟨⟨Z563,(R (R Z5163 u14 14) u78 78),Z563,Z563⟩,⟨(R u88 Z1650 88),Z7267,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2576 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4534,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1025 84),(R (R Z5762 u100 100) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1995,Z7689,Z1995,Z1995⟩,Z2991⟩,⟨⟨Z251,(R (R Z4912 u14 14) u78 78),Z251,Z251⟩,⟨Z1307,Z6798,Z1307,Z1307⟩,⟨(R Z2213 u44 44),Z7844,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3339⟩,⟨⟨(R u65 Z446 65),(R (R Z5095 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),Z7090,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2435,Z3642⟩,⟨⟨(R u108 Z600 108),Z5236,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1756,Z7345,Z1756,Z1756⟩,(R u113 Z2616 113),Z3875⟩⟩,⟨⟨⟨Z87,Z4742,Z87,Z87⟩,⟨(R u93 Z1077 93),Z6214,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u56 Z2038 56),Z7730,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u127 Z3043 127)⟩,⟨⟨Z309,(R Z4969 u100 100),Z309,Z309⟩,⟨Z1357,(R Z6847 u64 64),Z1357,Z1357⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3417⟩,⟨⟨Z505,(R (R (R Z5117 u14 14) u78 78) u100 100),Z505,Z505⟩,⟨(R u29 Z1501 29),(R Z7151 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2509 113),Z3686⟩,⟨⟨Z768,(R Z5456 u103 103),Z768,Z768⟩,⟨Z1819,(R Z7387 u64 64),Z1819,Z1819⟩,(R u56 Z2747 56),Z4115⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4771,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z6550,Z1148,Z1148⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z7760,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z349 u103 103),Z4997,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1404,Z6874,Z1404,Z1404⟩,(R u109 Z2317 109),Z3503⟩,⟨⟨Z539,(R (R Z5139 u14 14) u78 78),Z539,Z539⟩,⟨(R u29 Z1564 29),Z7209,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2526 49),Z3741⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z5546 u100 100),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R Z1920 u103 103),Z7525,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2803,(R (R (R Z4151 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4210,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z5623,Z962,Z962⟩,⟨Z1971,(R Z7596 u64 64),Z1971,Z1971⟩,(R u113 Z2939 113)⟩,⟨⟨(R u84 Z181 84),(R Z4868 u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1235 88),Z6720,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 Z2174 108),Z7808,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u88 Z389 88),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1442,Z7029,Z1442,Z1442⟩,(R u45 Z2383 45),Z3613⟩,⟨⟨Z567,(R (R (R Z5170 u14 14) u78 78) u103 103),Z567,Z567⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2588 49),Z3855⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4558 u100 100) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),(R Z5830 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2000,Z7699,Z2000,Z2000⟩,(R Z2995 u124 124)⟩,⟨⟨Z277,(R (R Z4916 u14 14) u78 78),Z277,Z277⟩,⟨Z1316,(R Z6817 u64 64),Z1316,Z1316⟩,(R u108 Z2219 108),Z3353⟩,⟨⟨Z459,(R (R Z5102 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1483 29),(R Z7106 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u108 Z2466 108),Z3651⟩,⟨⟨(R u108 Z611 108),Z5259,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1761 u100 100),Z7356,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4753 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R Z6291 u64 64),Z1101,Z1101⟩,⟨(R u56 Z2042 56),Z7736,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u60 Z3056 60)⟩,⟨⟨Z316,Z4973,Z316,Z316⟩,⟨Z1365,Z6853,Z1365,Z1365⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3464⟩,⟨⟨Z509,(R (R Z5121 u14 14) u78 78),Z509,Z509⟩,⟨(R u29 Z1507 29),Z7165,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2513 113),Z3712⟩,⟨⟨(R Z774 u80 80),Z5516,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1825,(R Z7396 u64 64),Z1825,Z1825⟩,Z2754,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4776 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1171 u24 24),Z6582,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2110 109),(R Z7768 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3205 u125 125)⟩,⟨⟨Z353,Z5010,Z353,Z353⟩,⟨Z1409,(R Z6880 u64 64),Z1409,Z1409⟩,(R u109 Z2322 109),Z3528⟩,⟨⟨Z545,(R (R Z5143 u14 14) u78 78),Z545,Z545⟩,⟨(R u93 Z1582 93),Z7245,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2532 49),Z3760⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5553,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,Z7535,Z1937,Z1937⟩,(R u56 Z2841 56),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4336,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R (R Z5664 u100 100) u103 103),Z988,Z988⟩,⟨Z1975,Z7607,Z1975,Z1975⟩,(R u60 Z2959 60)⟩,⟨⟨(R u1 Z195 1),Z4887,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z6747 u64 64),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R u108 Z2178 108),(R Z7814 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3319⟩,⟨⟨(R Z401 u80 80),(R (R Z5071 u14 14) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1450 84),Z7054,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2395 45),Z3617⟩,⟨⟨Z573,(R (R Z5178 u14 14) u78 78),Z573,Z573⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7291 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2602 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4592 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z6026 u64 64),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z2030,Z7707,Z2030,Z2030⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z294 u78 78),(R Z4927 u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1327,Z6835,Z1327,Z1327⟩,(R u108 Z2224 108),Z3373⟩,⟨⟨Z483,(R (R Z5106 u14 14) u78 78),Z483,Z483⟩,⟨(R u93 Z1487 93),(R Z7136 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u108 Z2478 108),Z3656⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5283,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1788,Z7364,Z1788,Z1788⟩,(R u113 Z2713 113),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4757 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),Z6382,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 Z2046 56),Z7742,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z323,Z4980,Z323,Z323⟩,⟨Z1380,Z6858,Z1380,Z1380⟩,(R u45 Z2301 45),Z3488⟩,⟨⟨Z519,(R (R (R Z5128 u14 14) u78 78) u100 100),Z519,Z519⟩,⟨(R u93 Z1530 93),Z7177,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2517 113),Z3721⟩,⟨⟨(R u16 Z785 16),Z5527,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1834,Z7493,Z1834,Z1834⟩,Z2780,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨Z154,Z4811,Z154,Z154⟩,⟨(R u88 Z1180 88),Z6610,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2122 109),Z7773,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u16 Z358 16),Z5027,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1413,Z6948,Z1413,Z1413⟩,(R u45 Z2330 45),Z3539⟩,⟨⟨Z551,(R (R (R Z5150 u14 14) u78 78) u100 100),Z551,Z551⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7251,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2552 113),Z3764⟩,⟨⟨Z883,Z5566,Z883,Z883⟩,⟨Z1953,Z7541,Z1953,Z1953⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z4163 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24648 ok24648)
